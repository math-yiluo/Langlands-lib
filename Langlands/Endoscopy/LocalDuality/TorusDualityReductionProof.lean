import Langlands.Endoscopy.LocalDuality.TorusDuality
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Local torus duality from one splitting field and cup descent -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

private theorem characters_separate {A : Type u} [CommGroup A] [Finite A] {a b : A}
    (h : ∀ χ : A →* ℂˣ, χ a = χ b) : a = b := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp h

section Maps

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem torusH1Map_id (y : TorusH1 F K T) : torusH1Map F K (𝟙 T) y = y := by
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := y.property
  change mapH1 (affinePointsTarget T.toGrp (CommGroupScheme.groupHom (𝟙 T))
    (CommAlgCat.of F K)) _ y.val = y.val
  rw [← hz]
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => Category.comp_id (z.val σ)))

private theorem exists_dualPullback (f : T ⟶ U) (κU : fixedDual (torusAction F K U)) :
    ∃ κ : fixedDual (torusAction F K T), IsDualPullback F K f κ κU := by
  let g := CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    (Gm (Spec (CommRingCat.of K)))
  refine ⟨⟨κU.val.comp g.toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro σ x
  exact (congrArg (fun a => κU.val (Multiplicative.ofAdd a))
    (cocharacterLattice.galoisRepresentation_postcompose F K f σ x).symm).trans
      (κU.property σ (g x))

end Maps

section Duality

variable (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

private theorem torusValue_unique (hdesc : TorusCupDescentStatement.{u}) (hT : IsTorus T.toGrp)
    (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T) {v w : ℂˣ}
    (hv : HasTorusValue F K T κ y v) (hw : HasTorusValue F K T κ y w) : v = w := by
  have hp : IsDualPullback F K (𝟙 T) κ κ := by
    intro x
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply hdesc F K T T hT hT (𝟙 T) κ κ hp y v w hv
  rw [torusH1Map_id]
  exact hw

private theorem dualityAt_of_splitting (hfin : FiniteTorusDuality.{u})
    (hdesc : TorusCupDescentStatement.{u}) (hcomp : ComponentDualityStatement.{u,u})
    (hT : IsTorus T.toGrp) : TorusDualityAt F K T := by
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let i : E →ₐ[F] K := IsSepClosed.lift
  let : Algebra E K := i.toRingHom.toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have hsK : IsSplitTorus (baseChanged F K T).toGrp := hs.baseChange_fieldTower F E K T.toGrp
  have := hsK.finite_cocharacterLattice
  obtain ⟨h₁, d, hover⟩ := hfin F E K T hT hs
  have hclass : IsTorusClassMap F K T d := by
    intro κ y v
    have hval : HasTorusValue F K T κ y (torsionRestriction (torusAction F K T) κ (d y)) :=
      ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hs, hover κ y⟩
    exact ⟨fun heq => heq ▸ hval, torusValue_unique F K T hdesc hT κ y hval⟩
  obtain ⟨htors, hπ, r, hr⟩ := hcomp (torusAction F K T)
  have hsurj : Function.Surjective (component (torusAction F K T)) :=
    QuotientGroup.mk'_surjective _
  refine ⟨h₁, hπ, ⟨d, hclass, ?_⟩, ?_⟩
  · intro d' hclass'
    apply MulEquiv.ext
    intro y
    apply characters_separate
    intro χ
    obtain ⟨c, rfl⟩ := r.surjective χ
    obtain ⟨κ, rfl⟩ := hsurj c
    rw [hr]
    exact (hclass' κ y _).mpr ((hclass κ y _).mp rfl)
  · let e : Components (torusAction F K T) ≃* (TorusH1 F K T →* ℂˣ) :=
      r.trans d.symm.monoidHomCongrLeft
    have he : IsTorusDuality F K T e := by
      intro κ y v
      change r (component (torusAction F K T) κ) (d y) = v ↔ _
      rw [hr]
      exact hclass κ y v
    refine ⟨e, he, ?_⟩
    intro e' he'
    apply MulEquiv.ext
    intro c
    obtain ⟨κ, rfl⟩ := hsurj c
    exact MonoidHom.ext fun y => (he' κ y _).mpr ((he κ y _).mp rfl)

private theorem naturality_of_descent (hdesc : TorusCupDescentStatement.{u})
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hU : IsTorus U.toGrp) (f : T ⟶ U)
    (dT : TorusDualityAt F K T) (dU : TorusDualityAt F K U) :
    TorusNaturalityAt F K T U f := by
  obtain ⟨eT, heT, uniqueT⟩ := dT.2.2.2
  obtain ⟨eU, heU, uniqueU⟩ := dU.2.2.2
  let p : Components (torusAction F K U) →* Components (torusAction F K T) :=
    eT.symm.toMonoidHom.comp ((MonoidHom.compHom' (torusH1Map F K f)).comp eU.toMonoidHom)
  have hp (c : Components (torusAction F K U)) :
      eT (p c) = (eU c).comp (torusH1Map F K f) :=
    eT.apply_symm_apply _
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro κU
    obtain ⟨κ, hκ⟩ := exists_dualPullback F K f κU
    refine ⟨κ, hκ, eT.injective ?_⟩
    rw [hp]
    apply MonoidHom.ext
    intro y
    exact (hdesc F K T U hT hU f κ κU hκ y _ _
      ((heT κ y _).mp rfl) ((heU κU (torusH1Map F K f y) _).mp rfl)).symm
  · intro eT' eU' heT' heU'
    rw [uniqueT eT' heT', uniqueU eU' heU']
    exact hp
  · intro q hq
    exact MonoidHom.ext fun c => eT.injective ((hq.2 eT eU heT heU c).trans (hp c).symm)

end Duality

/-- A splitting-field calculation, cup descent and the component calculation give
the canonical local torus isomorphisms and their functoriality. -/
theorem torusDualityReduction : TorusDualityReductionStatement.{u} := by
  intro hfin hdesc hcomp F K _ _ _ _ _ _ _ T hT
  have dT := dualityAt_of_splitting F K T hfin hdesc hcomp hT
  refine ⟨dT, ?_⟩
  intro U hU f
  exact naturality_of_descent F K T hdesc U hT hU f dT
    (dualityAt_of_splitting F K U hfin hdesc hcomp hU)

end Langlands.Endoscopy.LocalDuality
