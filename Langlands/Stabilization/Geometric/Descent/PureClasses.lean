import Langlands.Stabilization.Geometric.Descent.PureTuples
import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.Endoscopy.MW.RealKExistenceProof
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingProof

/-! # Finite enumerations of the projected classes at a place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.FieldTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

variable {K : Type} [Field K] [CharZero K]

abbrev Cocycles (B : Component K) := {p : Cochain B // Frame.IsCocycle B p}

def projected (B : Component K) : Setoid (Cocycles B) where
  r p q := Frame.SameImage B p.val q.val
  iseqv := ⟨fun _ => same_refl _, fun h => same_symm h, fun h h' => same_trans h h'⟩

abbrev Classes (B : Component K) := Quotient (projected B)

def classOf {B : Component K} (q : Cocycles B) : Classes B := Quotient.mk (projected B) q

/-- Choose one cocycle above each class, using the unit over the neutral class. -/
def enumeration (B : Component K) : Representatives B (Classes B) := by
  classical
  let e : Cocycles B := ⟨_, neutral_cocycle B⟩
  let p := fun i : Classes B => if i = classOf e then e else i.out
  have hp (i : Classes B) : classOf (p i) = i := by
    unfold p
    split
    · rename_i hi
      exact hi.symm
    · exact Quotient.out_eq _
  refine ⟨classOf e, fun i => (p i).val, by simp [p, e], fun i => (p i).property, ?_⟩
  intro q hq
  let a : Cocycles B := ⟨q, hq⟩
  refine ⟨classOf a, Quotient.exact (hp (classOf a)).symm, fun j hj => ?_⟩
  exact (hp j).symm.trans (Quotient.sound (show (projected B).r (p j) a from same_symm hj))

theorem nonarchimedean_neutral [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {B : Component K} {p : Cochain B}
    (hp : Frame.IsCocycle B p) : Equivalent p (fun _ => 1) := by
  obtain ⟨E, _, _, ξ, hξ⟩ := finiteCocycle p hp
  let : IsAffineHom B.sc.X.hom :=
    B.cover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have ht := localSimplyConnectedCocycleVanishing K B.sc B.cover.isSimplyConnected E ξ
  obtain ⟨f, hf⟩ := ht.refine (GaloisCocycle.coverMap K E (AlgebraicClosure K))
  refine ⟨f⁻¹, fun σ => ?_⟩
  have h : p σ = f * (galArrow σ ≫ f)⁻¹ := by
    rw [← hξ, GaloisCocycle.value, hf, Category.id_comp]
    rfl
  rw [h, inv_mul_cancel_left, one_mul, GrpObj.comp_inv]

theorem closed_neutral [IsAlgClosed K] {B : Component K} {p : Cochain B}
    (hp : Frame.IsCocycle B p) : Equivalent p (fun _ => 1) := by
  have h1 := hp.2 1 1
  rw [one_mul, galArrow, GaloisCocycle.arrow_one, Category.id_comp] at h1
  refine ⟨1, fun σ => ?_⟩
  have he : σ = 1 := by
    refine AlgEquiv.ext fun z => ?_
    obtain ⟨a, rfl⟩ := IsSepClosed.algebraMap_surjective (k := K) (K := AlgebraicClosure K) z
    exact σ.commutes a
  rw [he, mul_eq_left.mp h1.symm, MonObj.comp_one]

private theorem subsingleton_of_neutral (B : Component K)
    (h : ∀ p : Cochain B, Frame.IsCocycle B p → Equivalent p (fun _ => 1)) :
    Subsingleton (Classes B) := by
  refine ⟨fun i j => ?_⟩
  apply (enumeration B).separate
  exact ((h _ ((enumeration B).cocycle i)).trans (h _ ((enumeration B).cocycle j)).symm).same

section Real

variable [Algebra K ℝ]

private theorem iso_closure (hs : Function.Surjective (algebraMap K ℝ)) :
    IsIso (ClosureMap.ofAlgebra K ℝ).embed ∧
      Function.Surjective (ClosureMap.ofAlgebra K ℝ).res := by
  let j := algebraMap K ℝ
  let f : AlgebraicClosure K →+* AlgebraicClosure ℝ := sepClosureMap j
  let : Algebra.IsIntegral K ℝ := ⟨j.isIntegral_of_surjective hs⟩
  let : Algebra.IsIntegral K (AlgebraicClosure ℝ) := Algebra.IsIntegral.trans ℝ
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure ℝ) := f.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure ℝ) :=
    IsScalarTower.of_algebraMap_eq fun x => (sepClosureMap_algebraMap j x).symm
  let : Algebra.IsIntegral (AlgebraicClosure K) (AlgebraicClosure ℝ) :=
    Algebra.IsIntegral.tower_top (R := K)
  constructor
  · have hb : Function.Bijective f := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
    have : IsIso ((Over.forget _).map (ClosureMap.ofAlgebra K ℝ).embed) := by
      change IsIso (Spec.map (CommRingCat.ofHom f))
      infer_instance
    exact isIso_of_reflects_iso _ (Over.forget _)
  · intro σ
    let τ := σ.liftNormal (AlgebraicClosure ℝ)
    have hτ (x : ℝ) : τ (algebraMap ℝ (AlgebraicClosure ℝ) x) =
        algebraMap ℝ (AlgebraicClosure ℝ) x := by
      obtain ⟨k, rfl⟩ := hs x
      exact τ.commutes k
    let τ' : Field.absoluteGaloisGroup ℝ := { τ.toRingEquiv with commutes' := hτ }
    refine ⟨τ', ?_⟩
    change (AlgEquiv.restrictScalars K τ').restrictNormal (AlgebraicClosure K) = σ
    exact σ.restrict_liftNormal (AlgebraicClosure ℝ)

private theorem reflect (B : Component K) (c : ClosureMap K ℝ) [IsIso c.embed]
    (hs : Function.Surjective c.res) {p q : Cochain B}
    (h : Frame.SameImage (baseComponent B ℝ) (restriction c p) (restriction c q)) :
    Frame.SameImage B p q := by
  obtain ⟨x, hx⟩ := (same_restriction_iff c).mp h
  refine ⟨inv c.embed ≫ x, fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ := hs σ
  apply (cancel_epi c.embed).mp
  rw [hx, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, IsIso.hom_inv_id_assoc,
    ← Category.assoc, ← c.commutes, Category.assoc, IsIso.hom_inv_id_assoc]

end Real

theorem finite_real (B : Component K) (e : K ≃+* ℝ) : Finite (Classes B) := by
  let : Algebra K ℝ := e.toRingHom.toAlgebra
  let c := ClosureMap.ofAlgebra K ℝ
  let D := baseComponent B ℝ
  have hi := iso_closure (K := K) e.surjective
  let : IsIso c.embed := hi.1
  let R := enumeration B
  let p : Classes B → Langlands.Endoscopy.MW.FixedCocycle D (Iso.refl _) :=
    fun i => ⟨restriction c (R.p i), restriction_cocycle c (R.cocycle i),
      Langlands.Endoscopy.MW.fixedImage_id _ _⟩
  let : Finite (Langlands.Endoscopy.MW.FixedClasses D (Iso.refl _)) :=
    Langlands.Endoscopy.MW.realImageFinite D
  refine Finite.of_injective
    (fun i => Quotient.mk (Langlands.Endoscopy.MW.projectedSetoid D (Iso.refl _)) (p i)) ?_
  intro i j hij
  exact R.separate (reflect B c hi.2 (Quotient.exact hij))

variable {F : Type} [Field F] [NumberField F] (A : Component F)

theorem finitePlace_subsingleton (v : Global.FinitePlace F) :
    Subsingleton (Classes (At A (.inr v))) := by
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  exact subsingleton_of_neutral _ (fun _ hp => nonarchimedean_neutral hp)

theorem finite_classes (v : Place F) : Finite (Classes (At A v)) := by
  cases v with
  | inr v =>
    let := finitePlace_subsingleton A v
    infer_instance
  | inl w =>
    by_cases hw : w.IsReal
    · exact finite_real _ (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
    · let : IsAlgClosed (AtPlace F (.inl w)) := IsAlgClosed.of_ringEquiv ℂ w.Completion
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm
      let := subsingleton_of_neutral (At A (.inl w)) (fun _ hp => closed_neutral hp)
      infer_instance

end Langlands.Stabilization.Geometric.Descent.PureFamily
