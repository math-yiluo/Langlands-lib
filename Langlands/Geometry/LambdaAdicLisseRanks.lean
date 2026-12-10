import Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage
import Langlands.Geometry.EtaleCohomologyDiagram
import Langlands.Geometry.EtaleConstantPullback
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleInverseImageRestriction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import WeilConjectures.ConstructibleSheaf.FiniteEtalePushforward
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk

/-!
# Ranks in lisse reduction systems

Successive geometric stalks of a lisse reduction system have the same rank,
as seen by reducing both stalks to the residue field.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz EtalePullback

section Quotients

variable {R : Type u} [CommRing R] {I J : Ideal R} (h : J ≤ I) (r : ℕ)

private def quotientFactorPi : (Fin r → R ⧸ J) →ₗ[R] (Fin r → R ⧸ I) :=
  LinearMap.pi fun i ↦ (Ideal.Quotient.factorₐ R h).toLinearMap ∘ₗ LinearMap.proj i

private theorem quotientFactorPi_surjective : Function.Surjective (quotientFactorPi h r) := by
  intro x
  choose y hy using fun i ↦ (Ideal.Quotient.factor_surjective h) (x i)
  exact ⟨y, funext hy⟩

private theorem quotientFactorPi_ker :
    (quotientFactorPi h r).ker = I • (⊤ : Submodule R (Fin r → R ⧸ J)) := by
  classical
  apply le_antisymm
  · intro x hx
    change quotientFactorPi h r x = 0 at hx
    have hlift (i : Fin r) : ∃ a : R, a ∈ I ∧ Ideal.Quotient.mk J a = x i := by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x i)
      have hi := congrFun hx i
      change Ideal.Quotient.factor h (x i) = 0 at hi
      rw [← ha] at hi
      exact ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp hi, ha⟩
    choose a ha hax using hlift
    have hsum : ∑ i : Fin r, a i • Pi.single i (1 : R ⧸ J) = x := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simpa [Algebra.smul_def] using hax j
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · simp
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (ha i) Submodule.mem_top
  · apply Submodule.smul_le.mpr
    intro a ha x _
    rw [LinearMap.mem_ker, map_smul]
    have ha' : algebraMap R (R ⧸ I) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    ext i
    change a • (quotientFactorPi h r x i) = 0
    rw [Algebra.smul_def, ha', zero_mul]

private theorem finiteFreeRank_eq_of_surjective [IsLocalRing R] {r s : ℕ}
    (hI : I ≤ IsLocalRing.maximalIdeal R) (hJ : J ≤ IsLocalRing.maximalIdeal R)
    (f : (Fin r → R ⧸ J) →ₗ[R] (Fin s → R ⧸ I)) (hf : Function.Surjective f)
    (hk : f.ker ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Fin r → R ⧸ J))) :
    r = s := by
  let g := (quotientFactorPi hI s).comp f
  have hg : Function.Surjective g := (quotientFactorPi_surjective hI s).comp hf
  have he : (quotientFactorPi hJ r).ker = g.ker := by
    rw [quotientFactorPi_ker, LinearMap.ker_comp, quotientFactorPi_ker,
      Submodule.comap_smul_top_of_surjective _ _ hf, sup_eq_left.mpr hk]
  let e := ((quotientFactorPi hJ r).quotKerEquivOfSurjective
    (quotientFactorPi_surjective hJ r)).symm.trans
      ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hg))
  let e' := e.extendScalarsOfSurjective (S := R ⧸ IsLocalRing.maximalIdeal R)
    Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  simpa only [Module.finrank_fin_fun] using e'.finrank_eq

end Quotients

section Restriction

variable {R : Type u} [CommRing R] {U X : Scheme.{u}} (v : U ⟶ X) [Etale v]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
  (F : ModuleSheaf X R)

open EtaleCoefficientUniverseLift in
/-- The stalk of the restricted étale sheaf at `x` is the stalk at the image of `x`. -/
noncomputable def etaleRestrictionStalkIso :
    (Scheme.pointSmallEtale (x ≫ v)).sheafFiber.obj F ≅
      (Scheme.pointSmallEtale x).sheafFiber.obj ((restriction v (ModuleCat.{u} R)).obj F) := by
  letI := coefficientLift_preservesColimitsOfSize R
  let p := Scheme.pointSmallEtale x
  let q := Scheme.pointSmallEtale (x ≫ v)
  refine (Functor.FullyFaithful.ofFullyFaithful (coefficientLift R)).preimageIso ?_
  exact (q.sheafFiberCompIso (coefficientLift R)).symm.app F ≪≫
    (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} (LiftRing R)) v x).symm.app
      ((sheafLift R X).obj F) ≪≫
    p.sheafFiber.mapIso ((inverseImageLiftUpperStarIso R v).symm.app F ≪≫
      (sheafLift R U).mapIso ((EtaleInverseImage.inverseImageIsoRestriction v R).app F)) ≪≫
    (p.sheafFiberCompIso (coefficientLift R)).app _

end Restriction

section Stalks

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  {L : ℕᵒᵖ ⥤ ModuleSheaf X R} (hL : IsLisseReductionSystem L)

include hL

open IsLocalRing in
/-- Finite free models of successive geometric stalks of a lisse system have equal ranks. -/
theorem lisseStalkRank_succ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (n : ℕ) {r s : ℕ}
    (e₁ : (Scheme.pointSmallEtale x).sheafFiber.obj (L.obj (op (n + 1))) ≅
      ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (n + 2)))
    (e₀ : (Scheme.pointSmallEtale x).sheafFiber.obj (L.obj (op n)) ≅
      ModuleCat.of R (Fin s → R ⧸ maximalIdeal R ^ (n + 1))) :
    r = s := by
  let t := ((Scheme.pointSmallEtale x).sheafFiber.map (L.map (homOfLE n.le_succ).op)).hom
  let f := e₀.toLinearEquiv.toLinearMap.comp (t.comp e₁.toLinearEquiv.symm.toLinearMap)
  obtain ⟨ht, hk⟩ := hL.2 Ω x n
  have hf : Function.Surjective f :=
    e₀.toLinearEquiv.surjective.comp (ht.comp e₁.toLinearEquiv.symm.surjective)
  have hker : f.ker = maximalIdeal R ^ (n + 1) • ⊤ := by
    change t.ker = _ at hk
    have he : Submodule.comap e₁.toLinearEquiv.symm.toLinearMap (maximalIdeal R ^ (n + 1) • ⊤) =
        maximalIdeal R ^ (n + 1) • ⊤ := by
      rw [Submodule.comap_smul_top_of_surjective _ _ e₁.toLinearEquiv.symm.surjective,
        LinearMap.ker_eq_bot.mpr e₁.toLinearEquiv.symm.injective, sup_bot_eq]
    rw [← he, ← hk]
    ext y
    change e₀.toLinearEquiv (t (e₁.toLinearEquiv.symm y)) = 0 ↔
      t (e₁.toLinearEquiv.symm y) = 0
    rw [← e₀.toLinearEquiv.map_zero, e₀.toLinearEquiv.injective.eq_iff]
  have hle (k : ℕ) : maximalIdeal R ^ (k + 1) ≤ maximalIdeal R :=
    Ideal.pow_le_self k.succ_ne_zero
  apply finiteFreeRank_eq_of_surjective (hle n) (hle (n + 1)) f hf
  rw [hker]
  exact Submodule.smul_mono_left (hle n)

/-- Geometric surjectivity makes every successor transition an epimorphism of étale sheaves. -/
theorem lisseTransition_epi (n : ℕ) : Epi (L.map (homOfLE n.le_succ).op) := by
  let H := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectEpimorphisms
    (ModuleCat.{u} R)
  refine @JointlyReflectEpimorphisms.epi _ _ _ _ _ _ H _ _ _ ?_
  rintro ⟨-, ⟨x⟩⟩
  exact (ModuleCat.epi_iff_surjective _).mpr (hL.2 _ _ n).1

open IsLocalRing in
private theorem lisseStalk_hasFreeModel {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (n : ℕ) :
    ∃ r : ℕ, Nonempty ((Scheme.pointSmallEtale x).sheafFiber.obj (L.obj (op n)) ≅
      ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (n + 1))) := by
  obtain ⟨U, r, ⟨y, hy⟩, ⟨e⟩⟩ := hL.1 n (x.base (IsLocalRing.closedPoint _))
  have : Etale U.hom := U.prop
  obtain ⟨x', rfl⟩ := Scheme.exists_comp_eq_of_etale U.hom x ⟨y, hy⟩
  exact ⟨r, ⟨etaleRestrictionStalkIso U.hom x' _ ≪≫
    (Scheme.pointSmallEtale x').sheafFiber.mapIso e ≪≫
    (Scheme.pointSmallEtale x').sheafFiberConstantSheafIso _⟩⟩

open IsLocalRing in
private theorem lisseStalkRank_eq_zero {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (n : ℕ) {r s : ℕ}
    (e₀ : (Scheme.pointSmallEtale x).sheafFiber.obj (L.obj (op 0)) ≅
      ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (0 + 1)))
    (e : (Scheme.pointSmallEtale x).sheafFiber.obj (L.obj (op n)) ≅
      ModuleCat.of R (Fin s → R ⧸ maximalIdeal R ^ (n + 1))) :
    s = r := by
  induction n generalizing s with
  | zero =>
    let e' := (e.symm ≪≫ e₀).toLinearEquiv.extendScalarsOfSurjective
      (S := R ⧸ maximalIdeal R ^ (0 + 1)) Ideal.Quotient.mk_surjective
    have : Nontrivial (R ⧸ maximalIdeal R ^ (0 + 1)) :=
      Ideal.Quotient.nontrivial_iff.mpr (by simp [(maximalIdeal.isMaximal R).ne_top])
    simpa only [Module.finrank_fin_fun] using e'.finrank_eq
  | succ n ih =>
    obtain ⟨t, ⟨en⟩⟩ := lisseStalk_hasFreeModel hL x n
    exact (lisseStalkRank_succ hL x n e en).trans (ih en)

open IsLocalRing in
/-- On a chart of rank `r` at level zero, each level is étale locally free of rank `r`. -/
theorem lisseRestriction_uniformRank {V : Scheme.{u}} (v : V ⟶ X) [Etale v] (r : ℕ)
    (e₀ : (restriction v (ModuleCat.{u} R)).obj (L.obj (op 0)) ≅
      (constantSheaf V.smallEtaleTopology (ModuleCat.{u} R)).obj
        (ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (0 + 1))))
    (n : ℕ) (y : V) :
    ∃ (W : V.Etale), y ∈ Set.range W.hom.base ∧
      haveI : Etale W.hom := W.prop
      Nonempty ((restriction W.hom (ModuleCat.{u} R)).obj
          ((restriction v (ModuleCat.{u} R)).obj (L.obj (op n))) ≅
        (constantSheaf W.left.smallEtaleTopology (ModuleCat.{u} R)).obj
          (ModuleCat.of R (Fin r → R ⧸ maximalIdeal R ^ (n + 1)))) := by
  obtain ⟨U, s, hy, ⟨e⟩⟩ := hL.1 n (v.base y)
  have : Etale U.hom := U.prop
  let W := pullback v U.hom
  let p : W ⟶ V := pullback.fst v U.hom
  let q : W ⟶ U.left := pullback.snd v U.hom
  have hp : Etale p := by dsimp [p]; infer_instance
  have hq : Etale q := by dsimp [q]; infer_instance
  have hW : y ∈ Set.range p.base := by
    change y ∈ Set.range (pullback.fst v U.hom : W ⟶ V)
    rw [Scheme.Pullback.range_fst]
    exact hy
  obtain ⟨w, hw⟩ := hW
  let x := W.algClosurePoint w
  have hpq : p ≫ v = q ≫ U.hom := pullback.condition
  have hx : (x ≫ p) ≫ v = (x ≫ q) ≫ U.hom := by
    simp only [Category.assoc, hpq]
  let eV := etaleRestrictionStalkIso v (x ≫ p) (L.obj (op 0)) ≪≫
    (Scheme.pointSmallEtale (x ≫ p)).sheafFiber.mapIso e₀ ≪≫
    (Scheme.pointSmallEtale (x ≫ p)).sheafFiberConstantSheafIso _
  let eU := etaleRestrictionStalkIso U.hom (x ≫ q) (L.obj (op n)) ≪≫
    (Scheme.pointSmallEtale (x ≫ q)).sheafFiber.mapIso e ≪≫
    (Scheme.pointSmallEtale (x ≫ q)).sheafFiberConstantSheafIso _
  have hs : s = r := lisseStalkRank_eq_zero hL ((x ≫ p) ≫ v) n eV (hx.symm ▸ eU)
  subst s
  refine ⟨MorphismProperty.Over.mk ⊤ p hp, ⟨w, hw⟩, ⟨?_⟩⟩
  let A := ModuleCat.{u} R
  let F := L.obj (op n)
  exact (restrictionComp v A p).app F ≪≫ (restrictionCongr R hpq).app F ≪≫
    ((restrictionComp U.hom A q).app F).symm ≪≫ (restriction q A).mapIso e ≪≫
    (constantPullbackIso q A).app _

end Stalks

end Langlands.Geometry.LambdaAdicRealization
