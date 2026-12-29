import Langlands.Endoscopy.Rigid.Global.QuotientCoordinates
import Langlands.Endoscopy.Rigid.Global.AdjointTorusLift
import Langlands.Endoscopy.Rigid.QuotientTorusDescent
import Langlands.Endoscopy.Rigid.BasicTorusMap

/-! # Divisibility from the geometric kernel -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.QuotientCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois DualTorusLift
open scoped _root_.CategoryTheory.MonObj

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [CharZero F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))} {p : G ⟶ Q}

local notation "K" => AlgebraicClosure F
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "C" => CommAlgCat.of F K

/-- An endomorphism of the cocharacter lattice killing the coroot image
kills the image of the simply connected torus on geometric points. -/
theorem eval_eq_one (a : Choice F G) (f : a.lattice K →ₗ[ℤ] a.lattice K)
    (hf : ∀ x ∈ a.corootImage K, f x = 0) (y : a.lattice K) (ξ : Kˣ)
    (hy : ∃ z, affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus)
      (C) z = cocharacterEval y ξ) :
    cocharacterEval (f y) ξ = 1 := by
  obtain ⟨g, hg⟩ := (isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus
    a.isMaximal.1).exists_hom_of_cocharacterMap f
  have hcomp : (B).map a.scToTorus ≫ g = 0 := by
    apply (isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus
      a.scInclusion_isMaximalTorus.1).hom_ext_of_cocharacters_over_field
    intro w
    rw [← Category.assoc, hg, Limits.comp_zero]
    exact hf _ ⟨w, rfl⟩
  obtain ⟨z, hz⟩ := hy
  obtain ⟨x, rfl⟩ := (basePointsEquiv F K a.scTorus).surjective z
  rw [← hg, cocharacterEval_comp_baseChange, ← hz, ← basePointsEquiv_map_baseChange,
    MulEquiv.symm_apply_apply]
  have hx : rationalPoints.map (CommGroupScheme.groupHom g)
      (rationalPoints.map (CommGroupScheme.groupHom ((B).map a.scToTorus)) x) = 1 := by
    change (x ≫ (CommGroupScheme.groupHom ((B).map a.scToTorus)).hom.hom) ≫
      (CommGroupScheme.groupHom g).hom.hom = 1
    rw [← comp_groupHom_comp, hcomp, comp_groupHom_zero]
  rw [hx, map_one]

/-- Test divisibility in the free quotient by splitting it off the lattice,
then testing the resulting cocharacter on roots of unity. -/
theorem free_divisible (a : Choice F G) (y : a.lattice K) (n : ℕ) (hn : 0 < n)
    (hy : ∀ ξ : Kˣ, ξ ^ n = 1 → ∃ z, affinePointsTarget a.scTorus.toGrp
      (CommGroupScheme.groupHom a.scToTorus) (C) z = cocharacterEval y ξ) :
    ∃ b, freeProjection (a.corootImage K) y = (n : ℤ) • b := by
  let R := a.corootImage K
  let P := freeProjection R
  have : Module.Finite ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  have : Module.Free ℤ (FreePart R) := Module.free_of_finite_type_torsion_free'
  have he : Function.Surjective P :=
    (Submodule.torsion ℤ _).mkQ_surjective.comp R.mkQ_surjective
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  have hs' (x) : P (s x) = x := DFunLike.congr_fun hs x
  have hf : ∀ x ∈ a.corootImage K, (s.comp P) x = 0 := by
    intro x hx
    rw [LinearMap.comp_apply, show P x = 0 from freeProjection_zero _ hx, map_zero]
  obtain ⟨w, hw⟩ := exists_eq_zsmul_of_cocharacterEval_eq_one a.isMaximal.1 ⟨n, hn⟩
    (s (P y)) (fun ξ hξ => eval_eq_one a (s.comp P) hf y ξ (hy ξ hξ))
  refine ⟨P w, ?_⟩
  change P y = (n : ℤ) • P w
  rw [← hs' (P y), hw, map_smul]
  rfl

variable {L : Type v} [Field L] [CharZero L]
  {X : ReductiveObject L} (b : CompatibleChoices X.q) (a : CompatibleChoices p)
  (e : b.source.lattice (AlgebraicClosure L) →ₗ[ℤ] a.source.lattice (AlgebraicClosure F))
  (ιK : (AlgebraicClosure F)ˣ →* (AlgebraicClosure L)ˣ)

local notation "M" => AlgebraicClosure L
local notation "r" => latticeMap («K» := M) b.torusMap

/-- The comparison on ordinary tori carries the quotient kernel into the
kernel of the adjoint projection and the image of the simply connected torus.
Only values of cocharacters on roots of unity are tested. -/
def MapsKernel : Prop :=
  ∀ (x : b.source.lattice M) (ξ : Kˣ), IsOfFinOrder ξ →
    cocharacterEval (r x) (ιK ξ) = 1 →
      affinePointsTarget a.source.torus.toGrp (CommGroupScheme.groupHom a.torusMap)
        (C) (cocharacterEval (e x) ξ) = 1 ∧
      ∃ z, affinePointsTarget a.source.scTorus.toGrp
        (CommGroupScheme.groupHom a.source.scToTorus) (C) z = cocharacterEval (e x) ξ

omit [CharZero F] [CharZero L] in
theorem eval_multiple {n : ℕ} {x : b.source.lattice M} {y : b.target.lattice M}
    (hx : r x = (n : ℤ) • y) {ξ : Kˣ} (hξ : ξ ^ n = 1) :
    cocharacterEval (r x) (ιK ξ) = 1 := by
  rw [hx, cocharacterEval_zsmul, ← cocharacterEval_zpow, zpow_natCast, ← map_pow,
    hξ, map_one, cocharacterEval_one]

theorem existsUnique_of_mapsKernel (h : X.IsValid M) (hk : MapsKernel b a e ιK) :
    ∃! g : b.target.lattice M →ₗ[ℤ] a.target.lattice K × FreePart (a.source.corootImage K),
      ∀ x, g (r x) = joint (a.source.corootImage K) a.adjointLattice (e x) := by
  have : Module.IsTorsionFree ℤ (a.target.lattice K) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K
      (IsTorus.baseChange («K» := K) a.target.isMaximal.1)
  apply existsUnique_joint _ _ _ e (b.lattice_injective h) (b.lattice_multiple h)
  · intro n hn x y hxy
    apply exists_eq_zsmul_of_cocharacterEval_eq_one a.target.isMaximal.1 ⟨n, hn⟩
    intro ξ hξ
    have he := (hk x ξ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hξ⟩)
      (eval_multiple b ιK hxy hξ)).1
    exact (cocharacterEvalHom_map a.torusMap (e x) ξ).trans he
  · intro n hn x y hxy
    apply free_divisible a.source (e x) n hn
    intro ξ hξ
    exact (hk x ξ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hξ⟩)
      (eval_multiple b ιK hxy hξ)).2

end Langlands.Endoscopy.Rigid.Global.QuotientCoordinates
