import Langlands.Endoscopy.Weighted.FacetOriginParameterVectors
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Adjoint derivatives in tame coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k} {t : Transport R k}
  {v : ToralPoint D ℚ} {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {a : GeometricLie.Points (SeparableClosure F) C.G}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pt" => GeometricLie.Points K C.G
local notation "V" => Additive (lieKernel C.G K)
local notation "e" => sectionsEquiv C.G

namespace ParameterLevel

open scoped Langlands.GroupScheme.Lie.FieldLie

local notation "bc" => Lie.kernelBaseChangeLinearEquiv F K C.G K
local notation "ad" => adjoint C.G K

variable (M : C.OriginModel S) (s : M.model.integralSections) (W : M.model.LieModule)

/-- The integral tangent viewed in the geometric Lie algebra of the original group. -/
def image : V := bc ((GenericLie.equiv O (extG C.G)) (M.model.lieMap W))

theorem image_bound : C.splitBound 0 0 (image M W) := by
  rw [← M.lattice, image, LinearEquiv.symm_apply_apply]
  exact ⟨W, rfl⟩

private theorem ad_jet (Y : V) (l : V →ₗ[K] K) :
    HasJet M.model s W (fun p => l (ad ((e).symm p) Y))
      (l ⁅image M W, ad ((e).symm (M.model.integralPointMap s)) Y⁆) := by
  have hj := jet_adjoint M.model s W ((bc).symm Y) (l.comp (bc).toLinearMap)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Lie.kernelBaseChangeLinearEquiv_lie,
    Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply] at hj
  exact hj

private def twist (σ : Gal(K/F)) (l : V →ₗ[K] K) : V →ₗ[K] K where
  toFun X := σ⁻¹ (l (σ • X))
  map_add' X Y := by rw [coefficient_smul_add, map_add, map_add]
  map_smul' c X := by
    rw [coefficient_smul_smul, map_smul, smul_eq_mul, map_mul, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
    rfl

private theorem untwist (σ : Gal(K/F)) (l : V →ₗ[K] K) (Y : V) (g : pt) :
    σ⁻¹ (l (ad (σ • g) Y)) = twist σ l (ad g (σ⁻¹ • Y)) := by
  change _ = σ⁻¹ (l (σ • ad g (σ⁻¹ • Y)))
  have hn : σ • ad g (σ⁻¹ • Y) = ad (σ • g) (σ • σ⁻¹ • Y) :=
    adjoint_naturality C.G σ.toAlgHom g _
  rw [hn, smul_inv_smul]

private theorem ad_twist (σ : Gal(K/F)) (Y : V) (l : V →ₗ[K] K) :
    ∃ w, HasJet M.model s W (fun p => σ⁻¹ (l (ad (move C h a (σ • source C h a p)) Y))) w := by
  let r := C.originCorrection h σ
  let L := l.comp (ad (move C h a (σ • a) * r))
  let Z := ad r⁻¹ Y
  have he (p : rationalPoints (extG C.G)) :
      σ⁻¹ (l (ad (move C h a (σ • source C h a p)) Y)) =
        twist σ L (ad ((e).symm p) (σ⁻¹ • Z)) := by
    rw [← untwist, move_smul_source]
    simp only [L, Z, r, LinearMap.comp_apply, map_mul, Module.End.mul_apply]
  rw [funext he]
  exact ⟨_, ad_jet M s W _ _⟩

private theorem ad_equivariant (hC : C.Realizes t) {σ : Gal(K/F)} (hf : Fixed t C h a σ)
    (Y : V) (hY : σ • Y = Y) (l : V →ₗ[K] K) (hl : ∀ Z, l (σ • Z) = σ (l Z)) (p : pt) :
    l (ad (move C h a (σ • p)) Y) = σ (l (ad (move C h a p) Y)) := by
  have hn : σ • ad (move C h a p) Y = ad (σ • move C h a p) (σ • Y) :=
    adjoint_naturality C.G σ.toAlgHom _ _
  rw [hf.ad_move hC, ← hl, hn, hY]

private theorem ad_test (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hC : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (hi : ∀ σ : Gal(K/F), e (move C h a (σ • a)) ∈ M.model.integralPoints)
    (hsmall : SmallOnTame B M.model (source C h a) s W)
    {H : Subgroup Gal(K/F)} (ho : IsOpen (H : Set Gal(K/F))) (ht : B.tameField.fixingSubgroup ≤ H)
    (hf : ∀ σ ∈ H, Fixed t C h a σ) (l : V →ₗ[K] K)
    (hl : ∀ σ ∈ H, ∀ Z, l (σ • Z) = σ (l Z)) (hli : ∀ Z, C.splitBound 0 0 Z → l Z ∈ O)
    (Y : V) (hY : C.splitBound 0 0 Y) (hfix : ∀ σ ∈ H, σ • Y = Y) :
    B.ReducesTo (l ⁅image M W, ad ((e).symm (M.model.integralPointMap s)) Y⁆) 0 := by
  have : Smooth M.model.group.X.hom := M.smooth
  have : Algebra.Smooth O (Lie.coordinateAlgebra M.model.group) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth M.model.group
  refine test_jet B M.model (source C h a) s W hdiv hsmall
    (fun p => l (ad (move C h a p) Y)) H ho ht
    (fun σ hσ => ad_equivariant hC (hf σ hσ) Y (hfix σ hσ) l (hl σ hσ))
    ?_ (fun σ => ad_twist M s W σ Y l) ?_
  · intro σ y
    apply hli
    have he := ((M.mem_integralPoints _).mp (move_integral hC hv M hh hi σ y)).2 Y
    rw [MulEquiv.symm_apply_apply] at he
    exact he.mpr hY
  · simp only [move_source]
    exact ad_jet M s W Y l

private theorem ad_test_all (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hC : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (hi : ∀ σ : Gal(K/F), e (move C h a (σ • a)) ∈ M.model.integralPoints)
    (hsmall : SmallOnTame B M.model (source C h a) s W)
    {H : Subgroup Gal(K/F)} (ho : IsOpen (H : Set Gal(K/F))) (ht : B.tameField.fixingSubgroup ≤ H)
    (hf : ∀ σ ∈ H, Fixed t C h a σ) (l : V →ₗ[K] K)
    (hl : ∀ σ ∈ H, ∀ Z, l (σ • Z) = σ (l Z)) (hli : ∀ Z, C.splitBound 0 0 Z → l Z ∈ O)
    (Y : V) (hY : C.splitBound 0 0 Y) : B.ReducesTo (l ⁅image M W, Y⁆) 0 := by
  let p := M.model.integralPointMap s
  let g := (e).symm p
  let L := l.comp ((LieAlgebra.ad K V (image M W)).comp (ad g))
  have he : ad g (ad g⁻¹ Y) = Y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hb := ((M.mem_integralPoints p).mp ⟨s, rfl⟩).2 (ad g⁻¹ Y)
  have hy := hb.mp (he.symm ▸ hY)
  have hz := test_fixed hC hf L (ad_test M s W hdiv hC hv hh hi hsmall ho ht hf l hl hli)
    (ad g⁻¹ Y) hy
  change B.ReducesTo (l ⁅image M W, ad g (ad g⁻¹ Y)⁆) 0 at hz
  rwa [he] at hz

theorem adjoint_small (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hC : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (hi : ∀ σ : Gal(K/F), e (move C h a (σ • a)) ∈ M.model.integralPoints)
    (hsmall : SmallOnTame B M.model (source C h a) s W) (Y : V) (hY : C.splitBound 0 0 Y) :
    B.ReducesCoords (C.expand.symm ⁅image M W, Y⁆) 0 := by
  obtain ⟨H, ho, ht, hf⟩ := exists_level hC hh ha
  have htest := ad_test_all M s W hdiv hC hv hh hi hsmall ho ht hf
  constructor
  · intro χ
    let l : V →ₗ[K] K := (LinearMap.applyₗ' (R := ℤ) K χ).comp
      ((LinearMap.fst K (ToralPoint D K) (R → K)).comp C.expand.symm.toLinearMap)
    refine htest l ?_ (fun Z hZ => ((integral_coords Z).mp hZ).1 χ) Y hY
    intro σ hσ Z
    obtain ⟨⟨U,z⟩, rfl⟩ := C.expand.surjective Z
    change (C.expand.symm (σ • C.expand (U,z))).1 χ = σ ((C.expand.symm (C.expand (U,z))).1 χ)
    rw [(hf σ hσ).smul_expand hC, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro b
    refine htest (Denominator.rootCoord C b) ?_ (fun Z hZ => ((integral_coords Z).mp hZ).2 b) Y hY
    intro σ hσ Z
    obtain ⟨⟨U,z⟩, rfl⟩ := C.expand.surjective Z
    rw [(hf σ hσ).smul_expand hC, Denominator.rootCoord_apply, Denominator.rootCoord_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end ParameterLevel
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
