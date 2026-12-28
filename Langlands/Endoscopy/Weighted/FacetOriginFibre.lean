import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.Endoscopy.Weighted.FacetOriginGaloisComparison

/-! # Geometric lifts and rational points of a shifted reduction fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme GaloisPointComparison LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 30000

variable {F : Type u} [Field F]
local notation "K" => SeparableClosure F

namespace OriginFibre

theorem exists_geometric (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (x : GeometricLie.Points K G) (hx : ∀ σ : Gal(K/F), σ • x = x) :
    ∃ g, geometricPoint G g = x := by
  obtain ⟨a, ha⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K G x).mpr hx
  refine ⟨(AffineWeil.sectionsCoeffEquiv F G).symm a, ?_⟩
  rw [geometricPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact ha

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)
  {v : ToralPoint D ℚ}

open Chart.OriginModel

private theorem nonneg_order {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {g : rationalPoints C.G} (hg : g ∈ M.integral h)
    (χ : rationalCharacters C.G) : 0 ≤ (Plancherel.fieldOrderUnits F (rationalCharacterEval χ g)).toAdd := by
  have ht := ((M.mem_integralPoints (conjugate (C.point h) g)).mp hg).1
    (rationalCharacters.baseChange (baseMap F K) χ)
  change ((rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
    (sectionsEquiv C.G (C.point h * geometricPoint C.G g * (C.point h)⁻¹)) : Kˣ) : K) ∈
      sepClosureIntegers F at ht
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel,
    one_mul, sectionsEquiv_geometricPoint, rationalCharacterEval_extend, mem_sepClosureIntegers_iff_addValuation] at ht
  change (0 : WithTop ℝ) ≤ LocalField.algebraicExtensionAddValuation F K
    (algebraMap F K (rationalCharacterEval χ g : F)) at ht
  rw [LocalField.algebraicExtensionAddValuation_base_unit] at ht
  exact_mod_cast ht

theorem height_zero {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {g : rationalPoints C.G} (hg : g ∈ M.integral h) : valuationHeight C.G g = 0 := by
  ext χ
  have h₁ := nonneg_order M hg χ
  have h₂ := nonneg_order M ((M.integral h).inv_mem hg) χ
  rw [map_inv, map_inv, toAdd_inv, neg_nonneg] at h₂
  have he := le_antisymm h₂ h₁
  change -((Int.castAddHom ℝ) (Plancherel.fieldOrderUnits F (rationalCharacterEval χ g)).toAdd) = 0
  rw [he, map_zero, neg_zero]

private theorem bound_of_mem {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) {g : rationalPoints C.G} (hg : g ∈ M.integral h)
    {d : ℚ} {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) :
    C.splitBound v d (C.geometricAdjoint g X) := by
  let b := C.point h
  have h0 := ((M.mem_integralPoints (conjugate b g)).mp hg).2
  change ∀ Y, C.splitBound 0 0 (adjoint C.G K ((sectionsEquiv C.G).symm
    (sectionsEquiv C.G (b * geometricPoint C.G g * b⁻¹))) Y) ↔ _ at h0
  rw [MulEquiv.symm_apply_apply] at h0
  have hd := C.splitBound_map_of_zero (adjoint C.G K (b * geometricPoint C.G g * b⁻¹))
    (fun Y => (h0 Y).mpr) ((hh.splitBound_iff d X).mpr hX)
  change C.splitBound 0 d (adjoint C.G K (b * geometricPoint C.G g * b⁻¹)
    (adjoint C.G K b X)) at hd
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at hd
  exact (hh.splitBound_iff d _).mp hd

/-- A rational point that becomes integral after shifting belongs to the full fixer. -/
theorem integral_le_fixer {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) : M.integral h ≤ C.fixer v := by
  intro g hg
  refine (C.fixes_iff v g).mpr ⟨height_zero M hg, fun d X => ⟨fun hX => ?_, bound_of_mem M hh hg⟩⟩
  have hy := bound_of_mem M hh ((M.integral h).inv_mem hg) hX
  rwa [C.geometricAdjoint_inv_apply] at hy

/-- Generic points of the integral lifts, in the original coordinates of the group. -/
def fibre (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G) : Set (GeometricLie.Points K C.G) :=
  {x | ∃ s : M.model.integralSections, M.reduce s = z ∧ M.model.integralPointMap s =
    sectionsEquiv C.G (C.point h * x * (C.point h)⁻¹)}

theorem fibre_nonempty (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G) : (fibre M h z).Nonempty := by
  obtain ⟨s, hs⟩ := M.reduce_surjective z
  refine ⟨(C.point h)⁻¹ * (sectionsEquiv C.G).symm (M.model.integralPointMap s) * C.point h,
    s, hs, ?_⟩
  rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, MulEquiv.apply_symm_apply]

theorem reduction_eq_of_section {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hle : C.fixer v ≤ M.integral h) (g : C.fixer v) (s : M.model.integralSections)
    (hs : M.model.integralPointMap s = conjugate (C.point h) g.val) :
    M.fixerReduction h hle g = M.reduce s := by
  let y : M.model.integralPoints := ⟨conjugate (C.point h) g.val, hle g.property⟩
  change M.reduce ((MonoidHom.ofInjective M.model.integralPointMap_injective).symm y) = _
  apply congrArg M.reduce
  apply M.model.integralPointMap_injective
  rw [MonoidHom.apply_ofInjective_symm]
  exact hs.symm

/-- A fixed geometric lift supplies the required preimage in the full fixer. -/
theorem exists_fixer_of_fixed {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hle : C.fixer v ≤ M.integral h) (hh : C.Shift v h)
    {z : GeometricLie.Points (AlgebraicClosure k) S.G}
    {x : GeometricLie.Points K C.G} (hx : x ∈ fibre M h z) (hfix : ∀ σ : Gal(K/F), σ • x = x) :
    ∃ g : C.fixer v, M.fixerReduction h hle g = z := by
  obtain ⟨g, rfl⟩ := exists_geometric C.G x hfix
  obtain ⟨s, hs, hgen⟩ := hx
  have hg : g ∈ M.integral h := ⟨s, hgen⟩
  let g' : C.fixer v := ⟨g, integral_le_fixer M hh hg⟩
  exact ⟨g', (reduction_eq_of_section M hle g' s hgen).trans hs⟩

open scoped NNReal

/-- Coordinates on a stable set over the separable closure. They range over
an open unit polydisc, are defined over a finite tame extension, and make
Galois translations nonexpanding and semilinear to first order. -/
structure TameParameters (B : TameFrame A) {X : Type u} [MulAction Gal(K/F) X]
    (U : Set X) where
  n : ℕ
  f : X → Fin n → K
  bij : Set.BijOn f U {a | ∀ i, sepClosureValuation F (a i) < 1}
  level : Subgroup Gal(K/F)
  normal : level.Normal
  isOpen : IsOpen (level : Set Gal(K/F))
  tame : B.tameField.fixingSubgroup ≤ level
  definedOver (σ : Gal(K/F)) : σ ∈ level → ∀ x ∈ U, ∀ i, f (σ • x) i = σ (f x i)
  bound (σ : Gal(K/F)) (x : X) : x ∈ U → ∀ y ∈ U, ∀ c : ℝ≥0,
    (∀ i, sepClosureValuation F (f y i - f x i) ≤ c) →
    ∀ i, sepClosureValuation F (f (σ • y) i - f (σ • x) i) ≤ c
  linear (σ : Gal(K/F)) (x : X) : x ∈ U → ∀ c : ℝ≥0, 0 < c →
    ∃ L : (Fin n → K) →ₗ[K] (Fin n → K), ∀ y ∈ U,
      (∀ i, sepClosureValuation F (f y i - f x i) ≤ c) →
      ∀ i, sepClosureValuation F (f (σ • y) i - f (σ • x) i -
        L (fun j => σ (f y j - f x j)) i) < c

/-- A nonempty Galois-stable shifted reduction fibre has tame parameters. -/
def TameParametersStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∀ (S : SplitChart R k), S.NormalizedBy w → ∀ (M : C.OriginModel S)
      (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)), C.Shift v h →
    ∀ z : GeometricLie.Points (AlgebraicClosure k) S.G, (fibre M h z).Nonempty →
    (∀ σ : Gal(SeparableClosure F/F), ∀ x ∈ fibre M h z, σ • x ∈ fibre M h z) →
    Nonempty (TameParameters B (fibre M h z))

end OriginFibre
end Langlands.Endoscopy.Weighted.Facet
