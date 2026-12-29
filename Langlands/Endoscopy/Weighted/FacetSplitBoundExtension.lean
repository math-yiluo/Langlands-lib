import Langlands.Endoscopy.Weighted.FacetTameSplitFullLattice
import Langlands.Geometry.Building.TameDescent.WeilRestrictionCentralizer
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings
import Langlands.LocalField.FiniteGaloisExtensionValuation

/-! # Split bounds in coordinates over the field of definition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite

section Descent

variable {F l : Type u} [Field F] [Field l] [Algebra F l]
  {j : l →ₐ[F] SeparableClosure F}

local notation "K" => SeparableClosure F

/-- Embedding into the geometric Lie algebra reflects equality. -/
theorem lieAlongEmbedding_injective
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (j : l →ₐ[F] K) : Function.Injective (lieAlongEmbedding G j) :=
  (Lie.lieKernelMapLinear_injective_of_injective G j j.injective).comp
    (Lie.kernelBaseChangeLinearEquiv F l G l).injective

private theorem mem_embedding_of_fixed (c : K)
    (hc : ∀ σ : K ≃ₐ[F] K, (∀ a : l, σ (j a) = j a) → σ c = c) :
    ∃ a : l, j a = c := by
  apply AlgHom.mem_fieldRange.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup j.fieldRange,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact hc σ fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
    (AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩)

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

/-- Automorphisms over the field of definition act entrywise on the expansion. -/
theorem Chart.RationalOver.smul_expand (hC : C.RationalOver j) (σ : K ≃ₐ[F] K)
    (hσ : ∀ a : l, σ (j a) = j a) (X : ToralPoint D K) (z : R → K) :
    σ • C.expand (X, z) = C.expand ((galoisValues σ).comp X, fun a => σ (z a)) := by
  have hsum (V : ToralPoint D K) (w : R → K) :
      C.expand (V, w) = C.expand (V, 0) + ∑ a, w a • C.root a := by
    have hr : C.expand (0, w) = ∑ a, w a • C.root a := C.roots w
    rw [← hr, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsum X z, hsum ((galoisValues σ).comp X) (fun a => σ (z a)),
    Denominator.galois_smul_eq, map_add, map_sum,
    ← Denominator.galois_smul_eq, hC.tangent σ hσ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smulₛₗ, ← Denominator.galois_smul_eq, hC.root σ hσ]
  rfl

/-- All coordinates of a Lie vector over `l` come from `l` along `j`. -/
theorem Chart.RationalOver.exists_coordinates (hC : C.RationalOver j)
    (Y : Additive (lieKernel (baseChanged F l C.G) l)) :
    ∃ (X : ToralPoint D l) (z : R → l),
      C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, fun a => j (z a)) =
        lieAlongEmbedding C.G j Y := by
  obtain ⟨⟨V, w⟩, hV⟩ := C.expand.surjective (lieAlongEmbedding C.G j Y)
  have hfix (σ : K ≃ₐ[F] K) (hσ : ∀ a : l, σ (j a) = j a) :
      ((galoisValues σ).comp V, fun a => σ (w a)) = (V, w) := by
    apply C.expand.injective
    rw [← hC.smul_expand σ hσ, hV, Denominator.galois_smul_eq]
    unfold lieAlongEmbedding
    rw [← Lie.kernelCoefficientMap_comp, show σ.toAlgHom.comp j = j from AlgHom.ext hσ]
  have ht (χ : D.X) : ∃ a : l, j a = V χ :=
    mem_embedding_of_fixed _ fun σ hσ =>
      LinearMap.congr_fun (congrArg Prod.fst (hfix σ hσ)) χ
  have hr (a : R) : ∃ b : l, j b = w a :=
    mem_embedding_of_fixed _ fun σ hσ =>
      congrFun (congrArg Prod.snd (hfix σ hσ)) a
  choose X hX using ht
  choose z hz using hr
  let T : ToralPoint D l :=
    { toFun := X
      map_add' := fun a b => j.injective (by
        change j (X (a + b)) = j (X a + X b)
        rw [map_add, hX, hX, hX, map_add])
      map_smul' := fun n a => j.injective (by
        change j (X (n • a)) = j (n • X a)
        rw [map_zsmul, hX, hX, map_zsmul]) }
  have hT : j.toRingHom.toAddMonoidHom.toIntLinearMap.comp T = V := LinearMap.ext hX
  refine ⟨T, z, ?_⟩
  rw [hT, show (fun a => j (z a)) = w from funext hz, hV]

end Descent

section Valuation

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
  {e : ℕ}

/-- On elements of the splitting field, changing from the extended valuation of `F`
to the normalized valuation of `l` multiplies every threshold by `e`. -/
theorem le_embedding_valuation_iff (j : l →ₐ[F] SeparableClosure F)
    (hv : IsValuationExtension F l) (he : IsRamificationIndex F l e) (s : ℝ) (a : l) :
    (s : WithTop ℝ) ≤ algebraicExtensionAddValuation F (SeparableClosure F) (j a) ↔
      (((e : ℝ) * s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation l l a := by
  rw [algebraicExtensionAddValuation_algHom F l (SeparableClosure F) j]
  by_cases ha : a = 0
  · simp [ha]
  let b := Units.mk0 a ha
  have hnorm : (e : ℝ) * ((normOrderUnits F l b).toAdd : ℝ) =
      (Module.finrank F l : ℝ) * localFieldOrder l b :=
    weilNorm_localFieldOrder F l hv he b
  have hdeg : 0 < (Module.finrank F l : ℝ) := by exact_mod_cast Module.finrank_pos
  have horder : algebraicExtensionAddValuation l l a = (localFieldOrder l b : WithTop ℝ) :=
    algebraicExtensionAddValuation_base_unit l l b
  rw [horder, show algebraicExtensionAddValuation F l a = (↑(((normOrderUnits F l b).toAdd : ℝ) /
    Module.finrank F l) : WithTop ℝ) from algebraicExtensionAddValuation_unit_eq F l b,
    WithTop.coe_le_coe, WithTop.coe_le_coe, ← mul_le_mul_iff_right₀ (weilRamificationIndex_pos F l hv he),
    ← mul_div_assoc, hnorm, mul_div_cancel_left₀ _ hdeg.ne']

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Split bounds evaluated on coordinates over `l`. -/
theorem Chart.splitBound_expand_embedding_iff (C : Chart R P)
    (j : l →ₐ[F] SeparableClosure F) (hv : IsValuationExtension F l)
    (he : IsRamificationIndex F l e) (v : ToralPoint D ℚ) (d : ℚ)
    (X : ToralPoint D l) (z : R → l) :
    C.splitBound v d (C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X,
      fun a => j (z a))) ↔
    (∀ χ, (((e : ℝ) * (d : ℝ) : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation l l (X χ)) ∧
      ∀ a : R, (((e : ℝ) * (rootDepth v d a : ℝ) : ℝ) : WithTop ℝ) ≤
        algebraicExtensionAddValuation l l (z a) := by
  rw [Chart.splitBound, LinearEquiv.symm_apply_apply]
  exact and_congr (forall_congr' fun χ => le_embedding_valuation_iff j hv he d (X χ))
    (forall_congr' fun a => le_embedding_valuation_iff j hv he (rootDepth v d a) (z a))

end Valuation
end Langlands.Endoscopy.Weighted.Facet
