import Langlands.Covering.KazhdanPatterson.HilbertPushoutCovers
import Langlands.Covering.KazhdanPatterson.RealKPSpinPullback

/-! # Comparing the real spin cover with the arithmetic type A pushouts -/

namespace Langlands.KTheory.MilnorK2

variable {F A : Type*} [Field F] [CommGroup A]

/-- The symbols determine a homomorphism on Milnor `K₂`. -/
theorem hom_ext {f g : MilnorK2 F →* A}
    (h : ∀ a b : Fˣ, f (symbol F a b) = g (symbol F a b)) : f = g := by
  apply MonoidHom.ext
  intro k
  obtain ⟨t, rfl⟩ := ofTensor_surjective (F := F) k
  let x := Multiplicative.toAdd t
  change f (ofTensor F (Multiplicative.ofAdd x)) = g (ofTensor F (Multiplicative.ofAdd x))
  clear_value x
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a.toMul b.toMul
  | add x y hx hy =>
    change f (ofTensor F (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) =
      g (ofTensor F (Multiplicative.ofAdd x * Multiplicative.ofAdd y))
    simp only [map_mul, hx, hy]

end Langlands.KTheory.MilnorK2

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open KTheory (MilnorK2 realQuadraticHilbertSymbol)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

private theorem realHilbert_steinberg (a b : ℝˣ) (hab : (a : ℝ) + (b : ℝ) = 1) :
    realQuadraticHilbertSymbol a b = 1 :=
  (KTheory.realQuadraticHilbertSymbol_eq_one_iff a b).mpr (by rintro ⟨ha, hb⟩; linarith)

private theorem realSign_pow (a : rootsOfUnity 2 ℝ) : a ^ 2 = 1 := Subtype.ext a.property

private theorem realHilbert_inv (a b : ℝˣ) : realQuadraticHilbertSymbol⁻¹ a b = realQuadraticHilbertSymbol a b := by
  change (realQuadraticHilbertSymbol a b)⁻¹ = _
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_two, realSign_pow])

private theorem realDegree_two_ne_zero : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num

private theorem realDegree_two_primitive : (primitiveRoots 2 ℝ).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

variable {r : ℕ}

/-- The spin coefficient agrees with the inverse Hilbert map on the identified split type A kernel. -/
theorem realSpinCoefficient_eq_milnor
    (k : MilnorK2 ℝ ≃* (typeASteinbergProjection (r + 2) ℝ).ker)
    (β : TypeARoot ((r + 2) + 1))
    (hk : ∀ a b : ℝˣ, k (MilnorK2.symbol ℝ a b) = typeASteinbergDefect β a b) :
    realSpinSteinbergCoefficient (r + 2) = milnorKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k := by
  have h := MilnorK2.hom_ext (f := (realSpinSteinbergCoefficient (r + 2)).comp k.toMonoidHom)
    (g := (milnorKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k).comp k.toMonoidHom)
    (fun a b => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      conv_lhs => rw [hk, realSpinSteinbergCoefficient_defect]
      rw [milnorKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, MilnorK2.lift_symbol]
      exact (realHilbert_inv a b).symm)
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := k.surjective x
  exact DFunLike.congr_fun h y

/-- In rank one the spin coefficient agrees with the inverse Hilbert map on the symplectic kernel. -/
theorem realSpinCoefficient_eq_symplectic
    (k : SymplecticSteinbergK2 ℝ ≃* (typeASteinbergProjection 1 ℝ).ker)
    (β : TypeARoot 2)
    (hk : ∀ a b : ℝˣ, k (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect β a b) :
    realSpinSteinbergCoefficient 1 = symplecticKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k := by
  have h := SymplecticSteinbergK2.hom_ext (f := (realSpinSteinbergCoefficient 1).comp k.toMonoidHom)
    (g := (symplecticKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k).comp k.toMonoidHom)
    (fun a b => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      conv_lhs => rw [hk, realSpinSteinbergCoefficient_defect]
      rw [symplecticKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply, SymplecticSteinbergK2.lift_symbol]
      exact (realHilbert_inv a b).symm)
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := k.surjective x
  exact DFunLike.congr_fun h y

local notation "A₂" => (rootsOfUnity 2 ℝ)

/-- The section cochain on the normalized cocycle fixes both the base and the coefficients. -/
noncomputable def realSpinNormalizedMapData
    (hc : (typeASteinbergProjection r ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup r ℝ)) (c : ℤ) :
    NormalizedTwoCocycle.MapData
      (steinbergKPCocycle hc (realSpinSteinbergCoefficient r) 2 realDegree_two_ne_zero realSign_pow
        realQuadraticHilbertSymbol c)
      (realSpinKPCocycle r c) (MonoidHom.id A₂) (MonoidHom.id (GeneralLinear r ℝ)) := by
  rw [realSpinKPCocycle_eq_pushout r hc c]
  exact steinbergKPCocycleMapData hc (realSpinSteinbergCoefficient r) 2 realDegree_two_ne_zero realSign_pow
    realQuadraticHilbertSymbol c

/-- The Bruhat-normalized Steinberg cocycle with the spin coefficient gives the same central extension. -/
noncomputable def realSpinNormalizedEquiv
    (hc : (typeASteinbergProjection r ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup r ℝ)) (c : ℤ) :
    (steinbergKPCocycle hc (realSpinSteinbergCoefficient r) 2 realDegree_two_ne_zero realSign_pow
      realQuadraticHilbertSymbol c).Extension ≃* (realSpinKPCocycle r c).Extension :=
  (realSpinNormalizedMapData hc c).toMulEquiv Function.bijective_id Function.bijective_id

/-- Comparison with the normalized Milnor `K₂` pushout over the real field in rank at least two. -/
noncomputable def realMilnorSpinEquiv
    (hc : (typeASteinbergProjection (r + 2) ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup (r + 2) ℝ))
    (k : MilnorK2 ℝ ≃* (typeASteinbergProjection (r + 2) ℝ).ker) (β : TypeARoot ((r + 2) + 1))
    (hk : ∀ a b : ℝˣ, k (MilnorK2.symbol ℝ a b) = typeASteinbergDefect β a b) (c : ℤ) :
    (milnorKPCocycle realDegree_two_primitive realQuadraticHilbertSymbol realHilbert_steinberg hc k c).Extension ≃*
      (realSpinKPCocycle (r + 2) c).Extension := by
  change (steinbergKPCocycle hc (milnorKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k)
    2 realDegree_two_ne_zero (A := A₂) realSign_pow realQuadraticHilbertSymbol c).Extension ≃* _
  rw [← realSpinCoefficient_eq_milnor k β hk]
  exact realSpinNormalizedEquiv hc c

/-- Comparison with the normalized symplectic kernel pushout over the real field in rank one. -/
noncomputable def realSymplecticSpinEquiv
    (hc : (typeASteinbergProjection 1 ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup 1 ℝ))
    (k : SymplecticSteinbergK2 ℝ ≃* (typeASteinbergProjection 1 ℝ).ker) (β : TypeARoot 2)
    (hk : ∀ a b : ℝˣ, k (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect β a b) (c : ℤ) :
    (symplecticKPCocycle realDegree_two_primitive realQuadraticHilbertSymbol realHilbert_steinberg hc k c).Extension ≃*
      (realSpinKPCocycle 1 c).Extension := by
  change (steinbergKPCocycle hc (symplecticKernelCoefficient realQuadraticHilbertSymbol realHilbert_steinberg k)
    2 realDegree_two_ne_zero (A := A₂) realSign_pow realQuadraticHilbertSymbol c).Extension ≃* _
  rw [← realSpinCoefficient_eq_symplectic k β hk]
  exact realSpinNormalizedEquiv hc c

end Langlands.KazhdanPatterson
