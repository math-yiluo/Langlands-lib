import Langlands.Global.FiniteCompletionSphericalWeight
import Langlands.Global.ArchimedeanSphericalWeightIntegrability
import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetPlaces

/-! # Factorization of the adelic Iwasawa weight over the places

For a number field `F`, a finite set `S` of finite places and `g ∈ GL_(m+1)(𝔸_F)` whose
components at the finite places outside `S` lie in `GL_(m+1)(𝒪_v)`, the positive spherical weight
`Langlands.Global.PrimitiveAdelicHeight.iwasawaWeight F (m + 1) s g` is the product of the
archimedean spherical weights `φ_s(g_v)` at the real places, `φ_(2s)(g_w)` at the complex places
and the finite weights of `g_v` at the places of `S`. Write `g = β κ` with `β` upper triangular
and `κ` in the standard compact subgroup: the weight is `∏_i |β_(i i)|_𝔸 ^ s_i`, the idele norm is
the product of the local norms, and at a finite place outside `S` the diagonal entries of
`β_v = g_v κ_v⁻¹ ∈ GL_(m+1)(𝒪_v)` have norm one.
-/

noncomputable section

open NumberField
open scoped BigOperators NNReal

namespace Langlands.Global.IwasawaWeightPlaceFactorization

open Langlands.GeneralLinear Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.FiniteCompletionSphericalWeight
open Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
open Langlands.NormalizedIntertwining.Archimedean.SphericalWeight

universe u

variable {F : Type u} [Field F] [NumberField F] {m : ℕ}

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

/-! ### Local components -/

/-- The component of an adelic matrix at a finite place. -/
def finiteComponent (v : FinitePlace F) (g : AdelicGL F (m + 1)) :
    GeneralLinear (m + 1) (FiniteCompletion F v) :=
  Matrix.GeneralLinearGroup.map (finiteProjection F v) g

theorem finiteComponent_apply (v : FinitePlace F) (g : AdelicGL F (m + 1)) (i j : Fin (m + 1)) :
    (finiteComponent v g).val i j = finiteProjection F v (g.val i j) :=
  rfl

theorem finiteComponent_mul (v : FinitePlace F) (g h : AdelicGL F (m + 1)) :
    finiteComponent v (g * h) = finiteComponent v g * finiteComponent v h :=
  map_mul _ _ _

/-- The component of an adelic matrix at a real place. -/
abbrev realPart (v : RP) (g : AdelicGL F (m + 1)) : GeneralLinear (m + 1) ℝ :=
  realComponent (m + 1) v (AdelicGL.infinite F (m + 1) g)

/-- The component of an adelic matrix at a complex place. -/
abbrev complexPart (w : CP) (g : AdelicGL F (m + 1)) : GeneralLinear (m + 1) ℂ :=
  complexComponent (m + 1) w (AdelicGL.infinite F (m + 1) g)

/-- The adelic matrices whose components at the finite places outside `S` lie in
`GL_(m+1)(𝒪_v)`. -/
def IsIntegralOutside (S : Finset (FinitePlace F)) (g : AdelicGL F (m + 1)) : Prop :=
  ∀ v ∉ S, finiteComponent v g ∈ integralGL v m

/-! ### The components of an Iwasawa factorization -/

section Factorization

variable {β κ : AdelicGL F (m + 1)}

theorem finiteComponent_mem_integralGL (v : FinitePlace F) (hκ : κ ∈ standardCompact F (m + 1)) :
    finiteComponent v κ ∈ integralGL v m := by
  have h := (FiniteAdelicGL.mem_standardIntegral _ _ _).1
    ((mem_standardCompact_iff F (m + 1) κ).1 hκ).2
  exact (mem_integralGL_iff v).2 ⟨fun i j => h.1 i j v, fun i j => h.2 i j v⟩

theorem finiteComponent_isUpperTriangular (v : FinitePlace F)
    (hβ : β ∈ upperTriangularSubgroup (m + 1) (Adeles F)) :
    (finiteComponent v β).val.IsUpperTriangular := by
  intro i j hij
  rw [finiteComponent_apply, (mem_upperTriangularSubgroup_iff β).1 hβ i j hij, map_zero]

theorem realPart_isUpperTriangular (v : RP)
    (hβ : β ∈ upperTriangularSubgroup (m + 1) (Adeles F)) :
    (realPart v β).val.IsUpperTriangular := by
  intro i j hij
  rw [realComponent_apply]
  change realPlaceHom v (β.val i j).1 = 0
  rw [(mem_upperTriangularSubgroup_iff β).1 hβ i j hij]
  exact map_zero _

theorem complexPart_isUpperTriangular (w : CP)
    (hβ : β ∈ upperTriangularSubgroup (m + 1) (Adeles F)) :
    (complexPart w β).val.IsUpperTriangular := by
  intro i j hij
  rw [complexComponent_apply]
  change complexPlaceHom w (β.val i j).1 = 0
  rw [(mem_upperTriangularSubgroup_iff β).1 hβ i j hij]
  exact map_zero _

variable {g : AdelicGL F (m + 1)} (hg : g = β * κ)
  (hβ : β ∈ upperTriangularSubgroup (m + 1) (Adeles F)) (hκ : κ ∈ standardCompact F (m + 1))
include hg hβ hκ

theorem sphericalWeight_realPart (v : RP) (s : Fin (m + 1) → ℝ) :
    sphericalWeight s (realPart v g) = ∏ i, ‖(β.val i i).1 v.1‖ ^ s i := by
  have hκv := realComponent_mem_unitaryCompact (m + 1) v
    ((mem_standardCompact_iff F (m + 1) κ).1 hκ).1
  rw [sphericalWeight_eq s (b := (realPart v β).val) (κ := (realPart v κ).val)
    (by simp only [hg, realPart, map_mul, realComponent_mul, Units.val_mul])
    (realPart_isUpperTriangular v hβ)
    (Matrix.mem_unitaryGroup_iff.mp hκv)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [realComponent_apply, norm_realPlaceHom]
  rfl

theorem sphericalWeight_complexPart (w : CP) (s : Fin (m + 1) → ℝ) :
    sphericalWeight (fun i => 2 * s i) (complexPart w g) =
      ∏ i, ‖(β.val i i).1 w.1‖ ^ (2 * s i) := by
  have hκw := complexComponent_mem_unitaryCompact (m + 1) w
    ((mem_standardCompact_iff F (m + 1) κ).1 hκ).1
  rw [sphericalWeight_eq _ (b := (complexPart w β).val) (κ := (complexPart w κ).val)
    (by simp only [hg, complexPart, map_mul, complexComponent_mul, Units.val_mul])
    (complexPart_isUpperTriangular w hβ)
    (Matrix.mem_unitaryGroup_iff.mp hκw)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [complexComponent_apply, norm_complexPlaceHom]
  rfl

theorem finiteWeight_finiteComponent (v : FinitePlace F) (s : Fin (m + 1) → ℝ) :
    finiteWeight v s (finiteComponent v g) = ∏ i, ‖(β.val i i).2 v‖ ^ s i := by
  rw [hg, finiteComponent_mul]
  exact finiteWeight_upperTriangular_mul v s (finiteComponent_isUpperTriangular v hβ)
    (finiteComponent_mem_integralGL v hκ)

theorem norm_diag_eq_one {v : FinitePlace F} (hv : finiteComponent v g ∈ integralGL v m)
    (i : Fin (m + 1)) : ‖(β.val i i).2 v‖ = 1 := by
  have hb : finiteComponent v β = finiteComponent v g * (finiteComponent v κ)⁻¹ := by
    rw [hg, finiteComponent_mul, mul_inv_cancel_right]
  have hmem : finiteComponent v β ∈ integralGL v m := by
    rw [hb]
    exact mul_mem hv (inv_mem (finiteComponent_mem_integralGL v hκ))
  exact norm_diag_eq_one_of_mem_integralGL v (finiteComponent_isUpperTriangular v hβ) hmem i

end Factorization

/-! ### The factorization -/

open scoped Classical

/-- Regrouping a product over `i` of powers of products over places as products over places. -/
theorem prod_rpow_regroup {ι α γ δ : Type*} [Fintype ι] [Fintype α] [Fintype γ] [Fintype δ]
    (s : ι → ℝ) (a : ι → α → ℝ) (c : ι → γ → ℝ) (f : ι → δ → ℝ) (ha : ∀ i x, 0 ≤ a i x)
    (hc : ∀ i y, 0 ≤ c i y) (hf : ∀ i z, 0 ≤ f i z) :
    ∏ i, ((∏ x, a i x) * (∏ y, c i y ^ 2) * ∏ z, f i z) ^ s i =
      (∏ x, ∏ i, a i x ^ s i) * (∏ y, ∏ i, c i y ^ (2 * s i)) * ∏ z, ∏ i, f i z ^ s i := by
  have key : ∀ i, ((∏ x, a i x) * (∏ y, c i y ^ 2) * ∏ z, f i z) ^ s i =
      (∏ x, a i x ^ s i) * (∏ y, c i y ^ (2 * s i)) * ∏ z, f i z ^ s i := by
    intro i
    have h2 : ∀ y, c i y ^ (2 * s i) = (c i y ^ 2) ^ s i := fun y => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hc i y), Nat.cast_ofNat]
    simp only [h2]
    rw [Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun x _ => ha i x)
        (Finset.prod_nonneg fun y _ => pow_nonneg (hc i y) 2))
        (Finset.prod_nonneg fun z _ => hf i z),
      Real.mul_rpow (Finset.prod_nonneg fun x _ => ha i x)
        (Finset.prod_nonneg fun y _ => pow_nonneg (hc i y) 2),
      Real.finsetProd_rpow _ _ (fun x _ => ha i x),
      Real.finsetProd_rpow _ _ (fun y _ => pow_nonneg (hc i y) 2),
      Real.finsetProd_rpow _ _ (fun z _ => hf i z)]
  rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_comm (f := fun i x => a i x ^ s i), Finset.prod_comm (f := fun i y => c i y ^ (2 * s i)),
    Finset.prod_comm (f := fun i z => f i z ^ s i)]

/-- **Factorization of the Iwasawa weight.** If the finite components of `g` outside `S` lie in
`GL_(m+1)(𝒪_v)`, the weight `iwasawaWeight F (m + 1) s g` is the product of the spherical weights
`φ_s` at the real places, `φ_(2s)` at the complex places and the finite weights at the places
of `S`. -/
theorem iwasawaWeight_eq_prod (S : Finset (FinitePlace F)) (s : Fin (m + 1) → ℝ)
    {g : AdelicGL F (m + 1)} (hg : IsIntegralOutside S g) :
    iwasawaWeight F (m + 1) s g =
      (∏ v : RP, sphericalWeight s (realPart v g)) *
        (∏ w : CP, sphericalWeight (fun i => 2 * s i) (complexPart w g)) *
          ∏ v : S, finiteWeight v.1 s (finiteComponent v.1 g) := by
  obtain ⟨β, κ, hgβκ, hβ, hκ⟩ := exists_isStandardIwasawaFactorization F (m + 1) g
  have hW : iwasawaWeight F (m + 1) s g =
      ∏ i, ((∏ v, ‖(β.val i i).1 v‖ ^ v.mult) * ∏ᶠ v, ‖(β.val i i).2 v‖) ^ s i := by
    rw [hgβκ, iwasawaWeight_borel_mul_compact F (m + 1) s ⟨β, hβ⟩ ⟨κ, hκ⟩]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hN : upperTriangularNorm F (m + 1) i ⟨β, hβ⟩ =
        IdeleAbsoluteValue.full F (upperTriangularDiagonal F (m + 1) ⟨β, hβ⟩ i) := rfl
    rw [hN, IdeleAbsoluteValue.coe_full]
    rfl
  have hfin : ∀ i, ∏ᶠ v, ‖(β.val i i).2 v‖ = ∏ v : S, ‖(β.val i i).2 v.1‖ := by
    intro i
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ ?_, ← Finset.prod_coe_sort]
    rw [Function.mulSupport_subset_iff']
    intro v hv
    exact norm_diag_eq_one hgβκ hβ hκ (hg v hv) i
  have hinf : ∀ i, ∏ v, ‖(β.val i i).1 v‖ ^ v.mult =
      (∏ v : RP, ‖(β.val i i).1 v.1‖) * ∏ w : CP, ‖(β.val i i).1 w.1‖ ^ 2 := by
    intro i
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by rw [InfinitePlace.mult_isReal v, pow_one]
    · exact Finset.prod_congr rfl fun w _ => by rw [InfinitePlace.mult_isComplex w]
  have hR : ∀ v : RP, sphericalWeight s (realPart v g) = ∏ i, ‖(β.val i i).1 v.1‖ ^ s i :=
    fun v => sphericalWeight_realPart hgβκ hβ hκ v s
  have hC : ∀ w : CP, sphericalWeight (fun i => 2 * s i) (complexPart w g) =
      ∏ i, ‖(β.val i i).1 w.1‖ ^ (2 * s i) :=
    fun w => sphericalWeight_complexPart hgβκ hβ hκ w s
  have hF : ∀ v : S, finiteWeight v.1 s (finiteComponent v.1 g) =
      ∏ i, ‖(β.val i i).2 v.1‖ ^ s i :=
    fun v => finiteWeight_finiteComponent hgβκ hβ hκ v.1 s
  rw [hW]
  simp only [hfin, hinf, hR, hC, hF]
  exact prod_rpow_regroup s _ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _)

end Langlands.Global.IwasawaWeightPlaceFactorization
