import Langlands.GroupScheme.Rational.RootHeisenbergModelComparison
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.GroupScheme.IntegralModel.UnramifiedBuildingSemilinearAction
import Langlands.Geometry.Building.UnramifiedTraceCosetDescent
import Langlands.Geometry.Building.UnramifiedZeroJumpForwardDescent
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent

/-! # Vector coordinates of integral points of a multipliable root model

Let `M` be a model over `𝒪_F` of a multipliable root group `U` over a nonarchimedean local
field `F` whose integral points over the integers of `K = F^ur` are those of the model of adapted
chart data `D`. Every vector `x₀ ∈ Fᵈ` with `x₀ ∈ B_V 𝒪_Kᵈ` is the vector chart coordinate of an
integral point of `M`: the integral points of `D.model` with vector coordinate `x₀` form a
coset of the stable group of integral points with vanishing vector coordinate, which has a
fixed point under `Aut(K/F)` by the coset descent lemma
`MaximalUnramified.exists_fixed_mul_of_unitSquare_scaling`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance unramifiedDescentIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance unramifiedDescentIntegerTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G U U₂ : GroupScheme (Spec (CommRingCat.of F))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    {C : DoubleRootCommutatorPairing i a hj hj₂} {N : HeisenbergNormalForm C} {d m : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of F)),
      (T ⟶ C.V.X) ≃* Multiplicative (Fin d → Γ(T.left, ⊤))}
    {e' : ∀ T : Over (Spec (CommRingCat.of F)),
      (T ⟶ U₂.X) ≃* Multiplicative (Fin m → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (he' : IsNaturalVectorCoordinates e')
    (hb : IsBilinearVectorPairing e e' N.cocycle)

/-- The linear maps `a ↦ (∑ᵢ aᵢ Mᵢₖ)ₖ` commute with scalar multiplication. -/
theorem matrixVec_smul {R' : Type*} [CommRing R'] {n n' : ℕ} (M : Fin n → Fin n' → R') (c : R')
    (x : Fin n → R') :
    VectorBilinearCoordinate.matrixVec M (c • x) = c • VectorBilinearCoordinate.matrixVec M x := by
  funext l
  simp only [VectorBilinearCoordinate.matrixVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace AdaptedChart

variable (D : N.AdaptedChart e e' (fixedFieldIntegers F) (inertiaFixedField F))

include he he' hb in
/-- Integral points of `D.model` with vanishing vector chart coordinates. -/
theorem mem_integralPoints_iff_of_chartVec_eq_zero
    (g : rationalPoints (baseChanged F (inertiaFixedField F) U))
    (hg : chartVec he he' hb g = 0) :
    g ∈ (D.model he he' hb).integralPoints ↔ ∃ b : Fin m → fixedFieldIntegers F,
      chartCenter he he' hb g = VectorBilinearCoordinate.matrixVec
        (fun i j => (D.BW : Matrix (Fin m) (Fin m) (inertiaFixedField F)) i j)
        (fun l => algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (b l)) := by
  rw [D.mem_integralPoints_iff he he' hb, hg]
  have hq : ∀ x : Fin d → fixedFieldIntegers F,
      (fun i => algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (x i)) = 0 →
      VectorBilinearCoordinate.quad D.q
        (fun i => algebraMap (fixedFieldIntegers F) (inertiaFixedField F) (x i)) = 0 := by
    intro x hx
    rw [hx]
    exact VectorBilinearCoordinate.form_zero_left _ _
  constructor
  · rintro ⟨x, b, hv, hc⟩
    have hx := eq_zero_of_matrixVec_eq_zero (inertiaFixedField F) D.BV hv.symm
    exact ⟨b, by rw [hc, hq x hx, add_zero]⟩
  · rintro ⟨b, hc⟩
    have h0 : (fun i => algebraMap (fixedFieldIntegers F) (inertiaFixedField F)
        ((0 : Fin d → fixedFieldIntegers F) i)) = 0 := by
      funext i
      simp
    refine ⟨0, b, ?_, ?_⟩
    · rw [h0]
      exact (VectorBilinearCoordinate.matrixVec_zero
        (fun i j => (D.BV : Matrix (Fin d) (Fin d) (inertiaFixedField F)) i j)).symm
    · rw [hc, hq 0 h0, add_zero]

end AdaptedChart

section Descent

local notation "Kur" => inertiaFixedField F

variable [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
include he he' hb in
/-- **Vector coordinates of integral points.** If the integral points over the integers of
`F^ur` of a model `M` of `U` are those of the model of adapted chart data `D`, every
`x₀ ∈ Fᵈ` with `x₀ ∈ B_V 𝒪ᵈ` is the vector chart coordinate of an integral point of `M`. -/
theorem exists_mem_integralPoints_ratVec_eq (M : IntegralModel ↥𝒪[F] F U)
    (D : N.AdaptedChart e e' (fixedFieldIntegers F) Kur)
    (hpts : M.baseChangeUnramified.integralPoints = (D.model he he' hb).integralPoints)
    (x₀ : Fin d → F) (a₀ : Fin d → fixedFieldIntegers F)
    (ha₀ : (fun l => algebraMap F Kur (x₀ l)) = VectorBilinearCoordinate.matrixVec
      (fun i j => (D.BV : Matrix (Fin d) (Fin d) Kur) i j)
      (fun i => algebraMap (fixedFieldIntegers F) Kur (a₀ i))) :
    ∃ g ∈ M.integralPoints, ratVec he he' hb g = x₀ := by
  classical
  have hstab : ∀ σ : Kur ≃ₐ[F] Kur, ∀ g,
      rationalConjugate F Kur U σ g ∈ (D.model he he' hb).integralPoints ↔
        g ∈ (D.model he he' hb).integralPoints := by
    intro σ g
    rw [← hpts]
    exact M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ g
  let B : Subgroup (rationalPoints (baseChanged F Kur U)) :=
    { carrier := {y | y ∈ (D.model he he' hb).integralPoints ∧ chartVec he he' hb y = 0}
      mul_mem' := fun {x y} hx hy => ⟨Subgroup.mul_mem _ hx.1 hy.1, by
        rw [chartVec_mul he he' hb Kur, hx.2, hy.2, add_zero]⟩
      one_mem' := ⟨Subgroup.one_mem _, chartVec_one he he' hb Kur⟩
      inv_mem' := fun {x} hx => ⟨Subgroup.inv_mem _ hx.1, by
        rw [chartVec_inv he he' hb Kur, hx.2, neg_zero]⟩ }
  have hmemB : ∀ y, y ∈ B ↔
      y ∈ (D.model he he' hb).integralPoints ∧ chartVec he he' hb y = 0 := fun _ => Iff.rfl
  have hB : ∀ σ, ∀ x ∈ B, rationalConjugateAction F Kur U σ x ∈ B := by
    intro σ x hx
    rw [hmemB] at hx ⊢
    rw [rationalConjugateAction_apply]
    refine ⟨(hstab σ x).2 hx.1, ?_⟩
    rw [chartVec_rationalConjugate he he' hb Kur, hx.2]
    funext l
    simp
  have he_mul : ∀ x ∈ B, ∀ y ∈ B,
      chartCenter he he' hb (x * y) = chartCenter he he' hb x + chartCenter he he' hb y :=
    fun x hx y _ => chartCenter_mul_of_chartVec_eq_zero he he' hb Kur ((hmemB x).1 hx).2 y
  have he_inj : ∀ x ∈ B, chartCenter he he' hb x = 0 → x = 1 := by
    intro x hx h0
    exact eq_of_chartVec_eq_of_chartCenter_eq he he' hb
      (((hmemB x).1 hx).2.trans (chartVec_one he he' hb Kur).symm)
      (h0.trans (chartCenter_one he he' hb Kur).symm)
  have he_act : ∀ σ, ∀ x ∈ B, chartCenter he he' hb (rationalConjugateAction F Kur U σ x) =
      fun l => σ (chartCenter he he' hb x l) :=
    fun σ x _ => chartCenter_rationalConjugate he he' hb Kur σ x
  have hsq : ∀ c : Kurˣ, Geometry.Building.MaximalUnramified.valuation F (c : Kur) = 1 →
      ∀ x ∈ B, ∃ y ∈ B, chartCenter he he' hb y = (c : Kur) ^ 2 • chartCenter he he' hb x := by
    intro c hc x hx
    obtain ⟨hxI, hxv⟩ := (hmemB x).1 hx
    obtain ⟨b, hb'⟩ := (D.mem_integralPoints_iff_of_chartVec_eq_zero he he' hb x hxv).1 hxI
    have hcA : (c : Kur) ∈ fixedFieldIntegers F :=
      (Geometry.Building.MaximalUnramified.mem_valuationSubring_iff F _).1
        (by rw [Valuation.mem_valuationSubring_iff, hc])
    let c' : fixedFieldIntegers F := ⟨c, hcA⟩
    obtain ⟨y, hyv, hyc⟩ := exists_chartVec_chartCenter he he' hb Kur 0
      ((c : Kur) ^ 2 • chartCenter he he' hb x)
    refine ⟨y, (hmemB y).2 ⟨(D.mem_integralPoints_iff_of_chartVec_eq_zero he he' hb y hyv).2
      ⟨c' ^ 2 • b, ?_⟩, hyv⟩, hyc⟩
    rw [hyc, hb', ← matrixVec_smul]
    congr 1
  obtain ⟨x, hxa, -⟩ := D.exists_section a₀ 0
  have hw₀I : (D.model he he' hb).integralPointMap x ∈ (D.model he he' hb).integralPoints :=
    ⟨x, rfl⟩
  have hw₀v : chartVec he he' hb ((D.model he he' hb).integralPointMap x) =
      fun l => algebraMap F Kur (x₀ l) := by
    rw [D.chartVec_integralPointMap he he' hb x, hxa, ha₀]
  obtain ⟨E₀, hE₀, hfix₀⟩ := Geometry.Building.exists_finite_fixing_rationalPoint F Kur (G := U)
    ((D.model he he' hb).integralPointMap x)
  have hw₀B : ∀ σ, ((D.model he he' hb).integralPointMap x)⁻¹ *
      rationalConjugateAction F Kur U σ ((D.model he he' hb).integralPointMap x) ∈ B := by
    intro σ
    rw [hmemB, rationalConjugateAction_apply]
    refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₀I) ((hstab σ _).2 hw₀I), ?_⟩
    rw [chartVec_mul he he' hb Kur, chartVec_inv he he' hb Kur,
      chartVec_rationalConjugate he he' hb Kur, hw₀v]
    funext l
    simp only [Pi.add_apply, Pi.neg_apply, AlgEquiv.commutes, neg_add_cancel, Pi.zero_apply]
  have := hE₀
  obtain ⟨b₁, hb₁, hfix⟩ := Geometry.Building.MaximalUnramified.exists_fixed_mul_of_unitSquare_scaling
    (rationalConjugateAction F Kur U) B hB (chartCenter he he' hb) he_mul he_inj he_act hsq E₀
    ((D.model he he' hb).integralPointMap x)
    (fun σ hσ => by rw [rationalConjugateAction_apply]; exact hfix₀ σ hσ) hw₀B
  obtain ⟨g, hg⟩ := exists_rationalExtend_eq_of_fixed_of_isGalois F Kur (G := U)
    (g := (D.model he he' hb).integralPointMap x * b₁) (fun σ => hfix σ)
  refine ⟨g, ?_, ?_⟩
  · rw [← M.mem_integralPoints_rationalExtend_iff_unramified, hg, hpts]
    exact Subgroup.mul_mem _ hw₀I ((hmemB b₁).1 hb₁).1
  · have h := chartVec_rationalExtend he he' hb Kur g
    rw [hg, chartVec_mul he he' hb Kur, hw₀v, ((hmemB b₁).1 hb₁).2, add_zero] at h
    funext l
    exact (algebraMap F Kur).injective (congrFun h l).symm

end Descent

end Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm
