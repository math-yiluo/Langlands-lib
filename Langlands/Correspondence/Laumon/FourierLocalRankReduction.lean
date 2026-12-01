import Langlands.Correspondence.Laumon.InfinityRankInvariants
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.InfinityMonodromyLadic
import Langlands.Correspondence.Laumon.FourierWeilComparisonProof

/-!
# Laumon's conductor formulas for the ranks of the transform, from their inputs

`FourierLocalRankReduction` states that fourteen named propositions imply
`FourierLocalRankStatement`, Laumon's Proposition (2.3.1.1) and its inverse forms (Laumon 1987,
pp. 158–159), and `fourierLocalRank_of_inputs` proves this implication.

The proof follows Laumon's: the stalk rank of `K' = FTψ(K)` at a point is an Euler
characteristic, computed by the Grothendieck–Ogg–Shafarevich formula on the affine line. For
`K` with perverse Weil realization only `V = (𝓗⁻¹K)_{η_∞}` contributes at `∞`, and the Swan
conductor of `V ⊗ Lψ(a x)` is computed slope by slope through Laumon's Proposition (2.1.2.7).
The generic rank of `K'` is its stalk rank at a point under a parameter `a₁` of a large finite
extension of `k` that avoids the finitely many points where `K'` is not lisse and the finitely
many parameters at which the slope-one part of `V` does not keep its Swan conductor. The inverse
forms are the direct forms for `K'`, through Fourier inversion `FTψ(FTψ(K)) ≅ (-1)^*K(-1)`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open ValuativeRel
open Langlands.Ramification.Local (localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Glue

variable (k : Type u) [Field k]

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- For `ψ ≠ 1` the arithmetic transform of a complex with perverse Weil realization has perverse
Weil realization. -/
theorem isCurvePerverse_arithmeticFourier (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)) := by
  let _ : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
  obtain ⟨e, -⟩ := arithmeticFourierWeilComparison k ℓ ψ
  exact ObjectProperty.prop_of_iso WeilComplex.curvePerverse (e.app K).symm
    ((isCurvePerverse_fourierTransform_obj_iff ψ hψ _).2 hK)

end Glue

section IsoInvariance

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Isomorphic complexes have the same generic rank. -/
theorem genericRank_eq_of_iso (X : Scheme.{u}) [IsIntegral X]
    {K L : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧} (e : K ≅ L) :
    genericRank ℓ X K = genericRank ℓ X L := by
  have h : ∀ i : ℤ,
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X (curveCohomologySheaf ℓ X K i)) =
        Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X (curveCohomologySheaf ℓ X L i)) :=
    fun i => ((WeilCoefficients.toModuleCat ℓ).mapIso
      ((ProEtale.stalkFunctor ℓ (genericGeometricPoint X)).mapIso
        ((ProEtale.AdicSheaf.forget X).mapIso
          ((ProEtale.adicSheafEquivCondensedMod ℓ X).inverse.mapIso
            ((DerivedCategory.homologyFunctor _ i).mapIso
              ((ObjectProperty.ι _).mapIso e)))))).toLinearEquiv.finrank_eq
  unfold genericRank
  simp_rw [h]

variable (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

end IsoInvariance

section FirstFormula

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The sum `Σ_x deg(x) a_x(K)` over the closed points of `A`. -/
abbrev conductorSum (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) : ℝ :=
  ∑ᶠ x : (fourierLine k).left.finitePoints,
    ((fourierLine k).hom.degreeOver x.1 : ℝ) * totalConductor k ℓ (fourierLine k) K x

/-- **The stalk rank of the transform at a point under `a₁ ∈ k₁`** (first formula of
`FourierLocalRankStatement`, for every complex `K`). -/
theorem stalkRank_arithmeticFourier_baseChangePoint_eq_conductors
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] (a₁ : k₁)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k k₁ a₁) :
    (stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z : ℝ) =
      -(genericRank ℓ (fourierLine k).left K : ℝ) + conductorSum K +
        infinitySwan k₁ ℓ (fourierBaseChange k ℓ k₁ K ⊗
          fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁) := by
  set K₁ := fourierBaseChange k ℓ k₁ K
  set ψ₁ := traceCharacter k ψ k₁
  have h1 := (hFSEC k ℓ ψ K).2.2 k₁ a₁ z hz
  have h2 := hN1 k₁ ℓ (K₁ ⊗ fourierFibreKernel k₁ ℓ ψ₁ a₁)
  have h3 := hN3 k₁ ℓ ψ₁ a₁ K₁
  have h4 := hN1 k₁ ℓ K₁
  have h5 := hN1 k ℓ K
  have h6 := hCE k k₁ ℓ K
  have h7 := infinitySwan_fourierBaseChange hF2 k₁ K
  rw [h3.1, finsum_congr fun x => by rw [h3.2.1 x]] at h2
  rw [h1]
  push_cast
  rw [h6] at h4
  unfold conductorSum
  linarith

/-- **The stalk rank of the transform at the origin**: `r_0(K') = -r(K) + Σ deg(x) a_x(K) +
s_∞(K)`, for every complex `K`. -/
theorem stalkRank_arithmeticFourier_origin_eq_conductors
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k 0) :
    (stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z : ℝ) =
      -(genericRank ℓ (fourierLine k).left K : ℝ) + conductorSum K + infinitySwan k ℓ K := by
  rw [(hFSEC k ℓ ψ K).2.1 z hz]
  have h5 := hN1 k ℓ K
  push_cast
  unfold conductorSum
  linarith

end FirstFormula

section Slopes

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The dimension `d_μ = dim V_μ` of the slope-`μ` summand of the local monodromy
`V = (𝓗⁻¹K)_{η_∞}` at `∞`, as a real number. -/
abbrev slopeDim (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (μ : ℝ) : ℝ :=
  (Module.finrank (PadicAlgCl ℓ)
    (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ) : ℝ)

/-- The local monodromy at `∞` has finitely many slopes. -/
theorem finite_support_slopeDim (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) : (Function.support fun μ : ℝ => Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ)).Finite :=
  finite_support_finrank_slopeSummand _ (laurentSeries_residue_natCast_ne_zero k ℓ)
    (isEmbedding_galoisId k) (le_range_galoisId k _) _
    (isLadicContinuous_infinityMonodromy k ℓ K n)
    (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K n)

/-- `r(K) = -(Σ_{μ < 1} d_μ + d_1 + Σ_{μ > 1} d_μ)` when only degree `-1` contributes at `∞`. -/
theorem genericRank_eq_neg_slopeDim (hN2 : InfinityMonodromyRankStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    (genericRank ℓ (fourierLine k).left K : ℝ) =
      -((∑ᶠ μ ∈ Set.Iio (1 : ℝ), slopeDim K μ) + slopeDim K 1 +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), slopeDim K μ) := by
  rw [genericRank_eq_neg_finrank hN2 K hK, Int.cast_neg, Int.cast_natCast,
    finrank_eq_Iio_add_one_add_Ioi _ (laurentSeries_residue_natCast_ne_zero k ℓ)
      (isEmbedding_galoisId k) (le_range_galoisId k _) _
      (isLadicContinuous_infinityMonodromy k ℓ K (-1))
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K (-1))]

/-- `s_∞(K) = -(Σ_{μ < 1} μ d_μ + d_1 + Σ_{μ > 1} μ d_μ)` when only degree `-1` contributes at
`∞`. -/
theorem infinitySwan_eq_neg_slopeDim
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    infinitySwan k ℓ K =
      -((∑ᶠ μ ∈ Set.Iio (1 : ℝ), μ * slopeDim K μ) + slopeDim K 1 +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K μ) := by
  rw [infinitySwan_eq_neg K hK,
    ladicSwan_eq_Iio_add_one_add_Ioi _ (laurentSeries_residue_natCast_ne_zero k ℓ)
      (isEmbedding_galoisId k) (le_range_galoisId k _) _
      (isLadicContinuous_infinityMonodromy k ℓ K (-1))
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K (-1))]

/-- `r_I(K) = -Σ_{μ ∈ I} d_μ` when only degree `-1` contributes at `∞`. -/
theorem infinitySlopeRank_eq_neg_slopeDim
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (I : Set ℝ) :
    (infinitySlopeRank k ℓ K I : ℝ) = -∑ᶠ μ ∈ I, slopeDim K μ := by
  rw [infinitySlopeRank_eq_neg_of_concentrated K hK I, Int.cast_neg,
    intCast_finsum_mem ((finite_support_slopeDim K (-1)).subset fun μ hμ h =>
      hμ (by simp only [h, Nat.cast_zero])) I]
  simp only [Int.cast_natCast]

omit [Fact (ringChar k ≠ ℓ)] in
/-- `s_I(K) = -Σ_{μ ∈ I} μ d_μ` when only degree `-1` contributes at `∞`. -/
theorem infinitySlopeSwan_eq_neg_slopeDim
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (I : Set ℝ) :
    infinitySlopeSwan k ℓ K I = -∑ᶠ μ ∈ I, μ * slopeDim K μ :=
  infinitySlopeSwan_eq_neg_of_concentrated K hK I

omit [Fact (ringChar k ≠ ℓ)] in
/-- There are no negative slopes: `d_μ = 0` for `μ < 0`. -/
theorem slopeDim_of_neg (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    {μ : ℝ} (hμ : μ < 0) : slopeDim K μ = 0 := by
  simp only [slopeDim, Submodule.finrank_eq_zero.2 (slopeSummand_of_neg _ _ hμ), Nat.cast_zero]

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, so does that of `𝓗ⁿK_{k₁}`
for a finite extension `k₁` of `k`. -/
theorem finrank_infinityMonodromy_fourierBaseChange_eq_zero
    (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)] :
    ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ)
      (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) = 0 :=
  fun n hn => (finrank_infinityMonodromy_fourierBaseChange hF2 k₁ K n
    (isLadicContinuous_infinityMonodromy k ℓ K n)
    (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K n)
    (isLadicContinuous_infinityMonodromy k₁ ℓ _ n)
    (isLadicDefinedOverFiniteExtension_infinityMonodromy k₁ ℓ _ n)).trans (hK n hn)

/-- The character `ψ ∘ Tr_{k₁/k}` of a finite extension is nontrivial if `ψ` is: the trace of a
finite separable extension is surjective. -/
theorem traceCharacter_ne_one_of_ne_one {E : Type*} [CommMonoid E] {ψ : AddChar k E} (hψ : ψ ≠ 1)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] : traceCharacter k ψ k₁ ≠ 1 := by
  intro h
  apply hψ
  ext x
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective k k₁ x
  simpa using DFunLike.congr_fun h y

end Slopes

section Twisted

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- For `a₁ ≠ 0`, the signed Swan conductor at `∞` of `K_{k₁} ⊗ Lψ∘Tr(a₁ x)` splits at the
slope `1` (`SwanOneTensorStatement`):
`s_∞(K_{k₁} ⊗ L) = -(Σ_{μ < 1} d_μ + s(V_1 ⊗ L) + Σ_{μ > 1} μ d_μ)`, the middle term being minus
the signed twisted slope-one Swan conductor. -/
theorem infinitySwan_tensor_fourierFibreKernel_eq
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    (hN3 : FourierKernelTwistStatement.{u}) (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (hF3 : InfinityKernelLineStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (a₁ : k₁) (ha₁ : a₁ ≠ 0) :
    infinitySwan k₁ ℓ (fourierBaseChange k ℓ k₁ K ⊗
        fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁) =
      -((∑ᶠ μ ∈ Set.Iio (1 : ℝ), slopeDim K μ) -
        slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁ +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K μ) := by
  have hK₁ := finrank_infinityMonodromy_fourierBaseChange_eq_zero hF2 K hK k₁
  obtain ⟨χ, -, hχeq, hχswan⟩ :=
    hF3 k₁ ℓ (traceCharacter k ψ k₁) (traceCharacter_ne_one_of_ne_one hψ k₁)
  let φ := (hχeq a₁).some
  have hχc : IsLadicContinuous ℓ (ladicCharacterLine (χ a₁)) :=
    IsLadicContinuous.of_equiv ℓ φ (isLadicContinuous_infinityMonodromy k₁ ℓ _ 0)
  have hχd : IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine (χ a₁)) :=
    IsLadicDefinedOverFiniteExtension.of_equiv ℓ φ
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k₁ ℓ _ 0)
  have hS := (hSwan (LaurentSeries k₁) (SeparableClosure (LaurentSeries k₁)) ℓ
    (laurentSeries_residue_natCast_ne_zero k₁ ℓ) _ (MonoidHom.id _) (isEmbedding_galoisId k₁)
    (le_range_galoisId k₁ _) (χ a₁) hχc hχd (hχswan a₁ ha₁)
    (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1))
    (isLadicContinuous_infinityMonodromy k₁ ℓ _ (-1))
    (isLadicDefinedOverFiniteExtension_infinityMonodromy k₁ ℓ _ (-1))).2.2.2.2.1
  rw [infinitySwan_tensor_fourierFibreKernel hN3 _ hK₁ _ a₁ φ,
    slopeOneTwistedSwan_eq_neg_of_concentrated _ hK₁ _ a₁ φ, hS]
  simp only [hF2 k ℓ k₁ K (-1), slopeDim, Set.mem_Iio, Set.mem_Ioi]
  unfold slopeOneSwan
  ring

end Twisted

section NeZero

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The stalk rank of the transform at a point under `a₁ ≠ 0`**: when only degree `-1`
contributes at `∞`,
`r_z(K') = Σ deg(x) a_x(K) + d_1 + Σ_{μ > 1} d_μ - Σ_{μ > 1} μ d_μ + s₁'(a₁)`, where `s₁'(a₁)` is
the signed Swan conductor of the twisted slope-one part over `k₁`. -/
theorem stalkRank_arithmeticFourier_of_ne_zero
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (a₁ : k₁) (ha₁ : a₁ ≠ 0)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierBaseChangePoint k k₁ a₁) :
    (stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z : ℝ) =
      conductorSum K + slopeDim K 1 + (∑ᶠ μ ∈ Set.Ioi (1 : ℝ), slopeDim K μ) -
        (∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K μ) +
        slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁ := by
  rw [stalkRank_arithmeticFourier_baseChangePoint_eq_conductors hFSEC hN1 hN3 hCE hF2 ψ K k₁ a₁ z
      hz,
    infinitySwan_tensor_fourierFibreKernel_eq hSwan hN3 hF2 hF3 hψ K hK k₁ a₁ ha₁,
    genericRank_eq_neg_slopeDim hN2 K hK]
  ring

end NeZero

section LargeExtension

/-- A finite field has finite extensions, inside an algebraic closure, with more than `N`
elements. -/
theorem exists_finiteDimensional_lt_card (k : Type u) [Field k] [Fintype k] (N : ℕ) :
    ∃ k₁ : IntermediateField k (AlgebraicClosure k), FiniteDimensional k k₁ ∧
      N < Nat.card k₁ := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (AlgebraicClosure k) (N + 1)
  have hfd : FiniteDimensional k (IntermediateField.adjoin k (s : Set (AlgebraicClosure k))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨_, hfd, ?_⟩
  have : Finite (IntermediateField.adjoin k (s : Set (AlgebraicClosure k))) :=
    Module.finite_of_finite k
  have hinj : Function.Injective (fun x : (s : Set (AlgebraicClosure k)) =>
      (⟨x.1, IntermediateField.subset_adjoin k _ x.2⟩ :
        IntermediateField.adjoin k (s : Set (AlgebraicClosure k)))) :=
    fun x y h => Subtype.ext (congrArg
      (fun w : IntermediateField.adjoin k (s : Set (AlgebraicClosure k)) =>
        (w : AlgebraicClosure k)) h)
  calc N < N + 1 := Nat.lt_succ_self N
    _ = Nat.card (s : Set (AlgebraicClosure k)) := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hs]
    _ ≤ _ := Nat.card_le_card_of_injective _ hinj

end LargeExtension

section GenericRank

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The generic rank of the transform**: for `K` with perverse Weil realization,
`r(K') = Σ deg(x) a_x(K) + Σ_{μ > 1} d_μ - Σ_{μ > 1} μ d_μ`. It is the stalk rank of `K'` at the
point under a parameter `a₁ ≠ 0` of a large finite extension `k₁` where `K'` is lisse and the
twisted slope-one part has Swan conductor `d_1`; the parameters failing one of these conditions
are at most `1 + d_1 + Σ_{a_x(K') ≠ 0} deg(x)`. -/
theorem genericRank_arithmeticFourier
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    (genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) :
      ℝ) = conductorSum K + (∑ᶠ μ ∈ Set.Ioi (1 : ℝ), slopeDim K μ) -
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K μ := by
  classical
  have hK'p := isCurvePerverse_arithmeticFourier k ℓ ψ hψ K hKp
  have hF := ((hLT k ℓ (fourierLine k)).2.1
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)).2.2.2.2.2.2.2
  obtain ⟨k₁, hk₁, hcard⟩ := exists_finiteDimensional_lt_card k
    (1 + Module.finrank (PadicAlgCl ℓ)
        (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) 1) +
      ∑ x ∈ hF.toFinset, (fourierLine k).hom.degreeOver x.1)
  have : Finite k₁ := Module.finite_of_finite k
  let _ : Fintype k₁ := Fintype.ofFinite k₁
  have : Fact (ringChar k₁ ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k k₁]; exact Fact.out⟩
  obtain ⟨χ, hχadd, hχeq, hχswan⟩ :=
    hF3 k₁ ℓ (traceCharacter k ψ k₁) (traceCharacter_ne_one_of_ne_one hψ k₁)
  have hχc : ∀ a, IsLadicContinuous ℓ (ladicCharacterLine (χ a)) := fun a =>
    IsLadicContinuous.of_equiv ℓ (hχeq a).some (isLadicContinuous_infinityMonodromy k₁ ℓ _ 0)
  have hχd : ∀ a, IsLadicDefinedOverFiniteExtension ℓ (ladicCharacterLine (χ a)) := fun a =>
    IsLadicDefinedOverFiniteExtension.of_equiv ℓ (hχeq a).some
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k₁ ℓ _ 0)
  obtain ⟨S, hScard, hS⟩ := exists_finset_slopeOneSwan_eq (MonoidHom.id _) hSwan
    (laurentSeries_residue_natCast_ne_zero k₁ ℓ) (isEmbedding_galoisId k₁)
    (le_range_galoisId k₁ _) χ hχadd hχc hχd hχswan
    (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) (-1))
    (isLadicContinuous_infinityMonodromy k₁ ℓ _ (-1))
    (isLadicDefinedOverFiniteExtension_infinityMonodromy k₁ ℓ _ (-1))
  have hd₁ := hF2 k ℓ k₁ K (-1) 1
  rw [hd₁] at hScard hS
  -- the parameters lying over the points where `K'` is not lisse
  let T : Finset k₁ := hF.toFinset.biUnion fun x =>
    Finset.univ.filter fun a₁ => fourierBaseChangePoint k k₁ a₁ = x.1
  have hT : T.card ≤ ∑ x ∈ hF.toFinset, (fourierLine k).hom.degreeOver x.1 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => ?_)
    have he : ((Finset.univ.filter fun a₁ : k₁ => fourierBaseChangePoint k k₁ a₁ = x.1 :
        Finset k₁) : Set k₁) = {a₁ | fourierBaseChangePoint k k₁ a₁ = x.1} := by
      ext
      simp
    rw [← Set.ncard_coe_finset, he]
    exact (hN6 k).2.2 k₁ x
  have hB : (insert 0 (S ∪ T)).card < (Finset.univ : Finset k₁).card := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card]
    refine lt_of_le_of_lt ?_ hcard
    have h1 := Finset.card_insert_le (0 : k₁) (S ∪ T)
    have h2 := Finset.card_union_le S T
    omega
  obtain ⟨a₁, -, ha₁B⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  have ha₁0 : a₁ ≠ 0 := fun h => ha₁B (h ▸ Finset.mem_insert_self _ _)
  have ha₁S : a₁ ∉ S := fun h => ha₁B (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have ha₁T : a₁ ∉ T := fun h => ha₁B (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  let z : (fourierLine k).left.finitePoints := ⟨_, ((hN6 k).1 k₁ a₁).1⟩
  have hz0 : totalConductor k ℓ (fourierLine k)
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z = 0 := by
    by_contra h
    exact ha₁T (Finset.mem_biUnion.2 ⟨z, hF.mem_toFinset.2 h,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
  have hrz := ((hCPL k ℓ (fourierLine k) _ hK'p z).2.2.2.1).1 hz0
  have htw : slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁ =
      -slopeDim K 1 := by
    rw [slopeOneTwistedSwan_eq_neg_of_concentrated _
      (finrank_infinityMonodromy_fourierBaseChange_eq_zero hF2 K hK k₁) _ a₁ (hχeq a₁).some,
      hS a₁ ha₁0 ha₁S]
  have h := stalkRank_arithmeticFourier_of_ne_zero hFSEC hN1 hN2 hN3 hCE hF2 hF3 hSwan hψ K hK k₁
    a₁ ha₁0 z rfl
  rw [hrz, htw] at h
  rw [h]
  ring

end GenericRank

section Forward

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **(i)** `r(K') = Σ deg(x) a_x(K) - r_{]1,∞[}(K) + s_{]1,∞[}(K)` for `K` with perverse Weil
realization. -/
theorem genericRank_arithmeticFourier_eq
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    (genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) :
      ℝ) = conductorSum K - infinitySlopeRank k ℓ K (Set.Ioi 1) +
        infinitySlopeSwan k ℓ K (Set.Ioi 1) := by
  rw [genericRank_arithmeticFourier hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ K hKp hK,
    infinitySlopeRank_eq_neg_slopeDim K hK, infinitySlopeSwan_eq_neg_slopeDim K hK]
  ring

/-- **(ii)** For `a₁ ≠ 0` and `z` under `a₁`,
`r_z(K') = r(K') - r_{1}(K) + s((K_{k₁})_1 ⊗ Lψ∘Tr(a₁ x))`, for `K` with perverse Weil
realization. -/
theorem stalkRank_arithmeticFourier_of_ne_zero_eq
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (a₁ : k₁) (z : (fourierLine k).left.finitePoints) (ha₁ : a₁ ≠ 0)
    (hz : z.1 = fourierBaseChangePoint k k₁ a₁) :
    (stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z : ℝ) =
      genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) -
        infinitySlopeRank k ℓ K {1} +
        slopeOneTwistedSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) (traceCharacter k ψ k₁) a₁ := by
  rw [stalkRank_arithmeticFourier_of_ne_zero hFSEC hN1 hN2 hN3 hCE hF2 hF3 hSwan hψ K hK k₁ a₁ ha₁
      z hz,
    genericRank_arithmeticFourier hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ K hKp hK,
    infinitySlopeRank_eq_neg_slopeDim K hK, finsum_mem_singleton]
  ring

/-- **(iii)** At the origin, `r_0'(K') = r(K') - r_{[0,1[}(K) + s_{[0,1[}(K)`, for `K` with
perverse Weil realization. -/
theorem stalkRank_arithmeticFourier_origin_eq
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k 0) :
    (stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) z : ℝ) =
      genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) -
        infinitySlopeRank k ℓ K (Set.Ico 0 1) + infinitySlopeSwan k ℓ K (Set.Ico 0 1) := by
  rw [stalkRank_arithmeticFourier_origin_eq_conductors hFSEC hN1 ψ K z hz,
    genericRank_arithmeticFourier hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ K hKp hK,
    infinitySlopeRank_eq_neg_slopeDim K hK, infinitySlopeSwan_eq_neg_slopeDim K hK,
    finsum_mem_Ico_eq_Iio fun μ hμ => slopeDim_of_neg K hμ,
    finsum_mem_Ico_eq_Iio fun μ hμ => by rw [slopeDim_of_neg K hμ, mul_zero],
    genericRank_eq_neg_slopeDim hN2 K hK, infinitySwan_eq_neg_slopeDim K hK]
  ring

end Forward

section Inverse

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The transform of the transform has the generic rank of `K`: `FTψ(FTψ(K)) ≅ (-1)^*K(-1)`
(`ArithmeticFourierInversionStatement`), and reflection and Tate twist keep the generic rank
(`ReflectionTwistRankStatement`). -/
theorem genericRank_arithmeticFourier_arithmeticFourier
    (hInv : ArithmeticFourierInversionStatement.{u}) (hN5 : ReflectionTwistRankStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    genericRank ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)) =
      genericRank ℓ (fourierLine k).left K := by
  obtain ⟨⟨α⟩, -⟩ := hInv k ℓ ψ hψ
  exact (genericRank_eq_of_iso ℓ _ (α.app K)).trans (hN5 k ℓ K).1

/-- The stalk rank of the transform of the transform at `x` is the stalk rank of `K` at the
reflected point `y = -x`. -/
theorem stalkRank_arithmeticFourier_arithmeticFourier
    (hInv : ArithmeticFourierInversionStatement.{u}) (hN5 : ReflectionTwistRankStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (x y : (fourierLine k).left.finitePoints) (hxy : y.1 = (fourierNegation k).left.base x.1) :
    stalkRank k ℓ (fourierLine k) ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)) x =
      stalkRank k ℓ (fourierLine k) K y := by
  obtain ⟨⟨α⟩, -⟩ := hInv k ℓ ψ hψ
  exact (stalkRank_congr k ℓ (fourierLine k) (α.app K) x).trans ((hN5 k ℓ K).2 x y hxy)

/-- **(i)'** `r(K) = Σ deg(x') a_x'(K') - r_{]1,∞[}(K') + s_{]1,∞[}(K')`: formula (i) for `K'`. -/
theorem genericRank_eq_of_arithmeticFourier
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    (hInv : ArithmeticFourierInversionStatement.{u}) (hN5 : ReflectionTwistRankStatement.{u})
    (hF1 : PerverseInfinityDegreeStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) :
    (genericRank ℓ (fourierLine k).left K : ℝ) =
      conductorSum ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) -
        infinitySlopeRank k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) (Set.Ioi 1) +
        infinitySlopeSwan k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
          (Set.Ioi 1) := by
  have hK'p := isCurvePerverse_arithmeticFourier k ℓ ψ hψ K hKp
  rw [← genericRank_arithmeticFourier_arithmeticFourier hInv hN5 hψ K]
  exact genericRank_arithmeticFourier_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ _
    hK'p (hF1 k ℓ _ hK'p)

/-- **(ii)'** For `a₁ ≠ 0` and `z` under `a₁` in `A`,
`r_z(K) = r(K) - r_{1}(K') + s((K'_{k₁})_1 ⊗ Lψ∘Tr(-a₁ x'))`: formula (ii) for `K'` at the point
under `-a₁`, the reflection of `z`. -/
theorem stalkRank_eq_of_arithmeticFourier_of_ne_zero
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    (hInv : ArithmeticFourierInversionStatement.{u}) (hN5 : ReflectionTwistRankStatement.{u})
    (hF1 : PerverseInfinityDegreeStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (a₁ : k₁) (z : (fourierLine k).left.finitePoints) (ha₁ : a₁ ≠ 0)
    (hz : z.1 = fourierBaseChangePoint k k₁ a₁) :
    (stalkRank k ℓ (fourierLine k) K z : ℝ) = genericRank ℓ (fourierLine k).left K -
      infinitySlopeRank k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) {1} +
      slopeOneTwistedSwan k₁ ℓ
        (fourierBaseChange k ℓ k₁ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K))
        (traceCharacter k ψ k₁) (-a₁) := by
  have hK'p := isCurvePerverse_arithmeticFourier k ℓ ψ hψ K hKp
  have hzz : z.1 = (fourierNegation k).left.base (fourierBaseChangePoint k k₁ (-a₁)) := by
    rw [((hN6 k).1 k₁ (-a₁)).2, neg_neg]
    exact hz
  rw [← stalkRank_arithmeticFourier_arithmeticFourier hInv hN5 hψ K ⟨_, ((hN6 k).1 k₁ (-a₁)).1⟩ z
      hzz, ← genericRank_arithmeticFourier_arithmeticFourier hInv hN5 hψ K]
  exact stalkRank_arithmeticFourier_of_ne_zero_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan
    hψ _ hK'p (hF1 k ℓ _ hK'p) k₁ (-a₁) _
    (neg_ne_zero.2 ha₁) rfl

/-- **(iii)'** At the origin, `r_0(K) = r(K) - r_{[0,1[}(K') + s_{[0,1[}(K')`: formula (iii) for
`K'`, the origin being fixed by the reflection. -/
theorem stalkRank_eq_of_arithmeticFourier_origin
    (hLT : LocalTermsStatement.{u}) (hCPL : CurvePerverseLissityStatement.{u})
    (hFSEC : FourierStalkEulerCharacteristicStatement.{u})
    (hN1 : AffineLineEulerPoincareStatement.{u}) (hN2 : InfinityMonodromyRankStatement.{u})
    (hN3 : FourierKernelTwistStatement.{u})
    (hCE : ConstantExtensionEulerCharacteristicStatement.{u})
    (hN6 : FourierBaseChangePointsStatement.{u})
    (hF2 : InfinitySlopeBaseChangeStatement.{u}) (hF3 : InfinityKernelLineStatement.{u})
    (hSwan : SwanOneTensorStatement.{u, u, u, u + 1})
    (hInv : ArithmeticFourierInversionStatement.{u}) (hN5 : ReflectionTwistRankStatement.{u})
    (hF1 : PerverseInfinityDegreeStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k 0) :
    (stalkRank k ℓ (fourierLine k) K z : ℝ) = genericRank ℓ (fourierLine k).left K -
      infinitySlopeRank k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) (Set.Ico 0 1) +
      infinitySlopeSwan k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)
        (Set.Ico 0 1) := by
  have hK'p := isCurvePerverse_arithmeticFourier k ℓ ψ hψ K hKp
  rw [← stalkRank_arithmeticFourier_arithmeticFourier hInv hN5 hψ K z z
      (by rw [hz, (hN6 k).2.1]), ← genericRank_arithmeticFourier_arithmeticFourier hInv hN5 hψ K]
  exact stalkRank_arithmeticFourier_origin_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ _
    hK'p (hF1 k ℓ _ hK'p) z hz

end Inverse

/-- **Laumon's conductor formulas for the transform, from their inputs** (Laumon 1987,
Proposition (2.3.1.1) and its proof, pp. 158–159): the local terms and the lissity criterion on
curves, the stalks of the transform as Euler characteristics, Fourier inversion, Laumon's
Proposition (2.1.2.7) on twisting by a character of Swan conductor one, the Euler–Poincaré
formula on the affine line, the comparisons of the invariants at `∞` with generic ranks, kernels,
constant extensions, reflection and twist, the points under rational points of finite
extensions, and the local monodromy at `∞` of perverse complexes, of base changes and of the
kernels imply `FourierLocalRankStatement`. -/
def FourierLocalRankReduction : Prop :=
  LocalTermsStatement.{u} → CurvePerverseLissityStatement.{u} →
    FourierStalkEulerCharacteristicStatement.{u} → ArithmeticFourierInversionStatement.{u} →
    SwanOneTensorStatement.{u, u, u, u + 1} →
    AffineLineEulerPoincareStatement.{u} → InfinityMonodromyRankStatement.{u} →
    FourierKernelTwistStatement.{u} → ConstantExtensionEulerCharacteristicStatement.{u} →
    ReflectionTwistRankStatement.{u} → FourierBaseChangePointsStatement.{u} →
    PerverseInfinityDegreeStatement.{u} → InfinitySlopeBaseChangeStatement.{u} →
    InfinityKernelLineStatement.{u} →
    FourierLocalRankStatement.{u}

theorem fourierLocalRank_of_inputs : FourierLocalRankReduction.{u} := by
  intro hLT hCPL hFSEC hInv hSwan hN1 hN2 hN3 hCE hN5 hN6 hF1 hF2 hF3 k _ _ ℓ _ _ ψ hψ K hKp
  have hK := hF1 k ℓ K hKp
  exact ⟨fun k₁ _ _ _ _ a₁ z hz =>
      stalkRank_arithmeticFourier_baseChangePoint_eq_conductors hFSEC hN1 hN3 hCE hF2 ψ K k₁ a₁ z
        hz,
    genericRank_arithmeticFourier_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ K hKp hK,
    fun k₁ _ _ _ _ a₁ z ha₁ hz =>
      stalkRank_arithmeticFourier_of_ne_zero_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hψ
        K hKp hK k₁ a₁ z ha₁ hz,
    fun z hz => stalkRank_arithmeticFourier_origin_eq hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3
      hSwan hψ K hKp hK z hz,
    genericRank_eq_of_arithmeticFourier hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan hInv hN5
      hF1 hψ K hKp,
    fun k₁ _ _ _ _ a₁ z ha₁ hz =>
      stalkRank_eq_of_arithmeticFourier_of_ne_zero hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3 hSwan
        hInv hN5 hF1 hψ K hKp k₁ a₁ z ha₁ hz,
    fun z hz => stalkRank_eq_of_arithmeticFourier_origin hLT hCPL hFSEC hN1 hN2 hN3 hCE hN6 hF2 hF3
      hSwan hInv hN5 hF1 hψ K hKp z hz⟩

end Langlands.Henniart.Laumon
