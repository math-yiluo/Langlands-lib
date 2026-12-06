import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Shimura.PEL.HarrisShelstadRankOneLieBases
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitQuotient
import Langlands.Shimura.Unitary.SimilitudeArchimedean

/-! The closed unitary group and stabilizer have the adapted exponential Lie algebras. -/

noncomputable section

open Matrix NormedSpace Langlands.LinearLieGroup
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" r:max => signatureUnitary 2 r

/-- The image of the rank-one stabilizer in the units of the matrix algebra. -/
def rankOneMatrixCentralizer (r : ℕ) (p : V) : Subgroup Matˣ :=
  (rankOneCentralizer r p).map (U r).subtype

theorem mem_rankOneMatrixCentralizer_iff (r : ℕ) (p : V) (u : Matˣ) :
    u ∈ rankOneMatrixCentralizer r p ↔
      u ∈ U r ∧ Commute (u : Mat) (rankOneSignatureMatrix r p) := by
  have h (g : ↥(U r)) : g ∈ rankOneCentralizer r p ↔
      Commute g.val.val (rankOneSignatureMatrix r p) := by
    rw [mem_rankOneCentralizer_iff, ← (rankOneSignatureMatrix_injective r).eq_iff,
      rankOneSignatureMatrix_adjointEquiv]
    constructor
    · intro he
      change g.val.val * rankOneSignatureMatrix r p = rankOneSignatureMatrix r p * g.val.val
      simpa only [mul_assoc, Units.inv_mul, mul_one] using
        congrArg (fun A : Mat => A * g.val.val) he
    · intro hc
      rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.property, (h g).mp hg⟩
  · rintro ⟨hu, hc⟩
    exact ⟨⟨u, hu⟩, (h ⟨u, hu⟩).mpr hc, rfl⟩

theorem isClosed_rankOneMatrixCentralizer (r : ℕ) (p : V) :
    IsClosed (rankOneMatrixCentralizer r p : Set Matˣ) := by
  change IsClosed ((U r).subtype '' (rankOneCentralizer r p : Set ↥(U r)))
  exact (isClosed_signatureUnitary_two r).isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_rankOneCentralizer r p)

/-- The exponential Lie algebra of a unitary commutant. -/
private theorem lieSubmodule_eq_skewCommutant {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    (σ : AlgebraInvolution ℝ 𝔸) (X : 𝔸) (H : Subgroup 𝔸ˣ)
    (hH : IsClosed (H : Set 𝔸ˣ))
    (hmem : ∀ u : 𝔸ˣ, u ∈ H ↔ u ∈ σ.unitary ∧ Commute (u : 𝔸) X) :
    lieSubmodule H hH = skewCommutant σ X := by
  ext Y
  rw [mem_lieSubmodule hH]
  change (∀ t : ℝ, expUnit 𝔸 (t • Y) ∈ H) ↔ σ Y = -Y ∧ Commute Y X
  simp only [hmem, AlgebraInvolution.mem_unitary_iff, coe_expUnit]
  constructor
  · intro hY
    have hd : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
      simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const Y (0 : ℝ)
    have hs : HasDerivAt (fun t : ℝ => σ (exp (t • Y))) (σ Y) 0 :=
      σ.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    have hprod : HasDerivAt (fun t : ℝ => exp (t • Y) * σ (exp (t • Y))) (Y + σ Y) 0 := by
      simpa only [zero_smul, exp_zero, AlgebraInvolution.apply_one, mul_one, one_mul]
        using hd.fun_mul hs
    rw [funext fun t => (hY t).1] at hprod
    have hsum : Y + σ Y = 0 := hprod.unique (hasDerivAt_const _ _)
    have hdL := hd.mul_const X
    rw [funext fun t => (hY t).2.eq] at hdL
    exact ⟨eq_neg_of_add_eq_zero_right hsum, hdL.unique (hd.const_mul X)⟩
  · rintro ⟨hskew, hcomm⟩ t
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    refine ⟨?_, (hcomm.smul_left t).exp_left⟩
    rw [AlgebraInvolution.apply_exp, AlgebraInvolution.apply_smul, hskew, smul_neg,
      ← exp_add_of_commute' (Commute.refl (t • Y)).neg_right, add_neg_cancel, exp_zero]

/-- The Lie algebras of the closed groups are the spaces of the adapted bases. -/
def HarrisShelstadRankOneExponentialStatement : Prop :=
  (∀ r : ℕ, lieSubmodule (U r) (isClosed_signatureUnitary_two r) = rankOneUnitaryLie r) ∧
    (∀ (r : ℕ) (x ρ : ℝ), lieSubmodule (rankOneMatrixCentralizer r (x, (ρ : ℂ)))
      (isClosed_rankOneMatrixCentralizer r (x, (ρ : ℂ))) = rankOneCentralizerLie r x ρ)

theorem harrisShelstadRankOneExponential : HarrisShelstadRankOneExponentialStatement := by
  constructor
  · intro r
    exact lieSubmodule_eq_skewCommutant (signatureAdjoint 2 r) 1 (U r)
      (isClosed_signatureUnitary_two r)
      (fun u => ⟨fun h => ⟨h, Commute.one_right _⟩, And.left⟩)
  · intro r x ρ
    exact lieSubmodule_eq_skewCommutant (signatureAdjoint 2 r) _ _ _
      (mem_rankOneMatrixCentralizer_iff r (x, (ρ : ℂ)))

/-- The exponential chart model for the rank-one unitary group. -/
theorem rankOneUnitaryExp (r : ℕ) : IsExpLieAlgebra (U r) (rankOneUnitaryLie r) :=
  harrisShelstadRankOneExponential.1 r ▸
    isExpLieAlgebra_of_isClosed (U r) (isClosed_signatureUnitary_two r)

/-- The exponential chart model for the stabilizer in the matrix units. -/
theorem rankOneCentralizerExp (r : ℕ) (x ρ : ℝ) :
    IsExpLieAlgebra (rankOneMatrixCentralizer r (x, (ρ : ℂ))) (rankOneCentralizerLie r x ρ) :=
  harrisShelstadRankOneExponential.2 r x ρ ▸
    isExpLieAlgebra_of_isClosed _ (isClosed_rankOneMatrixCentralizer r (x, (ρ : ℂ)))

end Langlands.Shimura.KottwitzReal
