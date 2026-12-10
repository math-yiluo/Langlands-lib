import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Representation.RealReductive.UnitaryLieBoostTraceHaar

/-!
# Two-sided trace-normalized Haar on a signature group

The real matrix trace pairing on the skew-adjoint Lie algebra is
nondegenerate and invariant under the adjoint action. It therefore
normalizes a two-sided Haar measure through the exponential chart.
-/

open Langlands.LinearLieGroup Langlands.Shimura Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

local notation "U" k:max s:max => signatureUnitary k s
local notation "L" k:max s:max =>
  skewCommutant (signatureAdjoint k s) (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "B" k:max s:max => LinearMap.BilinForm.restrict (matrixRealTraceForm k) (L k s)
local notation "expModel" k:max s:max => isExpLieAlgebra_signatureUnitary k s

private local instance (k s : ℕ) : MeasurableSpace (U k s) := borel _
private local instance (k s : ℕ) : BorelSpace (U k s) := ⟨rfl⟩

private theorem traceForm_adjoint_signatureUnitary (k s : ℕ) (g : U k s) (X Y : L k s) :
    (B k s) ((expModel k s).adjoint g X) ((expModel k s).adjoint g Y) = (B k s) X Y := by
  let u := g.val
  change (trace ((u.val * X.val * (u⁻¹).val) * (u.val * Y.val * (u⁻¹).val))).re =
    (trace (X.val * Y.val)).re
  have h : (u.val * X.val * (u⁻¹).val) * (u.val * Y.val * (u⁻¹).val) =
      u.val * (X.val * Y.val) * (u⁻¹).val := by
    calc
      _ = u.val * X.val * ((u⁻¹).val * u.val) * Y.val * (u⁻¹).val := by noncomm_ring
      _ = _ := by rw [u.inv_mul, mul_one, mul_assoc u.val X.val Y.val]
  rw [h, trace_units_conj]

private theorem exists_signatureTraceHaar (k s : ℕ) :
    ∃ μ : Measure (U k s), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
      (expModel k s).HasExponentialDensity μ (B k s) 1 :=
  (expModel k s).exists_normalizedInvariantHaar (B k s)
    (nondegenerate_matrixRealTraceForm_signature k s) (traceForm_adjoint_signatureUnitary k s)

/-- Two-sided Haar measure at trace scale one on a signature unitary group. -/
def signatureTraceHaar (k s : ℕ) : Measure (U k s) :=
  (exists_signatureTraceHaar k s).choose

instance isHaarMeasure_signatureTraceHaar (k s : ℕ) :
    (signatureTraceHaar k s).IsHaarMeasure :=
  (exists_signatureTraceHaar k s).choose_spec.1

instance isMulRightInvariant_signatureTraceHaar (k s : ℕ) :
    (signatureTraceHaar k s).IsMulRightInvariant :=
  (exists_signatureTraceHaar k s).choose_spec.2.1

instance sigmaFinite_signatureTraceHaar (k s : ℕ) :
    SigmaFinite (signatureTraceHaar k s) := by
  let : SecondCountableTopology (U k s) := secondCountableTopology_subgroup _
  let : LocallyCompactSpace (U k s) := (expModel k s).locallyCompactSpace
  infer_instance

theorem hasExponentialDensity_signatureTraceHaar (k s : ℕ) :
    (expModel k s).HasExponentialDensity (signatureTraceHaar k s) (B k s) 1 :=
  (exists_signatureTraceHaar k s).choose_spec.2.2

theorem signatureTraceHaar_definite (k : ℕ) :
    signatureTraceHaar k k = definiteSignatureTraceHaar k :=
  (expModel k k).eq_of_hasExponentialDensity
    (nondegenerate_matrixRealTraceForm_signature k k) zero_lt_one
    (hasExponentialDensity_definiteSignatureTraceHaar k)
    (hasExponentialDensity_signatureTraceHaar k k)

/-- A signature group whose signs all agree is compact. -/
theorem compactSpace_signatureUnitary_of_definite (k s : ℕ) (hs : s = 0 ∨ k ≤ s) :
    CompactSpace (U k s) := by
  have hσ (X : Matrix (Fin k) (Fin k) ℂ) : signatureAdjoint k s X = star X := by
    rw [signatureAdjoint_eq]
    rcases hs with rfl | hs
    · have hJ : signatureMatrix k 0 = -1 := by
        ext i j
        simp [signatureMatrix, Matrix.diagonal_apply, Matrix.one_apply, apply_ite]
      simp [hJ, star_eq_conjTranspose]
    · have hJ : signatureMatrix k s = 1 := by
        ext i j
        simp [signatureMatrix, i.isLt.trans_le hs, Matrix.diagonal_apply, Matrix.one_apply]
      simp [hJ, star_eq_conjTranspose]
  have he : U k s = U k k := by
    ext u
    change u ∈ (signatureAdjoint k s).unitary ↔ u ∈ (signatureAdjoint k k).unitary
    simp only [AlgebraInvolution.mem_unitary_iff, hσ, signatureAdjoint_self_apply]
  rw [he]
  let : CompactSpace (unitaryGroup (Fin k) ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  exact (definiteSignatureUnitaryEquiv k).symm.toHomeomorph.surjective.compactSpace
    (definiteSignatureUnitaryEquiv k).symm.continuous

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

theorem hasTraceDensity_signatureTraceHaar_product :
    HasTraceDensity ι n (unitaryLieFactorProductMeasure p (fun i => signatureTraceHaar n (p i)))
      (unitaryMatrices ι n p) (unitaryLie ι n p) 1 := by
  simpa only [Finset.prod_const_one] using hasTraceDensity_unitaryLieFactorProductMeasure p
    (fun i => signatureTraceHaar n (p i)) (fun _ => 1)
    (fun i => hasExponentialDensity_signatureTraceHaar n (p i))

end

end Langlands.RealReductive
