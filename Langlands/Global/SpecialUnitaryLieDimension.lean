import Langlands.Global.SimilitudeCentralLieSplitting

/-! # Dimension of the rational special unitary Lie space -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- The rational subspace of involution-fixed elements orthogonal to the center for the
trace pairing. -/
def rationalSymmetricTraceZero (σ : AlgebraInvolution ℚ B) : Submodule ℚ B :=
  LinearMap.ker (σ.linear - LinearMap.id) ⊓ rationalCenterTraceOrthogonal B

variable [FiniteDimensional ℚ B] [IsSimpleRing B]

/-- The rational special unitary Lie dimension is the degree of the fixed field times
the dimension of the reduced-trace-zero algebra over its center. -/
theorem finrank_rationalSpecialUnitaryLie (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind) :
    Module.finrank ℚ σ.rationalSpecialUnitaryLie =
      Module.finrank ℚ σ.rationalFixedCenter * (Module.finrank (RationalCenter B) B - 1) := by
  let E := RationalCenter B
  let W := rationalCenterTraceOrthogonal B
  let S := σ.rationalSpecialUnitaryLie
  let : Algebra.IsQuadraticExtension σ.rationalFixedCenter E :=
    σ.isQuadraticExtension_rationalFixedCenter hσ
  let P := σ.rationalSymmetricTraceZero
  have hs (x : B) : x ∈ S ↔ σ x = -x ∧ x ∈ W := by
    change x ∈ σ.rationalSkew ⊓ W ↔ _
    rw [Submodule.mem_inf, mem_rationalSkew_iff]
  have hp (x : B) : x ∈ P ↔ σ x = x ∧ x ∈ W := by
    change x ∈ LinearMap.ker (σ.linear - LinearMap.id) ⊓ W ↔ _
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
  have hdis : Disjoint S P := Submodule.disjoint_def.mpr fun x hx hy => by
    have h : (2 : ℚ) • x = 0 := by
      calc
        (2 : ℚ) • x = x + x := two_smul ℚ x
        _ = σ x + x := congrArg (· + x) ((hp x).mp hy).1.symm
        _ = 0 := by rw [((hs x).mp hx).1, neg_add_cancel]
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hsup : S ⊔ P = W := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
    intro x hx
    have hxσ := σ.apply_mem_rationalCenterTraceOrthogonal hx
    rw [Submodule.mem_sup]
    refine ⟨(2 : ℚ)⁻¹ • (x - σ x), (hs _).mpr ⟨?_, W.smul_mem _ (W.sub_mem hx hxσ)⟩,
      (2 : ℚ)⁻¹ • (x + σ x), (hp _).mpr ⟨?_, W.smul_mem _ (W.add_mem hx hxσ)⟩, ?_⟩
    · rw [σ.apply_smul]
      change (2 : ℚ)⁻¹ • σ.linear (x - σ x) = _
      rw [map_sub]
      change (2 : ℚ)⁻¹ • (σ x - σ (σ x)) = _
      rw [σ.apply_apply, ← neg_sub, smul_neg]
    · rw [σ.apply_smul, σ.apply_add, σ.apply_apply, add_comm (σ x) x]
    · rw [← smul_add, show x - σ x + (x + σ x) = (2 : ℚ) • x by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  obtain ⟨z, hz, hmove⟩ := hσ
  let t : E := ⟨z - σ z, Subring.sub_mem _ hz (σ.apply_mem_center hz)⟩
  have ht : t ≠ 0 := fun h =>
    hmove ((sub_eq_zero.mp (congrArg Subtype.val h)).symm)
  have hneg : σ (t : B) = -(t : B) := by
    change σ.linear (z - σ z) = -(z - σ z)
    rw [map_sub]
    change σ z - σ (σ z) = -(z - σ z)
    rw [σ.apply_apply, neg_sub]
  have hflip (x : B) : σ ((t : B) * x) = -((t : B) * σ x) := by
    rw [σ.apply_mul, hneg, mul_neg, (Subring.mem_center_iff.mp t.2) (σ x)]
  have hmem (x : B) (hx : x ∈ W) : (t : B) * x ∈ W := by
    change t • x ∈ rationalCenterTraceOrthogonal B
    rw [mem_rationalCenterTraceOrthogonal_iff] at hx ⊢
    rw [map_smul, hx, smul_zero]
  have hunit : IsUnit (t : B) := (isUnit_iff_ne_zero.mpr ht).map (algebraMap E B)
  obtain ⟨u, hu⟩ := hunit
  let f := LinearMap.mulLeft ℚ (t : B)
  have hinj : Function.Injective f := by
    intro x y heq
    change (t : B) * x = (t : B) * y at heq
    rw [← hu] at heq
    exact (Units.mulLeft u).injective heq
  let fSP : S →ₗ[ℚ] P := f.restrict fun x hx =>
    (hp _).mpr ⟨by
      change σ ((t : B) * x) = (t : B) * x
      rw [hflip, ((hs x).mp hx).1, mul_neg, neg_neg],
      hmem x ((hs x).mp hx).2⟩
  let fPS : P →ₗ[ℚ] S := f.restrict fun x hx =>
    (hs _).mpr ⟨by
      change σ ((t : B) * x) = -((t : B) * x)
      rw [hflip, ((hp x).mp hx).1],
      hmem x ((hp x).mp hx).2⟩
  have heq : Module.finrank ℚ S = Module.finrank ℚ P :=
    le_antisymm
      (fSP.finrank_le_finrank_of_injective fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)))
      (fPS.finrank_le_finrank_of_injective fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S P
  rw [hsup, hdis.eq_bot, finrank_bot, add_zero, ← heq] at hsum
  have hcenter := Submodule.finrank_add_eq_of_isCompl
    (isCompl_rationalCenter_traceOrthogonal (B := B))
  change Module.finrank ℚ E + Module.finrank ℚ W = Module.finrank ℚ B at hcenter
  have hE := Module.finrank_mul_finrank ℚ σ.rationalFixedCenter E
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at hE
  have hB := Module.finrank_mul_finrank ℚ E B
  rw [← hE, mul_comm _ 2, Nat.mul_assoc] at hB
  change Module.finrank ℚ S =
    Module.finrank ℚ σ.rationalFixedCenter * (Module.finrank E B - 1)
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

end Langlands.Shimura.AlgebraInvolution
