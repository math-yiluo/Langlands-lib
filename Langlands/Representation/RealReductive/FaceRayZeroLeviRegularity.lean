import Langlands.Representation.RealReductive.FaceRayZeroLeviCompactBifinite
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
import Langlands.Representation.RealReductive.ZeroLeviCompactSplitDifferentiability
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Continuous differentiability of extracted face coefficients at open split points -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- The compact-equivariant map of extracted coefficients is continuously differentiable
in exponential coordinates about every point of the open complementary split chamber. -/
def FaceRayZeroLeviRegularityStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ∀ (hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents →
    E.IsRegrouping h E₀ → E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
    IsKBifiniteFunction R f → ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f →
    ∀ (H : P.splitPart), H ∈ P.openPositiveChamber → P₀.rho (h.inclusion H) = P.rho H →
      let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
      let i := zeroLeviSplitInclusion hmin h
      (∀ U : Q.splitPart, P₀.rho (i U) = Q.rho U) →
      (∀ U ∈ Q.openPositiveChamber,
        ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + i U ∈ P₀.openPositiveChamber) →
      ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
        Set.InjOn (fun ν : P.ComplexDual => ν H) B →
        (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
        ∀ (μ : B) (d : ℕ),
          (∀ a, ∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a H).natDegree ≤ d) →
          ∃ L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
            (∀ w, IsKBifiniteFunction P.zeroLevi (L w)) ∧
            (∀ (k₁ k₂ : P.zeroLevi.maximalCompact) w,
              L (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
                biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup) (L w)) ∧
            (∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
              L ⟨biTranslate (k₁ : G) (k₂ : G) f,
                  biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩ m =
                (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d) ∧
            (∀ w, ContDiffOn ℝ 1 (fun U => L w (Q.splitPartExp U : P.zeroLeviSubgroup))
              Q.openPositiveChamber) ∧
            ∀ w U, U ∈ Q.openPositiveChamber →
              ContDiffAt ℝ 1 (fun X : P.zeroLevi.lieAlgebra =>
                L w ((Q.splitPartExp U : P.zeroLeviSubgroup) * P.zeroLevi.exp X)) 0

set_option maxHeartbeats 600000 in
theorem faceRayZeroLeviRegularity : FaceRayZeroLeviRegularityStatement (P₀ := P₀) (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  intro hmin h E₀ E f hch hfin₀ hreg hface hfin hK hf H hH hρ Q i hρM hopen
    B hB hre hsep hle hsub μ d hd
  obtain ⟨L, hLK, hequiv, hL⟩ :=
    faceRayZeroLeviCompactBifinite E f hface hfin hK hH hB hre hsep hle hsub μ d hd
  obtain ⟨b, k, hk⟩ := exists_compactTranslateBasis f hK
  have hb (j : Fin (finrank ℂ (compactTranslateSpace R f))) :
      ContDiffOn ℝ 1 (fun U => L (b j) (Q.splitPartExp U : P.zeroLeviSubgroup))
        Q.openPositiveChamber := by
    obtain ⟨E_M, hchM, hfiber⟩ := faceRayZeroLeviExpansion hmin h E₀ E f hch hreg
      hface hfin H hH hρ hρM hopen hB hre hsep hle hsub μ d hd (k j).1 (k j).2
    have him := exists_imaginaryBound_of_restrictExponents hfin₀ i
      (E' := E_M) fun η hη => by
        obtain ⟨ν, hν, _, hval⟩ := hfiber η hη
        exact ⟨ν, hν, hval⟩
    have hsplit := chamberExpansionCOne E_M _ hchM him (1, 1)
    simp only [Subgroup.coe_one, one_mul, mul_one] at hsplit
    apply hsplit.congr
    intro U _
    have heq : b j =
        ⟨biTranslate ((k j).1 : G) ((k j).2 : G) f,
          biTranslate_mem_compactTranslateSpace f (k j) (mem_compactTranslateSpace f)⟩ :=
      Subtype.ext (funext (hk j))
    rw [heq, hL]
  have hsplit (w : compactTranslateSpace R f) :
      ContDiffOn ℝ 1 (fun U => L w (Q.splitPartExp U : P.zeroLeviSubgroup)) Q.openPositiveChamber := by
    have hs : ContDiffOn ℝ 1 (fun U => ∑ j,
        (b.repr w j) • L (b j) (Q.splitPartExp U : P.zeroLeviSubgroup)) Q.openPositiveChamber :=
      ContDiffOn.sum fun j _ => (hb j).const_smul (b.repr w j)
    apply hs.congr
    intro U _
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using
      congrArg (fun w' => L w' (Q.splitPartExp U : P.zeroLeviSubgroup)) (b.sum_repr w).symm
  refine ⟨L, hLK, hequiv, hL, hsplit, ?_⟩
  exact ParabolicPair.zeroLeviCompactSplitCOne zeroLeviLieAlgebra P Q
    (P₀.zeroLeviMinimalPair_isMinimal P hmin h.splitPart_le) f hK hf L hequiv hsplit

end Langlands.RealReductive.CoefficientExpansion
