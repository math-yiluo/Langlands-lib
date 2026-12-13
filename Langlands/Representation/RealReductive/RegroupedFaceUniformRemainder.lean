import Langlands.Analysis.UniformExponentialPolynomialTail
import Langlands.Representation.RealReductive.ChamberExpansionAbsoluteBound
import Langlands.Representation.RealReductive.FaceRayPointwiseRemainder
import Langlands.Representation.RealReductive.RegroupedFaceRayCoefficients
import Batteries.Tactic.OpenPrivate

/-! # Uniform exponential decay in the interiors of transverse chambers -/

noncomputable section

set_option autoImplicit false

open Filter Module Polynomial Set

namespace Langlands.RealReductive.CoefficientExpansion

open private eventually_polynomial_mul_decay from Langlands.Analysis.HolomorphicRayCoefficientRecovery

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

local instance regroupNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance regroupNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

private theorem splitPartExp_face_add (h : P₀.StandardFace P)
    (H : P.splitPart) (T : P₀.splitPart) :
    (P₀.splitPartExp (h.inclusion H + T) : G) =
      (P.splitPartExp H : G) * (P₀.splitPartExp T : G) := by
  have he : (P₀.splitPartExp (h.inclusion H) : G) = (P.splitPartExp H : G) := by
    apply R.toUnits_injective
    rw [P₀.coe_splitPartExp, P.coe_splitPartExp, R.toUnits_exp, R.toUnits_exp]
    rfl
  rw [P₀.splitPartExp_add, Subgroup.coe_mul, he]

private theorem regroupedFaceRayRemainder_eq (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ) (hch : E₀.IsChamberExpansion f) (hE : E.IsRegrouping h E₀)
    {B : Set P.ComplexDual} [Fintype B] (H : P.splitPart) (T : P₀.splitPart)
    (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup)
    (hT : P.splitProj (T : 𝔸) = 0) (hm : (m : G) = (P₀.splitPartExp T : G))
    (t : ℝ) (ht : h.inclusion (t • H) + T ∈ P₀.openPositiveChamber) :
    faceRayRemainder P E f (B := B) H (k₁, m, k₂) t =
      ∑' ν : {ν | ν ∈ E₀.exponents ∧ h.restrictExponent ν ∉ B},
        Complex.exp (↑(P.rho H * t) : ℂ) * E₀.term ν.val (k₁, k₂) (h.inclusion (t • H) + T) := by
  classical
  let c := Complex.exp (↑(P.rho H * t) : ℂ)
  let term₀ (ν : P₀.ComplexDual) := c * E₀.term ν (k₁, k₂) (h.inclusion (t • H) + T)
  let B₀ := h.restrictExponent ⁻¹' B
  let N : Set P₀.ComplexDual := {ν | ν ∈ E₀.exponents ∧ h.restrictExponent ν ∉ B}
  have hs : HasSum term₀ (normalizedFaceValue f (k₁, m, k₂) H t) := by
    have hsum := ((hch _ ht (k₁, k₂)).2).mul_left c
    simpa only [normalizedFaceValue, splitPartExp_face_add, ← hm, mul_assoc] using hsum
  have hsupp : Function.support term₀ ⊆ B₀ ∪ N := by
    intro ν hν
    by_cases hB : h.restrictExponent ν ∈ B
    · exact Or.inl hB
    · refine Or.inr ⟨?_, hB⟩
      by_contra hn
      apply hν
      have hzero : E₀.coefficient ν (k₁, k₂) (h.inclusion (t • H) + T) = 0 :=
        by_contra fun hne => hn ⟨(k₁, k₂), h.inclusion (t • H) + T, hne⟩
      simp only [term₀, term, hzero, zero_mul, mul_zero]
  have hdis : Disjoint B₀ N := Set.disjoint_left.mpr fun _ h hN => hN.2 h
  have hsplit : normalizedFaceValue f (k₁, m, k₂) H t =
      (∑' ν : B₀, term₀ ν.val) + ∑' ν : N, term₀ ν.val := by
    rw [← hs.tsum_eq, ← tsum_subtype_eq_of_support_subset hsupp,
      Summable.tsum_union_disjoint hdis (hs.summable.subtype _) (hs.summable.subtype _)]
  let fiberMap (ν : B₀) : B := ⟨h.restrictExponent ν.val, ν.property⟩
  have hBsum := (hs.summable.subtype B₀).hasSum.tsum_fiberwise fiberMap
  have hinner (μ : B) : (∑' ν : fiberMap ⁻¹' {μ}, term₀ ν.val.val) =
      (E.rayPolynomial μ.val (k₁, m, k₂) H).eval (t : ℂ) *
        Complex.exp (μ.val H * (t : ℂ)) := by
    let e : (fiberMap ⁻¹' {μ}) ≃ {ν : P₀.ComplexDual // h.restrictExponent ν = μ.val} :=
      { toFun := fun ν => ⟨ν.val.val, congrArg Subtype.val (Set.mem_singleton_iff.mp ν.property)⟩
        invFun := fun ν => ⟨⟨ν.val, by
          change h.restrictExponent ν.val ∈ B
          rw [ν.property]
          exact μ.property⟩,
          Set.mem_singleton_iff.mpr (Subtype.ext ν.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum := (hE.2 _ _ hT ht k₁ k₂ m hm μ.val).mul_left c
    have htag : c * E.term μ.val (k₁, m, k₂) (t • H) =
        (E.rayPolynomial μ.val (k₁, m, k₂) H).eval (t : ℂ) * Complex.exp (μ.val H * (t : ℂ)) := by
      rw [term, eval_rayPolynomial, mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
    exact (e.tsum_eq (fun ν => term₀ ν.val)).trans (hsum.tsum_eq.trans htag)
  have hBsum' : (∑' ν : B₀, term₀ ν.val) =
      ∑ μ : B, (E.rayPolynomial μ.val (k₁, m, k₂) H).eval (t : ℂ) * Complex.exp (μ.val H * (t : ℂ)) := by
    calc
      _ = ∑' μ : B, ∑' ν : fiberMap ⁻¹' {μ}, term₀ ν.val.val := hBsum.tsum_eq.symm
      _ = _ := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun μ _ => hinner μ
  rw [faceRayRemainder, hsplit, hBsum', add_sub_cancel_left]

/-- On a compact set of transverse base points for which the affine split
rays enter the open chamber uniformly, the nonneutral remainder of the
regrouped face expansion decays uniformly at an exponential rate. -/
def RegroupedFaceUniformRemainderStatement : Prop :=
  ∀ (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E₀.IsChamberExpansion f → E.IsRegrouping h E₀ →
    (∀ U : P₀.splitPart, ∃ B : ℝ, 0 ≤ B ∧ ∀ ν ∈ E₀.exponents, |(ν U).im| ≤ B) →
    ∀ (H : P.splitPart), P₀.rho (h.inclusion H) = P.rho H →
      ∀ {B : Set P.ComplexDual} [Fintype B] (δ : ℝ), 0 < δ →
        (∀ ν ∈ E.exponents, ν ∉ B → (ν H).re ≤ -δ) →
        ∀ (k₁ k₂ : R.maximalCompact) {A : Type x} (base : A → P₀.splitPart), IsCompact (Set.range base) →
          ∀ m : A → P.zeroLeviSubgroup,
            (∀ a, P.splitProj (base a : 𝔸) = 0) →
            (∀ a, (m a : G) = (P₀.splitPartExp (base a) : G)) →
            (∀ᶠ t : ℝ in atTop, ∀ a, h.inclusion (t • H) + base a ∈ P₀.openPositiveChamber) →
            ∃ (C s : ℝ), 0 ≤ C ∧ ∀ t ≥ s, ∀ a,
              ‖faceRayRemainder P E f (B := B) H (k₁, m a, k₂) t‖ ≤ C * Real.exp (-(δ / 2) * t)

set_option maxHeartbeats 950000 in
theorem regroupedFaceUniformRemainder :
    RegroupedFaceUniformRemainderStatement (P₀ := P₀) (P := P) := by
  classical
  intro h E₀ E f hch hE him H hρ B _ δ hδ hgap k₁ k₂ A base hK m hT hm hopen
  let N : Set P₀.ComplexDual := {ν | ν ∈ E₀.exponents ∧ h.restrictExponent ν ∉ B}
  let p (T : A) (ν : N) :=
    C (Complex.exp (ν.val (base T) - (P₀.rho (base T) : ℂ))) *
      E₀.affineRayPolynomial ν.val (k₁, k₂) (base T) (h.inclusion H)
  let z (ν : N) := ν.val (h.inclusion H)
  let term₀ (t : ℝ) (T : A) (ν : P₀.ComplexDual) :=
    Complex.exp (↑(P.rho H * t) : ℂ) * E₀.term ν (k₁, k₂) (h.inclusion (t • H) + base T)
  have hp (T : A) (ν : N) : (p T ν).natDegree ≤ E₀.degreeBound :=
    (natDegree_C_mul_le _ _).trans (E₀.natDegree_affineRayPolynomial_le _ _ _ _)
  have hz (ν : N) : (z ν).re ≤ -δ :=
    hgap (h.restrictExponent ν.val) (hE.1.symm ▸ ⟨ν.val, ν.property.1, rfl⟩) ν.property.2
  have hterm (t : ℝ) (T : A) (ν : N) :
      (p T ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ)) = term₀ t T ν.val := by
    simp only [p, eval_mul, eval_C, eval_affineRayPolynomial, z, term₀, term,
      map_smul h.inclusion, add_comm (base T) (t • h.inclusion H)]
    rw [mul_comm (Complex.exp (ν.val (base T) - (P₀.rho (base T) : ℂ))), mul_assoc,
      ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [map_add, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul, hρ]
    ring
  obtain ⟨s, hs⟩ := eventually_atTop.mp hopen
  let time (j : Fin (E₀.degreeBound + 1)) := s + (j.val : ℝ)
  have htime (j : Fin (E₀.degreeBound + 1)) : s ≤ time j := by simp [time]
  have hsample (j : Fin (E₀.degreeBound + 1)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ T : A,
        (Summable fun ν : N => ‖term₀ (time j) T ν.val‖) ∧
        (∑' ν : N, ‖term₀ (time j) T ν.val‖) ≤ M := by
    let shift (T : P₀.splitPart) := h.inclusion (time j • H) + T
    have hshift : shift '' Set.range base ⊆ P₀.openPositiveChamber := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact hs (time j) (htime j) a
    obtain ⟨C, hC, hS⟩ := chamberExpansionAbsoluteBound P₀ E₀ f hch him (k₁, k₂)
      (shift '' Set.range base) hshift (hK.image (continuous_const.add continuous_id))
    refine ⟨‖Complex.exp (↑(P.rho H * time j) : ℂ)‖ * C, by positivity, fun T => ?_⟩
    let a (ν : P₀.ComplexDual) := ‖E₀.term ν (k₁, k₂) (shift (base T))‖
    have habs : Summable a := (hch _ (hs (time j) (htime j) T) (k₁, k₂)).1
    simp only [term₀, norm_mul]
    refine ⟨(habs.subtype N).mul_left _, ?_⟩
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (?_ : (∑' ν : N, a ν.val) ≤ C) (norm_nonneg _)
    let N' : Set E₀.exponents := {ν | h.restrictExponent ν.val ∉ B}
    let e : N ≃ N' :=
      { toFun := fun ν => ⟨⟨ν.val, ν.property.1⟩, ν.property.2⟩
        invFun := fun ν => ⟨ν.val.val, ν.val.property, ν.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.tsum_eq (fun ν : N => a ν.val)]
    exact (Summable.tsum_subtype_le (fun ν : E₀.exponents => a ν.val) N'
      (fun _ => norm_nonneg _) (habs.subtype E₀.exponents)).trans
      (hS (shift (base T)) ⟨base T, ⟨T, rfl⟩, rfl⟩)
  choose M hM hM' using hsample
  let M₀ := ∑ j, M j
  obtain ⟨C, hC, htail⟩ := Langlands.Analysis.uniformExponentialPolynomialTail p z
    E₀.degreeBound s δ M₀ hδ (Finset.sum_nonneg fun j _ => hM j) hp hz (fun T j => by
      simp_rw [hterm]
      exact ⟨(hM' j T).1, (hM' j T).2.trans
        (Finset.single_le_sum (f := M) (fun j _ => hM j) (Finset.mem_univ _))⟩)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_polynomial_mul_decay E₀.degreeBound hδ)
  refine ⟨C * Real.exp (δ * (s + E₀.degreeBound)), max U (s + E₀.degreeBound), by positivity, ?_⟩
  intro t ht T
  have htD : s + E₀.degreeBound ≤ t := (le_max_right _ _).trans ht
  have hts : s ≤ t := (le_add_of_nonneg_right (by positivity)).trans htD
  obtain ⟨hsum, htail'⟩ := htail T t htD
  rw [regroupedFaceRayRemainder_eq h E₀ E f hch hE H (base T) k₁ k₂ (m T)
    (hT T) (hm T) t (hs t hts T)]
  change ‖∑' ν : N, term₀ t T ν.val‖ ≤ _
  simp_rw [← hterm t T]
  calc
    _ ≤ ∑' ν : N, ‖(p T ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ))‖ :=
      norm_tsum_le_tsum_norm hsum
    _ ≤ C * ((1 + |t|) ^ E₀.degreeBound * Real.exp (-δ * (t - (s + E₀.degreeBound)))) := htail'
    _ = (C * Real.exp (δ * (s + E₀.degreeBound))) * ((1 + |t|) ^ E₀.degreeBound * Real.exp (-δ * t)) := by
      rw [show -δ * (t - (s + E₀.degreeBound)) = δ * (s + E₀.degreeBound) + -δ * t by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hU t ((le_max_left _ _).trans ht)) (by positivity)

end Langlands.RealReductive.CoefficientExpansion
