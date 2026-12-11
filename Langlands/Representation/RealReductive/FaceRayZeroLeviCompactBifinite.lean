import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.ZeroLeviCompactTranslateLimit

/-! # Compact bifiniteness of an extracted face coefficient -/

noncomputable section

open Filter Module
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- In a compact-bifinite face expansion, normalized sampling transfers the compact
translate space linearly and equivariantly to compact-bifinite functions on the zero Levi. -/
def FaceRayZeroLeviCompactBifiniteStatement : Prop :=
  ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ), E.IsFaceExpansion f → E.HasFiniteLeadingExponents → IsKBifiniteFunction R f →
    ∀ {H : P.splitPart}, H ∈ P.openPositiveChamber →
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
            ∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
              L ⟨biTranslate (k₁ : G) (k₂ : G) f,
                  biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩ m =
                (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d

theorem faceRayZeroLeviCompactBifinite : FaceRayZeroLeviCompactBifiniteStatement (P := P) := by
  classical
  intro E f hE hfin hK H hH B hB hre hsep hle hsub μ d hd
  obtain ⟨S, w, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep μ
  obtain ⟨b, k, hk⟩ := exists_compactTranslateBasis f hK
  let shift (t : ℝ) (s : S) : P.splitPart := (t + s.val) • H
  let weight (t : ℝ) (s : S) : ℂ :=
    Complex.exp (-μ.val H * (t : ℂ)) * w s *
      (Complex.exp (↑(P.rho H * (t + s.val)) : ℂ) / (↑(t + s.val) : ℂ) ^ d)
  have hlimit (g : G → ℂ) (k₁ k₂ : R.maximalCompact)
      (hg : ∀ a : G, g a = f ((k₁ : G) * a * (k₂ : G))) (m : P.zeroLeviSubgroup) :
      Tendsto (fun t : ℝ =>
        ∑ s : S, weight t s * g ((P.splitPartExp (shift t s) : G) * (m : G)))
        atTop (𝓝 ((E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d)) := by
    apply (hsample hE hfin hle hsub (k₁, m, k₂) d (hd _)).congr
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [weight, shift, hg, normalizedFaceValue, mul_assoc]
    ring
  obtain ⟨L, hL, hLK⟩ := P.zeroLeviCompactTranslateLimit f b shift weight
    (fun j m => (E.rayPolynomial μ.val ((k j).1, m, (k j).2) H).coeff d)
    (fun j m => hlimit _ (k j).1 (k j).2 (hk j) m)
  refine ⟨L, hLK, ?_, ?_⟩
  · intro k₁ k₂ g
    funext m
    let a : P.zeroLeviSubgroup := (k₁ : P.zeroLeviSubgroup)⁻¹
    let c : P.zeroLeviSubgroup := k₂
    let g' := compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) g
    change L g' m = L g (a * m * c)
    apply tendsto_nhds_unique (hL g' m)
    apply (hL g (a * m * c)).congr
    intro t
    apply Finset.sum_congr rfl
    intro j _
    let e := P.splitPartExp (shift t j)
    have hc : Commute (a : G) (e : G) :=
      (P.commute_splitPartExp ⟨(a : G), a.property.1⟩ (shift t j)).map P.leviSubgroup.subtype
    change weight t j * (g : G → ℂ) ((e : G) * ((a : G) * (m : G) * (c : G))) =
      weight t j * (g' : G → ℂ) ((e : G) * (m : G))
    dsimp only [g']
    rw [compactTranslateRepresentation_apply]
    change _ = weight t j * (g : G → ℂ) ((a : G) * ((e : G) * (m : G)) * (c : G))
    rw [← mul_assoc (e : G) ((a : G) * (m : G)), ← mul_assoc (e : G) (a : G), ← hc.eq,
      mul_assoc (a : G) (e : G)]
  · intro k₁ k₂ m
    let g : compactTranslateSpace R f :=
      ⟨biTranslate (k₁ : G) (k₂ : G) f,
        biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩
    exact tendsto_nhds_unique (hL g m) (hlimit g k₁ k₂ (fun _ => rfl) m)

end Langlands.RealReductive.CoefficientExpansion
