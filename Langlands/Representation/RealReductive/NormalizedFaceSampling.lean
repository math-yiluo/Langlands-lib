import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Normalized face sampling on a compact translate space -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- The finite weighted sum for face-ray extraction, acting linearly on ambient
compact translates before taking its limit. -/
def normalizedFaceSample (f : G → ℂ) (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ)
    {S : Finset ℝ} (ω : S → ℂ) (t : ℝ) :
    compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ) where
  toFun w m := ∑ s : S,
    (Complex.exp (-μ H * (t : ℂ)) * ω s *
      (Complex.exp (↑(P.rho H * (t + s.val)) : ℂ) / (↑(t + s.val) : ℂ) ^ d)) *
        (w : G → ℂ) ((P.splitPartExp ((t + s.val) • H) : G) * (m : G))
  map_add' w₁ w₂ := by
    funext m
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext m
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem normalizedFaceSample_equivariant (f : G → ℂ)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) {S : Finset ℝ} (ω : S → ℂ) (t : ℝ)
    (k₁ k₂ : P.zeroLevi.maximalCompact) (w : compactTranslateSpace R f) :
    normalizedFaceSample f H μ d ω t
        (compactTranslateRepresentation f (P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂) w) =
      biTranslate (k₁ : P.zeroLeviSubgroup)⁻¹ (k₂ : P.zeroLeviSubgroup)
        (normalizedFaceSample f H μ d ω t w) := by
  funext m
  dsimp only [normalizedFaceSample, LinearMap.coe_mk, AddHom.coe_mk, biTranslate_apply]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [compactTranslateRepresentation_apply]
  let a : P.zeroLeviSubgroup := (k₁ : P.zeroLeviSubgroup)⁻¹
  let e := P.splitPartExp ((t + s.val) • H)
  have hc : Commute (a : G) (e : G) :=
    (P.commute_splitPartExp ⟨(a : G), a.property.1⟩ ((t + s.val) • H)).map P.leviSubgroup.subtype
  change (w : G → ℂ) ((a : G) * ((e : G) * (m : G)) * (k₂ : G)) =
    (w : G → ℂ) ((e : G) * ((a : G) * (m : G) * (k₂ : G)))
  rw [← mul_assoc (a : G) (e : G), hc.eq, mul_assoc (e : G), mul_assoc]

/-- Fixed finite shifts chosen from the neutral spectrum give a linear sampling
family on each compact translate space. At a fixed zero Levi element the family
converges to any linear functional with the prescribed extracted values on
the compact translates. -/
def NormalizedFaceSampleConvergenceStatement : Prop :=
  ∀ {H : P.splitPart}, H ∈ P.openPositiveChamber →
    ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
      Set.InjOn (fun ν : P.ComplexDual => ν H) B → ∀ μ : B,
      ∃ (S : Finset ℝ) (ω : S → ℂ),
        ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
          (f : G → ℂ), E.IsFaceExpansion f → E.HasFiniteLeadingExponents → IsKBifiniteFunction R f →
          (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
          ∀ (d : ℕ) (m : P.zeroLeviSubgroup),
            (∀ (k₁ k₂ : R.maximalCompact), ∀ ν ∈ E.neutralExponents H,
              (E.rayPolynomial ν (k₁, m, k₂) H).natDegree ≤ d) →
            ∀ L : Module.Dual ℂ (compactTranslateSpace R f),
              (∀ (k₁ k₂ : R.maximalCompact),
                L ⟨biTranslate (k₁ : G) (k₂ : G) f,
                  biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩ =
                  (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d) →
              ∀ w, Tendsto (fun t => normalizedFaceSample f H μ.val d ω t w m) atTop (𝓝 (L w))

theorem normalizedFaceSampleConvergence : NormalizedFaceSampleConvergenceStatement (P := P) := by
  classical
  intro H hH B hB hre hsep μ
  obtain ⟨S, ω, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep μ
  refine ⟨S, ω, ?_⟩
  intro E f hE hfin hK hle hsub d m hd L hL w
  obtain ⟨b, k, hk⟩ := exists_compactTranslateBasis f hK
  have hb (j : Fin (finrank ℂ (compactTranslateSpace R f))) :
      Tendsto (fun t => normalizedFaceSample f H μ.val d ω t (b j) m)
        atTop (𝓝 (L (b j))) := by
    have heq : b j =
        ⟨biTranslate ((k j).1 : G) ((k j).2 : G) f,
          biTranslate_mem_compactTranslateSpace f (k j) (mem_compactTranslateSpace f)⟩ :=
      Subtype.ext (funext (hk j))
    rw [show L (b j) = (E.rayPolynomial μ.val ((k j).1, m, (k j).2) H).coeff d by rw [heq, hL]]
    apply (hsample hE hfin hle hsub ((k j).1, m, (k j).2) d (hd (k j).1 (k j).2)).congr
    intro t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [hk, normalizedFaceValue, mul_assoc]
    ring
  have hsum (A : compactTranslateSpace R f →ₗ[ℂ] ℂ) : ∑ j, b.repr w j • A (b j) = A w := by
    simpa only [map_sum, map_smul] using congrArg A (b.sum_repr w)
  rw [← hsum L]
  refine (tendsto_finsetSum Finset.univ fun j _ => (hb j).const_smul (b.repr w j)).congr ?_
  intro t
  exact hsum ((LinearMap.proj m).comp (normalizedFaceSample f H μ.val d ω t))

end Langlands.RealReductive.CoefficientExpansion
