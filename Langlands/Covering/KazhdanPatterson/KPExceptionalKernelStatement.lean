import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Representation.SubrepresentationLattice

/-! # Simple-reflection kernels and images for the exceptional representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)

/-- Conjugation by the identity lift gives the original inducing datum. -/
theorem KPPrincipalSeriesCharacter.weylTwist_one
    (h : projection σ 1 = permutation (s + 1) F 1) : P.weylTwist h = P := by
  have he : torusPermutationConj σ h = MulEquiv.refl _ := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (1 : σ.Extension)⁻¹ * x.val * 1 = x.val
    simp
  have hS : (P.weylTwist h).subgroup = P.subgroup := by
    change P.subgroup.comap (torusPermutationConj σ h).toMonoidHom = P.subgroup
    simp [he]
  apply KPPrincipalSeriesCharacter.eq_of_subgroup_character _ _ hS
  intro x
  apply congrArg P.character
  apply Subtype.ext
  change torusPermutationConj σ h x.val = x.val
  simp [he]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem inverse_simpleLift_projects {i : Fin s} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) :
    projection σ g⁻¹ = permutation (s + 1) F (simpleSwap i) := by
  rw [map_inv, hg, ← map_inv]
  simp [simpleSwap, Equiv.swap_inv]

/-- The pullbacks for a simple lift and its inverse return to the original datum. -/
theorem KPPrincipalSeriesCharacter.weylTwist_simple_inverse {i : Fin s} {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) :
    (P.weylTwist hg).weylTwist (inverse_simpleLift_projects hg) = P := by
  have h₁ : projection σ (g⁻¹ * g) = permutation (s + 1) F ((simpleSwap i) * (simpleSwap i)) := by
    rw [map_mul, inverse_simpleLift_projects hg, hg, map_mul]
  rw [P.weylTwist_mul (inverse_simpleLift_projects hg) hg h₁]
  have he (k : σ.Extension) (v : Equiv.Perm (Fin (s + 1)))
      (hk : k = 1) (hv : v = 1) (h : projection σ k = permutation (s + 1) F v) :
      P.weylTwist h = P := by
    subst k
    subst v
    exact P.weylTwist_one h
  exact he _ _ (inv_mul_cancel g) (by simp [simpleSwap]) h₁

/-- At fixed cover the longest-element image is the intersection of the
    outgoing simple kernels and its kernel is the sum of incoming simple images. -/
def KPExceptionalKernelAtCover
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ P : KPPrincipalSeriesCharacter σ D ε,
    IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
    ∀ (g₀ : σ.Extension) (h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm)
      (g : Fin s → σ.Extension) (hg : ∀ i, projection σ (g i) = permutation (s + 1) F (simpleSwap i))
      (ϖ : Fˣ) (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ),
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F), μF.IsAddHaarMeasure →
    ∀ (μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀))
      (μout : ∀ i, @Measure (kpIntertwiningSubgroup σ D hn (g i)) (kpIntertwiningBorel σ D hn (g i)))
      (μin : ∀ i, @Measure (kpIntertwiningSubgroup σ D hn (g i)⁻¹)
        (kpIntertwiningBorel σ D hn (g i)⁻¹)),
    IsKPIntertwiningHaarMeasure σ D hn μF Fin.revPerm g₀ μ₀ →
    (∀ i, IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) (g i) (μout i)) →
    (∀ i, IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) (g i)⁻¹ (μin i)) →
    let Q := P.weylTwist h₀
    ∀ (I₀ : KPPrincipalSeriesIntertwiner hn P Q)
      (Jout : ∀ i, KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist (hg i)))
      (Jin : ∀ i, KPPrincipalSeriesIntertwiner hn (P.weylTwist (hg i))
        ((P.weylTwist (hg i)).weylTwist (inverse_simpleLift_projects (hg i)))),
    HasKPIntertwiningIntegral hn P h₀ μ₀ I₀ →
    (∀ i, IsKPRegularizedIntertwinerAt hϖ hn Q H c hA hσ (hg i) (μout i) (Jout i)) →
    (∀ i, IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist (hg i)) H c hA hσ
      (inverse_simpleLift_projects (hg i)) (μin i) (Jin i)) →
    let Jin' (i : Fin s) :=
      Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist (hg i)))
        (Jin i) (P.weylTwist_simple_inverse (hg i))
    I₀.range = (⨅ i, (Jout i).ker) ∧ I₀.ker = (⨆ i, (Jin' i).range)

/-- Kazhdan–Patterson, Theorem I.2.9(c) and (d), with the simple-reflection
    operators specialized from their pole-cleared standard integral families. -/
def KPExceptionalKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (s n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection (s + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (s + 1) F))
      (ψ : (typeASteinbergProjection (s + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) hσ,
      KPExceptionalKernelAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ

end Langlands.KazhdanPatterson
