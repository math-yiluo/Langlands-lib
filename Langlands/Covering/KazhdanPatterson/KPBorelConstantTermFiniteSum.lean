import Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportDetectionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueConstantTermDetection

/-! # Borel constant-term detection for a finite sum of smooth forms -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

set_option autoImplicit false

universe u w

/-- A finite combination of smooth metaplectic forms with vanishing non-Borel cuspidal
components is zero if the corresponding combination of their Borel constant terms is zero. -/
def KPBorelConstantTermFiniteSumDetectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ψ : ℕ → D.cocycle.Extension → ℂ) (N : ℕ) (b : ℕ → ℂ),
    letI := D.adelicTopology
    (∀ i, IsKPSmoothMetaplecticForm D σ ε (ψ i)) →
    (∀ i (P : BlockShape r), P ≠ BlockShape.singletons r →
      KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (ψ i)) →
    (∀ g, ∑ i ∈ Finset.range N, b i * borelConstantTerm
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (ψ i) g = 0) →
    ∀ g, ∑ i ∈ Finset.range N, b i * ψ i g = 0

/-- Linearity of the Borel constant term and of the cuspidal pairings reduces the
vanishing of the combination to support detection for one smooth metaplectic form. -/
theorem kpBorelConstantTermFiniteSumDetection : KPBorelConstantTermFiniteSumDetectionStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε ψ N b hψ hCusp hct g
  let := D.adelicTopology
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa only [borelConstantTerm_smallRank] using hct g
  let φ : D.cocycle.Extension → ℂ := fun x => ∑ i ∈ Finset.range N, b i * ψ i x
  have hφ : IsKPSmoothMetaplecticForm D σ ε φ := isKPSmoothMetaplecticForm_sum hr hOpen hπ N b hψ
  have hφct : borelConstantTerm U φ = 0 := by
    let := D.adelic_isTopologicalGroup hOpen
    let p := kpNumberFieldAdelicProjection D
    have hp : IsLocalHomeomorph p := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
    have hn : 0 < n := Nat.pos_of_neZero n
    have hcent := kpNumberFieldAdelicProjection_ker_le_center D
    have hpow : ∀ z ∈ p.ker, z ^ n = 1 := kpNumberFieldAdelicProjection_ker_pow D hA
    have hsurj := kpNumberFieldAdelicProjection_surjective D
    let L := borelUnipotentSplitting hcent hpow hn hsurj
    have hLc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj hp
    have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
    have hLrat (a : upperUnipotent r K) : L.val (rationalUpperUnipotent a) = σ a.val :=
      borelUnipotentSplitting_rational hn hcent hpow U hsurj a
    obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
    funext x
    rw [Pi.zero_apply]
    exact (borelConstantTerm_sum_mul U μ hμ L.val hLc hL hLrat N b ψ (fun i => (hψ i).1)
      (fun i a y => by rw [hLrat]; exact (hψ i).2.2.1 a.val y) x).trans (hct x)
  have hcusp (P : BlockShape r) (hP : P ≠ BlockShape.singletons r) :
      KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ := by
    intro μ hμ F hF χ hχ hdec
    have hi (i : ℕ) := hCusp i P hP μ hμ F hF χ hχ hdec
    have heq : (fun x => φ x * genuineEisensteinSeries σ P χ x) = fun x =>
        ∑ i ∈ Finset.range N, b i * (ψ i x * genuineEisensteinSeries σ P χ x) := by
      funext x
      simp only [φ, Finset.sum_mul, mul_assoc]
    rw [heq]
    have hint (i : ℕ) := Integrable.const_mul (hi i).1 (b i)
    refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hi i).2, mul_zero]
  exact congrFun (kpBorelCuspidalSupportDetection K n r A D hOpen hπ hA σ hσ ε φ hφ hφct hcusp) g

end Langlands.KazhdanPatterson
