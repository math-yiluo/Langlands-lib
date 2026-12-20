import Langlands.Endoscopy.Tempered.LeviProductTransferStatement

/-! # Proof of the defining identity on a product of twisted Levi factors -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange QuotientIntegration TraceFormula

universe b m d a l e k v g j x

attribute [local instance] quotientMeasurable quotientBorel

namespace LeviOrbitFamily

variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

/-- On a pure tensor, the weighted product orbital sum over a tuple of parameters is the
product of the weighted factor orbital sums. -/
theorem productSum_piTensor {Γ : ι → Type a} {μ : ∀ i, Measure (H i)}
    [∀ i, (μ i).IsHaarMeasure] {θ : ∀ i, H i →* H i} (hθ : ∀ i, Continuous (θ i))
    (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (γ : ∀ i, Γ i) (f : ∀ i, SchwartzBruhat (H i)) :
    L.productSum γ (SchwartzBruhat.piTensor f) = ∏ i, L.factorSum i (γ i) (f i) := by
  simp only [productSum, factorSum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (piTwistedOrbitalIntegral μ θ (piTwist θ) hθ (fun _ _ => rfl)
    (fun i => L.point i (γ i) (r i))
    (fun i => (L.atPoint i (γ i) (r i)).center) (L.atTuple γ r).center
    (fun i => (L.atPoint i (γ i) (r i)).quotient) (L.atTuple γ r).quotient
    (fun i => (L.atPoint i (γ i) (r i)).compatible) (L.atTuple γ r).compatible
    (L.product γ r) (fun i => f i) (fun i => SchwartzBruhat.continuous (f i))
    (fun i => L.integrable i (γ i) (r i) (f i))).2

end LeviOrbitFamily

/-- The orbital equality on product tests follows from the product formula for twisted
orbital integrals and the expansion of a product of finite sums. Applying the defining
identity to the product of the chosen factor tests, the external tensor character on a pure
tensor is the product of the factor characters, and the weighted sum over tuples of
occurrences factors into the product of the factor values. -/
theorem leviProductTransfer : LeviProductTransferStatement.{b,m,d,a,l,e,k,v,g,j,x} := by
  intro ι _ _ H _ _ _ _ _ _ _ _ _ μ _ θ hθ Y _ _ _ _ _ _ _ _ _ κ _ Γ S T
  have orbital : ∀ (f : ∀ i, SchwartzBruhat (H i)) (h : ∀ i, SchwartzBruhat (Y i)),
      (∀ i γ, S.factorSum i γ (f i) = T.factorSum i γ (h i)) →
      ∀ γ, S.productSum γ (SchwartzBruhat.piTensor f) =
        T.productSum γ (SchwartzBruhat.piTensor h) := by
    intro f h hfh γ
    rw [S.productSum_piTensor (fun i => hθ i),
      T.productSum_piTensor (fun i => (continuous_id : Continuous (MonoidHom.id (Y i))))]
    exact Finset.prod_congr rfl fun i _ => hfh i (γ i)
  refine ⟨orbital, ?_⟩
  intro L _ p V _ _ ρ ha Match hMatch G _ _ _ _ _ P w _ _ _ _ ν _ α hνα hα J _ X _ _ π hπ A c
    hdef f z hfz
  choose h hh hz using fun i => hMatch i (f i) (z i) (hfz i)
  rw [hdef (SchwartzBruhat.piTensor f) (SchwartzBruhat.piTensor h) (orbital f h hh)]
  rw [show ∏ i, z i = ∏ i, ∑ b, p i b * Character.distribution (κ i) (ρ i b) (ha i b) (h i) from
    Finset.prod_congr rfl fun i _ => (hz i).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, ← twistedDistribution_one, ← PiTensorProduct.map_one,
    twistedDistribution_external_piTensor κ (fun i => ρ i (b i)) (fun i => ha i (b i))
      (fun _ => 1) h]
  simp only [twistedDistribution_one]

end Langlands.Endoscopy.Tempered
