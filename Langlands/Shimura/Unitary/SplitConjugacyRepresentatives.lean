import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Conjugacy representatives on a split group and products of signed orbital sums -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.BaseChange

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe v

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Conjugacy

variable {m : ℕ} {H : Fin m → Type v} [∀ i, Group (H i)] {J X : Type v} [Group J] [Group X]
  (D : (∀ i, H i) × J ≃* X) (θ : ∀ i, H i →* H i) (θJ : J →* J) (Θ : X →* X)
  (hΘ : ∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2))

include hΘ in
/-- Two points of a split group are twisted conjugate exactly when their components are. -/
theorem isTwistedConjugate_split_iff (p p' : (∀ i, H i) × J) :
    IsTwistedConjugate ⊤ Θ (D p) (D p') ↔
      (∀ i, IsTwistedConjugate ⊤ (θ i) (p.1 i) (p'.1 i)) ∧
        IsTwistedConjugate ⊤ θJ p.2 p'.2 := by
  constructor
  · rintro ⟨h, -, hh⟩
    obtain ⟨q, rfl⟩ := D.surjective h
    rw [hΘ, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul] at hh
    have hq := D.injective hh
    refine ⟨fun i => ⟨q.1 i, Subgroup.mem_top _, ?_⟩, ⟨q.2, Subgroup.mem_top _, ?_⟩⟩
    · have := congrArg (fun r : (∀ i, H i) × J => r.1 i) hq
      simpa [piTwist] using this
    · have := congrArg (fun r : (∀ i, H i) × J => r.2) hq
      simpa using this
  · rintro ⟨hloc, hJ⟩
    choose h _ hh using hloc
    obtain ⟨hJ', -, hhJ⟩ := hJ
    refine ⟨D (h, hJ'), Subgroup.mem_top _, ?_⟩
    rw [hΘ, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul]
    congr 1
    refine Prod.ext (funext fun i => ?_) ?_
    · simpa [piTwist] using hh i
    · simpa using hhJ

/-- The points of `X` whose components lie in the sets `Y i` and whose complementary component
is `yJ`. -/
def splitStableSet (Y : ∀ i, Set (H i)) (yJ : J) : Set X :=
  {x | ∃ z : ∀ i, H i, (∀ i, z i ∈ Y i) ∧ D (z, yJ) = x}

variable {Y : ∀ i, Set (H i)}

/-- **Product representatives.** Representatives of the `θ i`-twisted classes in each `Y i`
give representatives of the `Θ`-twisted classes in `splitStableSet D Y yJ`, indexed by the
tuples of local indices through `finPiFinEquiv`. -/
def splitConjugacyRepresentatives (r : ∀ i, ConjugacyRepresentatives (θ i) (Y i)) (yJ : J) :
    ConjugacyRepresentatives Θ (splitStableSet D Y yJ) where
  count := ∏ i, (r i).count
  rep k := ⟨D (fun i => ((r i).rep (finPiFinEquiv.symm k i) : H i), yJ),
    ⟨_, fun i => ((r i).rep (finPiFinEquiv.symm k i)).2, rfl⟩⟩
  covers := by
    rintro ⟨x, z, hz, rfl⟩
    choose t ht using fun i => (r i).covers ⟨z i, hz i⟩
    refine ⟨finPiFinEquiv t, ?_⟩
    refine (isTwistedConjugate_split_iff D θ θJ Θ hΘ _ _).mpr ⟨fun i => ?_, ?_⟩
    · simpa using ht i
    · exact ⟨1, Subgroup.mem_top _, by simp⟩
  distinct := by
    intro k k' hkk
    have h := ((isTwistedConjugate_split_iff D θ θJ Θ hΘ _ _).mp hkk).1
    apply finPiFinEquiv.symm.injective
    funext i
    exact (r i).distinct _ _ (h i)

theorem splitConjugacyRepresentatives_rep (r : ∀ i, ConjugacyRepresentatives (θ i) (Y i))
    (yJ : J) (k : Fin (splitConjugacyRepresentatives D θ θJ Θ hΘ r yJ).count) :
    ((splitConjugacyRepresentatives D θ θJ Θ hΘ r yJ).rep k : X) =
      D (fun i => ((r i).rep (finPiFinEquiv.symm k i) : H i), yJ) := rfl

/-- A sum over the product representatives of a product of local terms is the product of the
local sums. -/
theorem sum_splitConjugacyRepresentatives (r : ∀ i, ConjugacyRepresentatives (θ i) (Y i))
    (yJ : J) (g : ∀ i, Fin (r i).count → ℂ) :
    ∑ k : Fin (splitConjugacyRepresentatives D θ θJ Θ hΘ r yJ).count,
        ∏ i, g i (finPiFinEquiv.symm k i) =
      ∏ i, ∑ j : Fin (r i).count, g i j := by
  rw [Fintype.prod_sum]
  exact (finPiFinEquiv.symm.sum_comp (fun t => ∏ i, g i (t i)))

end Conjugacy

section Orbital

local instance splitCentralizerBorelSpace {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (H : Subgroup X) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

variable {m : ℕ} {H : Fin m → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {J X : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  (D : (∀ i, H i) × J ≃ₜ* X) (θ : ∀ i, H i →* H i) (hθc : ∀ i, Continuous (θ i))
  (θJ : J →* J) (hθJc : Continuous θJ) (Θ : X →* X)
  (hΘ : ∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2))

include hθc hθJc hΘ in
/-- `splitTwistedOrbital_product` at a point `δ` whose components are given as a pair `p`. -/
theorem splitTwistedOrbital_product_of_symm_eq (δ : X) (p : (∀ i, H i) × J)
    (hp : D.symm δ = p)
    (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (p.1 i)))
    [∀ i, IsMulRightInvariant (mC i)] [∀ i, IsFiniteMeasureOnCompacts (mC i)]
    [∀ i, (mC i).IsOpenPosMeasure]
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (p.1 i))))
    (hν : ∀ i, IsCompatible (twistedCentralizer (θ i) (p.1 i)) (μ i) (mC i) (ν i))
    (μJ : Measure J) [IsHaarMeasure μJ] [μJ.Regular] (U : OpenSubgroup J)
    (hU : IsCompact (U : Set J)) (hθU : ∀ k ∈ U, θJ k ∈ U) (hpU : p.2 ∈ U)
    (mJ : Measure (twistedCentralizer θJ p.2)) [IsHaarMeasure mJ] [mJ.Regular]
    [IsMulRightInvariant mJ]
    (νJ : Measure (LeftQuotient (twistedCentralizer θJ p.2)))
    (hνJ : IsCompatible (twistedCentralizer θJ p.2) μJ mJ νJ)
    (hcoset : IsTwistedCosetCondition θJ p.2 (U : Set J)) :
    ∃ (M : Measure (twistedCentralizer Θ δ))
      (ν' : Measure (LeftQuotient (twistedCentralizer Θ δ))),
      IsFiniteMeasureOnCompacts M ∧ M.IsOpenPosMeasure ∧
      ∃ hR : IsMulRightInvariant M,
      letI := hR
      IsCompatible (twistedCentralizer Θ δ) (Measure.map D ((Measure.pi μ).prod μJ)) M ν' ∧
      (∀ f : ∀ i, H i → ℂ,
        twistedOrbitalIntegral Θ δ ν' (fun x => (∏ i, f i ((D.symm x).1 i)) *
            (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2) =
          (∏ i, twistedOrbitalIntegral (θ i) (p.1 i) (ν i) (f i)) *
            (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ)) := by
  subst hp
  obtain ⟨M, ν', hMf, hMo, hR, hc, hTO, -⟩ := splitTwistedOrbital_product D θ hθc θJ hθJc Θ hΘ δ
    μ mC ν hν μJ U hU hθU hpU mJ νJ hνJ hcoset
  exact ⟨M, ν', hMf, hMo, hR, hc, hTO⟩

variable {Y : ∀ i, Set (H i)}

include hθc hθJc hΘ in
/-- **Products of signed orbital sums.** Let `r i` be representatives of the `θ i`-twisted
classes in `Y i`, with centralizer and quotient measures `o i`, and let `yJ` lie in a compact
open subgroup `U` of `J` stable under `θJ` and satisfying the twisted coset condition. There are
quotient measures `ν' k` at the product representatives, compatible with the image of
`(Π i, μ i) × μ_J` and right-invariant centralizer measures, such that for all factor functions
`f i` and signs `sign i` the sum over the product representatives, with the product signs, of
the twisted orbital integrals of `x ↦ (Π i, f i (x_i)) · 1_U(x_J)` is the product of the local
signed orbital sums times `μ_J(U) / m_J(C_J ∩ U)`. -/
theorem sum_splitTwistedOrbital_eq_prod
    (r : ∀ i, ConjugacyRepresentatives (θ i) (Y i))
    (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (o : ∀ i, RegularOrbitalMeasures (θ i) (μ i) (Y i))
    (μJ : Measure J) [IsHaarMeasure μJ] [μJ.Regular] (U : OpenSubgroup J)
    (hU : IsCompact (U : Set J)) (hθU : ∀ k ∈ U, θJ k ∈ U) (yJ : J) (hyU : yJ ∈ U)
    (mJ : Measure (twistedCentralizer θJ yJ)) [IsHaarMeasure mJ] [mJ.Regular]
    [IsMulRightInvariant mJ]
    (νJ : Measure (LeftQuotient (twistedCentralizer θJ yJ)))
    (hνJ : IsCompatible (twistedCentralizer θJ yJ) μJ mJ νJ)
    (hcoset : IsTwistedCosetCondition θJ yJ (U : Set J)) :
    ∃ ν' : ∀ k : Fin (splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).count,
        Measure (LeftQuotient (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X))),
      (∀ k, ∃ M : Measure (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X)),
        IsFiniteMeasureOnCompacts M ∧ M.IsOpenPosMeasure ∧
        ∃ hR : IsMulRightInvariant M,
        letI := hR
        IsCompatible (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X))
          (Measure.map D ((Measure.pi μ).prod μJ)) M (ν' k)) ∧
      ∀ (sign : ∀ i, Fin (r i).count → ℂ) (f : ∀ i, H i → ℂ),
        ∑ k, (∏ i, sign i (finPiFinEquiv.symm k i)) *
          twistedOrbitalIntegral Θ
            ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X) (ν' k)
            (fun x => (∏ i, f i ((D.symm x).1 i)) *
              (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2) =
          (∏ i, (r i).signedOrbitalIntegral (o i) (sign i) (f i)) *
            (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ) := by
  have key : ∀ k : Fin (splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).count,
      ∃ (M : Measure (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X)))
        (ν' : Measure (LeftQuotient (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X)))),
        IsFiniteMeasureOnCompacts M ∧ M.IsOpenPosMeasure ∧
        ∃ hR : IsMulRightInvariant M,
        letI := hR
        IsCompatible (twistedCentralizer Θ
          ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X))
          (Measure.map D ((Measure.pi μ).prod μJ)) M ν' ∧
        (∀ f : ∀ i, H i → ℂ,
          twistedOrbitalIntegral Θ
            ((splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ).rep k : X) ν'
            (fun x => (∏ i, f i ((D.symm x).1 i)) *
              (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2) =
          (∏ i, twistedOrbitalIntegral (θ i) ((r i).rep (finPiFinEquiv.symm k i) : H i)
              ((o i).quotient ((r i).rep (finPiFinEquiv.symm k i))) (f i)) *
            (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ)) := by
    intro k
    let mC : ∀ i, Measure (twistedCentralizer (θ i) ((r i).rep (finPiFinEquiv.symm k i) : H i)) :=
      fun i => (o i).centralizer ((r i).rep (finPiFinEquiv.symm k i))
    have _ : ∀ i, (mC i).IsHaarMeasure := fun i => (o i).haar _
    have _ : ∀ i, IsMulRightInvariant (mC i) := fun i => (o i).rightInvariant _
    exact splitTwistedOrbital_product_of_symm_eq D θ hθc θJ hθJc Θ hΘ _
      ((fun i => ((r i).rep (finPiFinEquiv.symm k i) : H i)), yJ) (D.symm_apply_apply _)
      μ mC (fun i => (o i).quotient ((r i).rep (finPiFinEquiv.symm k i)))
      (fun i => (o i).compatible _) μJ U hU hθU hyU mJ νJ hνJ hcoset
  choose M ν' hMf hMo hR hc hTO using key
  refine ⟨ν', fun k => ⟨M k, hMf k, hMo k, hR k, hc k⟩, fun sign f => ?_⟩
  show _ = (∏ i, ∑ j : Fin (r i).count, sign i j * twistedOrbitalIntegral (θ i)
    ((r i).rep j : H i) ((o i).quotient ((r i).rep j)) (f i)) * _
  rw [← sum_splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ
    (fun i j => sign i j * twistedOrbitalIntegral (θ i) ((r i).rep j : H i)
      ((o i).quotient ((r i).rep j)) (f i)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hTO k f]
  rw [Finset.prod_mul_distrib, mul_assoc]

end Orbital

end Langlands.Shimura.KottwitzLocal
