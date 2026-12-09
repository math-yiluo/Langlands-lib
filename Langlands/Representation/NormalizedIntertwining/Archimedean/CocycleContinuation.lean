import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleChamber
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange

/-! # Analytic continuation of archimedean composition identities -/

open Set Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π : Blocks F B} {σ τ : Equiv.Perm (Fin B.length)}

/-- A composition identity of numerators with entire scalar coefficients on a
nonempty open set continues to every parameter. -/
theorem weighted_comp_of_nonempty_open
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    {a b : (Fin B.length → ℂ) → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hopen : ∃ V : Set (Fin B.length → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ V,
        a s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
          b s • (R.num s).1) :
    ∀ s, a s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
      b s • (R.num s).1 := by
  obtain ⟨V, hV, ⟨c, hc⟩, hcomp⟩ := hopen
  have hσ : Differentiable ℂ (permutedParameter (B := B) σ) :=
    differentiable_pi.2 fun i => differentiable_apply (σ.symm i)
  intro s
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (π := permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)
  funext k m
  let l (t : Fin B.length → ℂ) :=
    a t * Q.chartNumerator (permutedParameter σ t) (P.chartNumerator t (compactRestriction f)) k m
  let r (t : Fin B.length → ℂ) :=
    b t * R.chartNumerator t (compactRestriction f) k m
  have hl : Differentiable ℂ l := ha.mul
    (P.differentiable_comp_chartNumerator B Q (fun i => hadm (σ.symm i)) hσ f k m)
  have hr : Differentiable ℂ r := hb.mul (R.chartNumerator_differentiable (compactRestriction f) k m)
  have hlChart (t : Fin B.length → ℂ) (v : inducedKFinite π t) :
      compactRestriction ((a t • (Q.num (permutedParameter σ t)).1.comp (P.num t).1) v) k m =
        a t * Q.chartNumerator (permutedParameter σ t)
          (P.chartNumerator t (compactRestriction v)) k m := by
    change compactRestriction (π := permutedBlocks (B := permutedShape B σ) τ
        (permutedBlocks σ π)) (s := permutedParameter (B := permutedShape B σ) τ
          (permutedParameter σ t))
      (a t • (Q.num (permutedParameter σ t)).val ((P.num t).val v)) k m = _
    rw [map_smul, Q.chart (permutedParameter σ t) ((P.num t).val v)]
    exact congrArg (fun φ : CompactChart F (permutedShape B σ) =>
      a t * Q.chartNumerator (permutedParameter σ t) φ k m) (P.chart t v)
  have hrChart (t : Fin B.length → ℂ) (v : inducedKFinite π t) :
      compactRestriction ((b t • (R.num t).1) v) k m =
        b t * R.chartNumerator t (compactRestriction v) k m := by
    change compactRestriction (π := permutedBlocks (τ * σ) π) (s := permutedParameter (τ * σ) t)
      (b t • (R.num t).val v) k m = _
    rw [map_smul, R.chart t v]
    rfl
  have he (t : Fin B.length → ℂ) (ht : t ∈ V) : l t = r t := by
    let v := changeExponents B π s t f
    have hv := compactRestriction_changeExponents B π s t f
    have h := congrArg (fun w : inducedKFinite (permutedBlocks (τ * σ) π)
      (permutedParameter (τ * σ) t) => compactRestriction w k m) (LinearMap.congr_fun (hcomp t ht) v)
    have hlv := (hlChart t v).trans (congrArg (fun φ : CompactChart F B =>
      a t * Q.chartNumerator (permutedParameter σ t) (P.chartNumerator t φ) k m) hv)
    have hrv := (hrChart t v).trans (congrArg (fun φ : CompactChart F B =>
      b t * R.chartNumerator t φ k m) hv)
    exact hlv.symm.trans (h.trans hrv)
  have hzero : (fun t => l t - r t) = 0 := eq_zero_of_eventuallyEq_zero (hl.sub hr)
    (Filter.eventually_of_mem (hV.mem_nhds hc) fun t ht => sub_eq_zero.mpr (he t ht))
  have hs : l s = r s := sub_eq_zero.mp (congrFun hzero s)
  exact (hlChart s f).trans (hs.trans (hrChart s f).symm)

/-- Composition with presentation denominators cleared continues from a
nonempty open set to every parameter. -/
theorem cleared_comp_of_nonempty_open
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hopen : ∃ V : Set (Fin B.length → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ V,
        R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
          (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1) :
    ∀ s, R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
      (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 := by
  have hσ : Differentiable ℂ (permutedParameter (B := B) σ) :=
    differentiable_pi.2 fun i => differentiable_apply (σ.symm i)
  exact weighted_comp_of_nonempty_open (P := P) (Q := Q) (R := R) hadm R.den_differentiable
    (P.den_differentiable.mul (Q.den_differentiable.comp hσ)) hopen

/-- The length-additive normalized cocycle over `ℂ`, with denominators cleared at every
parameter. -/
theorem complex_normalized_comp_of_length_additive
    {π : Blocks ℂ B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (a : ℂˣ)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsNormalizedPresentation complexParameterSystem a σ π P)
    (hQ : IsNormalizedPresentation complexParameterSystem a (B := permutedShape B σ) τ
      (permutedBlocks σ π) Q)
    (hR : IsNormalizedPresentation complexParameterSystem a (τ * σ) π R) :
    ∀ s, R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
      (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 :=
  cleared_comp_of_nonempty_open (fun i => (hπ i).2)
    (complex_normalized_comp_on_open_of_length_additive hπ a hlen hP hQ hR)

end Langlands.NormalizedIntertwining.Archimedean
