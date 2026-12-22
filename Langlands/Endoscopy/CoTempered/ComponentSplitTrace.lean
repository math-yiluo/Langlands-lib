import Langlands.Endoscopy.CoTempered.ComponentCommutation
import Langlands.Endoscopy.CoTempered.ComponentTrace
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.RenardSigmaCompactSchurProof

/-! # The outside action from a twisted trace on a split representation -/

noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory
universe g r s j

namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Aubert.Twisted BaseChange

variable {G : Type g} [Group G] {K : Subgroup G}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type r}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)}

/-- Restrict every map in a splitting to the subgroup. -/
def Classification.Summands.restrictTo (S : Summands ρ τ) (K : Subgroup G) :
    Summands (ρ.comp K.subtype) (fun i => (τ i).comp K.subtype) where
  inc i := ⟨(S.inc i).toLinearMap, fun k => (S.inc i).isIntertwining' k.val⟩
  proj i := ⟨(S.proj i).toLinearMap, fun k => (S.proj i).isIntertwining' k.val⟩
  retract := S.retract
  orthogonal := S.orthogonal
  total := S.total

namespace CoTempered.ComponentFamily
variable (D : IndexTwo K) (S : Summands ρ τ)
    {W : Type s} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ G W}
    (e : Representation.Equiv (σ.comp K.subtype) (ρ.comp K.subtype))

private theorem conjugate_on_part (c : J → ℂ)
    (hc : ∀ i x, D.discrepancy e (S.inc i x) = c i • S.inc i x) (i : J) (x : U i) :
    e.toLinearEquiv.conj (σ D.ε) (S.inc i x) = c i • S.inc i ((τ i) D.ε x) := by
  have h : ρ D.ε (e.toLinearEquiv.conj (σ D.ε) (S.inc i x)) = c i • S.inc i x := hc i x
  have t := congrArg (ρ D.ε) h
  rwa [D.epsilon_epsilon, map_smul, ← Representation.IntertwiningMap.isIntertwining _ _
    (S.inc i)] at t

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]
    (adm : IsAdmissible (ρ.comp K.subtype))
    (parts : ∀ i, IsAdmissible ((τ i).comp K.subtype))

private theorem trace_sum (T : Module.End ℂ V) (c : J → ℂ)
    (hc : ∀ i x, T (S.inc i x) = c i • S.inc i ((τ i) D.ε x)) :
    twistedDistribution μ (ρ.comp K.subtype) adm T =
      ∑ i, c i • twistedDistribution μ ((τ i).comp K.subtype) (parts i) ((τ i) D.ε) := by
  let L := S.restrictTo K
  have hsum : ∑ i, (L.inc i).toLinearMap ∘ₗ (L.proj i).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact S.total x
  rw [twistedDistribution_eq_sum_diagonal μ _ adm _ parts L.inc L.proj hsum T]
  apply Finset.sum_congr rfl
  intro i _
  have h : (L.proj i).toLinearMap ∘ₗ T ∘ₗ (L.inc i).toLinearMap = c i • (τ i) D.ε := by
    apply LinearMap.ext
    intro x
    change S.proj i (T (S.inc i x)) = c i • (τ i) D.ε x
    rw [hc, map_smul, S.retract]
  rw [h, twistedDistribution_smul]

variable (irr : ∀ i, Representation.IsIrreducible ((τ i).comp K.subtype))
    (distinct : ∀ i k, Nonempty (Representation.Equiv ((τ i).comp K.subtype)
      ((τ k).comp K.subtype)) → i = k)

include irr distinct in
private theorem separate (c : J → ℂ) (t : ℂ)
    (eq : (∑ i, c i • twistedDistribution μ ((τ i).comp K.subtype) (parts i) ((τ i) D.ε)) =
      t • ∑ i, twistedDistribution μ ((τ i).comp K.subtype) (parts i) ((τ i) D.ε)) :
    ∀ i, c i = t := by
  have ind := twistedDistribution_linearIndependent_of_iterate μ D.conjugation
    D.continuousConjugation.continuous 2 (by decide) D.conjugation_conjugation
    (fun i => (τ i).comp K.subtype) parts irr (fun i k h q => h (distinct i k q))
    (fun i => (τ i) D.ε) (fun i k => LinearMap.ext (D.restrict_epsilon (τ i) k))
    (fun i => Function.LeftInverse.injective (D.epsilon_epsilon (τ i)))
  intro i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp ind (fun j => c j - t) _ i
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, eq, sub_self]

variable [SigmaCompactSpace K]

include S irr distinct in
/-- When every full summand remains simple and the restrictions are
pairwise inequivalent, the twisted trace on this very fibre fixes the
outside action through any connected isomorphism. -/
theorem outside_of_split_trace {t : ℂ} (tr : TraceAgreement D μ σ ρ t) (x : W) :
    e (σ D.ε x) = t • ρ D.ε (e x) := by
  obtain ⟨a,b,h⟩ := tr
  let L := S.restrictTo K
  have hτ : ∀ i, IsAdmissible ((τ i).comp K.subtype) := fun i =>
    isAdmissible_of_injective (L.inc i) (Function.LeftInverse.injective (L.retract i)) b
  have count := fun i => Renard.Smooth.sigmaCompact_irreducible_rank_le_aleph0 _
    (hτ i).1 (irr i)
  choose c hc using L.scalar_on_part irr distinct count (D.discrepancy e)
  have diag := conjugate_on_part D S e c hc
  have hs := trace_sum D S μ b hτ _ c diag
  have ht := trace_sum D S μ b hτ (ρ D.ε) (fun _ => 1) (fun i y => by
    rw [one_smul]
    exact (Representation.IntertwiningMap.isIntertwining _ _ (S.inc i) D.ε y).symm)
  simp only [one_smul] at ht
  have he := (twistedDistribution_eq_of_equivalent μ a b e (σ D.ε)).trans h
  rw [hs,ht] at he
  have ct := separate D μ hτ irr distinct c t he
  have all (y : V) : e.toLinearEquiv.conj (σ D.ε) y = t • ρ D.ε y := by
    rw [← S.total y, map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [diag, ct, Representation.IntertwiningMap.isIntertwining _ _ (S.inc i)]
  have r := all (e x)
  change e (σ D.ε (e.symm (e x))) = _ at r
  rwa [Representation.Equiv.symm_apply_apply] at r

include S irr distinct in
/-- Full equivalence with the specified correction, keeping the connected
map unchanged on vectors. -/
def equivOfSplitTrace (χ : G →* ℂˣ) (hχ : K ≤ χ.ker)
    (tr : TraceAgreement D μ σ ρ (χ D.ε : ℂ)) : σ.Equiv (twist χ ρ) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    apply D.intertwines_of_component (ρ := σ) (σ := twist χ ρ) e.toLinearEquiv.toLinearMap _
      (outside_of_split_trace D S e μ irr distinct tr) g
    intro k x
    change e (σ k x) = (χ k : ℂ) • ρ k (e x)
    have hk : χ k = 1 := hχ k.property
    rw [hk, Units.val_one, one_smul]
    exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap k x

end CoTempered.ComponentFamily
end Langlands.Endoscopy
