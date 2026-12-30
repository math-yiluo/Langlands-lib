import Langlands.Endoscopy.CoTempered.OrderedCutModels

/-! # Transport along equal multisets of weighted orbital terms -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Tempered PacketTable.Transfers
open LocalGroup.OrderedOrbits MeasureTheory MulAction
open scoped Classical

universe u v w i g r o a z

namespace OrderedCutModels
attribute [local instance high] LocalGroup.conjugation

/-- Match occurrences of each value separately, including repeated terms. -/
private theorem matchTerms {α : Type*} {m n : ℕ} (f : Fin m → α) (h : Fin n → α)
    (e : Finset.univ.val.map f = Finset.univ.val.map h) :
    ∃ σ : Fin m ≃ Fin n, ∀ j, h (σ j) = f j := by
  have card (y : α) : Fintype.card {j // f j = y} = Fintype.card {j // h j = y} := by
    have c := congrArg (Multiset.count y) e
    rw [Multiset.count_map, Multiset.count_map] at c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter_val, eq_comm] using c
  let σ := fun y => Fintype.equivOfCardEq (card y)
  exact ⟨Equiv.ofFiberEquiv σ, Equiv.ofFiberEquiv_map σ⟩

/-- The identity preserves the ambient measure and the stabilizer measure
provided by compatibility of the term. -/
private theorem transport {L : LocalGroup.{g}}
    (a : OrbitTerm (LocalGroup.Cut.measure L L.identity) L.X) :
    Generic.OrbitTransport a a (ContinuousMulEquiv.refl _) 1 := by
  let := a.space
  let := a.borel
  obtain ⟨m, b, _, ds, hs, hr, hc⟩ := a.compatible
  refine ⟨?_, ContinuousMulEquiv.refl _, fun _ => Iff.rfl, ?_, ?_,
    m, b, m, b, ds, hs, hr, ds, hs, hr, ?_, hc, hc⟩
  · change IsClosed {x : L.identity.toSubgroup | x.val * a.x * x.val⁻¹ = a.x}
    exact isClosed_eq ((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.inv) continuous_const
  · intro j
    rw [one_mul, mul_one]
  · exact Measure.map_id
  · exact Measure.map_id

private theorem compare {L : LocalGroup.{g}} (R S : L.ConjugacyRow)
    (h : terms (L := L) R = terms (L := L) S) : LocalGroup.CompareRows R S := by
  obtain ⟨σ, hσ⟩ := matchTerms R.term S.term h
  refine ⟨rfl, σ, ?_⟩
  intro j
  change (R.term j).weight = (S.term (σ j)).weight ∧ ∃ t : L.identity.toSubgroup,
    (R.term j).x = t⁻¹ • (S.term (σ j)).x ∧
    Generic.OrbitTransport (R.term j) (S.term (σ j)) (ContinuousMulEquiv.refl _) t
  rw [hσ]
  exact ⟨rfl, 1, by rw [inv_one, one_smul], transport (L := L) _⟩

/-- Choose the index before projecting to the three rows. -/
private theorem covers {L P N : LocalGroup.{g}} (O O' : LocalGroup.OrderedOrbits L P N)
    (h : triples O = triples O') : O.Covers O' := by
  intro δ
  have mem : (terms (L := L) (O'.source δ), terms (L := P) (O'.pos δ),
      terms (L := N) (O'.neg δ)) ∈ triples O := by
    rw [h]
    exact ⟨δ, rfl⟩
  obtain ⟨γ, e⟩ := mem
  simp only [Prod.mk.injEq] at e
  exact ⟨γ, compare _ _ e.1, compare _ _ e.2.1, compare _ _ e.2.2⟩

private theorem coversOfHEq {L P N L' P' N' : LocalGroup.{g}}
    (O : LocalGroup.OrderedOrbits L P N) (O' : LocalGroup.OrderedOrbits L' P' N')
    (h₁ : L' = L) (h₂ : P' = P) (h₃ : N' = N) (he : HEq (triples O) (triples O')) :
    O.Covers O' := by
  subst L' P' N'
  exact covers O O' (eq_of_heq he)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}

private theorem groupEq (B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K)
    {x y : Key K} (h : x.G = y.G) : B.group x = B.group y :=
  congrArg B.Y.group (B.unique ((B.group_eq x).trans (h.trans (B.group_eq y).symm)))

private theorem inductionOfStandard (hc : Classification.OrderedConnectedStatement.{u,v,w,i,g,r,o})
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : B.Operators.{u,v,w,i,g,r,o,g} F} {x : Key K} {s : A (B.P x).I} {P : Type} [Fintype P]
    {C : LocalGroup.Cuts.{g,max (g+1) r} (B.group x) (B.acting x s) P}
    (h : Standard T x s C) : T.models.Induction x s C := by
  unfold Standard at h
  split at h
  · exact h
  · next hn => exact hc.2 T x s hn C h

end OrderedCutModels

open OrderedCutModels

set_option maxHeartbeats 3800000 in
/-- Use the same three ordered orbital rows for the descent and the comparison
with the original representative. -/
theorem orderedCutModels : OrderedCutModelsStatement.{u,v,w,i,g,r,o,a,z} := by
  refine ⟨covers, ?_⟩
  intro crit signs conn orb matchThm matching chart F _ _ _ _ _ W _ _ K B D x s T Y d hp oc H U
  constructor
  · obtain ⟨X, V, m, ⟨C⟩, sol⟩ := H.chart
    have geo := (chart orb matchThm Y C sol H.grid).2.2 H.levi H.radicals H.descent H.lifts
    exact geo.inputs crit signs hp oc H.kinds H.relabel.some T.models
      (inductionOfStandard conn H.ambient) (inductionOfStandard conn H.pos)
      (inductionOfStandard conn H.neg)
  · intro t det pos neg ep en
    obtain ⟨Z, X, V, m, ⟨C⟩, e⟩ := U t det pos neg ep en
    refine ⟨Z, (matching orb matchThm (F := F) Z).1 C, ?_⟩
    exact coversOfHEq Y.groupOrbits Z.groupOrbits (groupEq B rfl) (groupEq B pos)
      (groupEq B neg) e

end Langlands.Endoscopy.CoTempered
