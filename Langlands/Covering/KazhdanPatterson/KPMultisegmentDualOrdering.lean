import Langlands.Covering.KazhdanPatterson.KPCuspidalSegmentDuality

/-! # Enumerating the contragredient of a genuine multisegment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Two presentations of the same ranked support are weakly equivalent segments. -/
theorem KPCuspidalSegment.isWeaklyEquivalent_of_support_eq
    {Δ Ξ : KPCuspidalSegment.{u, v} hn hA K H c D ε} (h : Δ.val.support = Ξ.val.support) :
    Δ.IsWeaklyEquivalent Ξ := by
  let r := Δ.val.rank
  let σ := (K r).pointwiseMul (determinantTwist H c)
  let _ : TopologicalSpace σ.Extension := (D r).topology
  refine ⟨Δ, Δ, rfl, rfl, h, rfl, rfl, ?_⟩
  exact isKPWeaklyEquivalent_of_iso (inl σ) (projection σ)
    (D r).continuous_projection (projection_inl σ) n hn ε (Iso.refl Δ.val.base)

/-- Comparing support multisets gives a matching by weakly equivalent segments. -/
theorem KPMultisegment.SameSegments.isWeaklyEquivalent
    {m m' : KPMultisegment.{u, v} hn hA K H c D ε} (h : m.SameSegments m') :
    m.IsWeaklyEquivalent m' := by
  let f (Δ : KPCuspidalSegment.{u, v} hn hA K H c D ε) := Δ.val.support
  have hrel : Multiset.Rel (fun Δ Ξ => f Δ = f Ξ) m m' :=
    Multiset.rel_map.mp (Multiset.rel_eq.mpr h)
  exact hrel.mono (fun _ _ _ _ h' => KPCuspidalSegment.isWeaklyEquivalent_of_support_eq h')

namespace KPMultisegmentOrdering

variable {r : ℕ} (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)

/-- Dualize every occurrence in an enumeration. Its total degree and the
shape of the cuspidal refinement are unchanged. -/
def contragredient : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse r where
  length := d.length
  segments i := (d.segments i).contragredient
  degree_sum := d.degree_sum

/-- Reverse the positions of the dual segments. -/
def contragredientReverse : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse r where
  length := d.length
  segments i := (d.segments i.rev).contragredient
  degree_sum := (Equiv.sum_comp Fin.revPerm (fun i => (d.segments i).val.degree)).trans d.degree_sum

/-- The order-preserving enumeration presents the multiset of contragredient
segments, counted with their original multiplicities. -/
theorem contragredient_multisegment :
    d.contragredient.multisegment = d.multisegment.map KPCuspidalSegment.contragredient := by
  rw [multisegment, multisegment, Multiset.map_coe, List.map_ofFn]
  rfl

/-- Reversal leaves the multiset of dual segment presentations unchanged. -/
theorem contragredientReverse_multisegment :
    d.contragredientReverse.multisegment = d.contragredient.multisegment := by
  exact Multiset.coe_eq_coe.mpr
    (Fin.revPerm.ofFn_comp_perm (fun i => (d.segments i).contragredient))

/-- Pointwise dualization realizes the contragredient support multiset. -/
theorem isContragredient_contragredient : d.multisegment.IsContragredient d.contragredient.multisegment := by
  rw [KPMultisegment.IsContragredient, contragredient_multisegment, Multiset.map_map]
  rfl

/-- Every realization of the dual multisegment has the supports of the pointwise
dual enumeration. -/
theorem sameSegments_contragredient_of_isContragredient
    {d' : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse r}
    (h : d.multisegment.IsContragredient d'.multisegment) :
    d.contragredient.multisegment.SameSegments d'.multisegment :=
  d.isContragredient_contragredient.trans h.symm

/-- If every multisegment at the inverse coefficient character has a permitted
enumeration, so does the multisegment of contragredients. -/
theorem exists_contragredient_ordering
    (horder : ∀ m : KPMultisegment.{u, v} hn hA K H c D ε.inverse,
      ∃ e : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse m.degree,
        e.multisegment = m ∧ e.IsPrecedenceOrdered) :
    ∃ d' : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse r,
      d.multisegment.IsContragredient d'.multisegment ∧ d'.IsPrecedenceOrdered := by
  obtain ⟨e, he, ho⟩ := horder d.contragredient.multisegment
  let d' : KPMultisegmentOrdering.{u, v} hn hA K H c D ε.inverse r :=
    ⟨e.length, e.segments, e.degree_sum.trans d.contragredient.multisegment_degree⟩
  exact ⟨d', he.symm ▸ d.isContragredient_contragredient, ho⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
