import WeilConjectures.AlgebraicGeometry.GenericFiber.ProjectiveCoordinate
import WeilConjectures.DeligneLaumon.AffineLine.FourierAmplitude

/-! # Avoidance of finitely many coordinates on affine lines -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Geometry.Perverse.WeightAmplification.Puncture

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- A closed point of residue cardinality greater than two outside a finite set. -/
lemma avoid [Fintype k] (E : Set (affineLine k)) (he : E.Finite) :
    ∃ d : (affineLine k).finitePoints, 2 < Nat.card ((affineLine k).residueField d.1) ∧ d.1 ∉ E := by
  let p := affineLine k ↘ Spec (.of k)
  have hf : ((fun x : (affineLine k).finitePoints ↦ x.1) ⁻¹' E).Finite :=
    he.preimage Subtype.val_injective.injOn
  obtain ⟨V, hv, hd⟩ := affineLine.exists_opens_dense_compl_finite _
    (hf.union (p.finite_setOf_degreeOver_le 1))
  have : JacobsonSpace (affineLine k) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨v, hv', h⟩ := nonempty_inter_closedPoints hv.nonempty V.isOpen.isLocallyClosed
  rw [← p.finitePoints_eq_closedPoints] at h
  let d : (affineLine k).finitePoints := ⟨v, h⟩
  have hn := mt (hd d) (not_not.mpr hv')
  refine ⟨d, ?_, fun h ↦ hn (.inl h)⟩
  have hm : 1 < p.degreeOver d.1 := lt_of_not_ge fun h ↦ hn (.inr h)
  let := (p.residueFieldAlgebraMap d.1).toAlgebra
  have : Finite ((affineLine k).residueField d.1) := d.2
  have : Module.Finite k ((affineLine k).residueField d.1) := Module.Finite.of_finite
  have hcard : Nat.card ((affineLine k).residueField d.1) = Nat.card k ^ p.degreeOver d.1 :=
    Module.natCard_eq_pow_finrank
  rw [hcard]
  have hk : 1 < Nat.card k := Finite.one_lt_card
  exact lt_of_le_of_lt (show 2 ≤ Nat.card k ^ 1 by rw [pow_one]; omega)
    (pow_lt_pow_right₀ hk hm)

/-- On a relative line only finitely many points of the generic fiber lie outside
any given nonempty open. -/
lemma finite_bad {S : Scheme.{u}} [IrreducibleSpace S] (W : 𝔸(PUnit; S).Opens)
    (hw : (W : Set 𝔸(PUnit; S)).Nonempty) :
    {z : 𝔸(PUnit; S) | (𝔸(PUnit; S) ↘ S) z = genericPoint S ∧ z ∉ W}.Finite := by
  refine (finite_setOf_over_genericPoint (fun _ : PUnit ↦ W) (fun _ ↦ hw)).subset ?_
  rintro z ⟨hz, hn⟩
  refine ⟨hz, fun r ↦ ?_⟩
  rw [show (fun _ : PUnit ↦ r) = id by funext; exact Subsingleton.elim _ _, AffineSpace.reindex_id]
  exact hn

/-- After excluding bad points on one fiber over the base, shrink around that
base point to exclude bad points with a prescribed closed coordinate everywhere. -/
lemma shrink {D S : Scheme.{u}} (r : D ⟶ S) (b : D ⟶ affineLine k) (a : S ⟶ Spec (.of k))
    (c : IsPullback b r (affineLine k ↘ Spec (.of k)) a) (W : D.Opens)
    (d : (affineLine k).finitePoints) (s : S)
    (h : ∀ z : D, r z = s → b z = d.1 → z ∈ W) :
    ∃ V : S.Opens, s ∈ V ∧ ∀ z : D, r z ∈ V → b z = d.1 → z ∈ W := by
  let f := affineLine k ↘ Spec (.of k)
  let i := (affineLine k).fromSpecResidueField d.1
  have : IsFinite (i ≫ f) := by
    let := (f.residueFieldAlgebraMap d.1).toAlgebra
    have : Finite ((affineLine k).residueField d.1) := d.2
    rw [← f.specMap_residueFieldAlgebraMap, IsFinite.SpecMap_iff]
    exact Module.Finite.of_finite (R := k) (M := (affineLine k).residueField d.1)
  let j := pullback.snd i b
  have cj : IsPullback (pullback.fst i b) j i b := IsPullback.of_hasPullback _ _
  have : IsFinite (j ≫ r) := MorphismProperty.of_isPullback (cj.paste_vert c)
    (inferInstanceAs (IsFinite (i ≫ f)))
  let C := (j ≫ r).base '' ((j ⁻¹ᵁ W : Set (pullback i b : Scheme.{u}))ᶜ)
  have hc : IsClosed C := (j ≫ r).isClosedMap _ (j ⁻¹ᵁ W).isOpen.isClosed_compl
  refine ⟨⟨Cᶜ, hc.isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨t, ht, hs⟩
    exact ht (h (j t) hs (by
      rw [← Scheme.Hom.comp_apply, ← cj.w, Scheme.Hom.comp_apply]
      exact (affineLine k).fromSpecResidueField_apply _ _))
  · intro z hz he
    have hj : z ∈ Set.range j.base := by
      rw [Scheme.range_snd_of_isPullback cj, show i = (affineLine k).fromSpecResidueField d.1 from rfl,
        Scheme.range_fromSpecResidueField]
      exact he
    obtain ⟨t, rfl⟩ := hj
    by_contra hn
    exact hz ⟨t, hn, rfl⟩

end Langlands.Geometry.Perverse.WeightAmplification.Puncture
