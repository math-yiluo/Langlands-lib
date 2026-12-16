import Langlands.Endoscopy.Real.OrthogonalBlockQuotientStatement
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerProof
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Scalar quotients of the full and special orthogonal centralizers -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Multiplicative

universe u v

/-- The block signs determine the two quotient maps. Restricting the full projection
along the determinant kernels gives the special projection with the same scalar kernel. -/
theorem orthogonalBlockQuotient : OrthogonalBlockQuotientStatement.{u, v} := by
  intro Γ _ m ρ ι _ D
  obtain ⟨hz, hrel, _, _, _, s, E, hs, hcoord, hdet, hplus, hzneg⟩ :=
    orthogonalBlockCentralizer ρ D
  have realize (g : fullParameterCentralizer ρ) : ∃ a : A ι, E (ofAdd a) = g :=
    ⟨(E.symm g).toAdd, E.apply_symm_apply g⟩
  have act (a : A ι) : D.ActsBy (E (ofAdd a)) a := by
    intro x i
    rw [hcoord]
    have bits : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases bits (a i) with h | h <;> simp [h, hs]
  have eq_of_act (g : fullParameterCentralizer ρ) (a : A ι) (ha : D.ActsBy g a) :
      g = E (ofAdd a) := by
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => D.coord.injective ?_))
    exact funext fun i => (ha x i).trans (act a x i).symm
  have unique (g : fullParameterCentralizer ρ) : ∃! a, D.ActsBy g a := by
    obtain ⟨a, rfl⟩ := realize g
    exact ⟨a, act a, fun b hb => ofAdd.injective (E.injective (eq_of_act _ b hb).symm)⟩
  -- Project the sign coordinates modulo the central relations.
  let p : fullParameterCentralizer ρ →* Multiplicative (D.family.OEven hz) :=
    D.family.centralRelations.mkQ.toAddMonoidHom.toMultiplicative.comp E.symm.toMonoidHom
  have hp (a : A ι) : p (E (ofAdd a)) = ofAdd (D.family.centralRelations.mkQ a) := by
    change ofAdd (D.family.centralRelations.mkQ (E.symm (E (ofAdd a))).toAdd) = _
    rw [E.symm_apply_apply]
    rfl
  have onto : Function.Surjective p := by
    intro y
    obtain ⟨a, ha⟩ := D.family.centralRelations.mkQ_surjective y.toAdd
    exact ⟨E (ofAdd a), (hp a).trans (congrArg ofAdd ha)⟩
  have component (g : fullParameterCentralizer ρ) :
      s (evenProjection D.family hz (p g)) = parameterComponent ρ g := by
    obtain ⟨a, rfl⟩ := realize g
    rw [hp, hdet]
    rfl
  have scalar (g : fullParameterCentralizer ρ) :
      p g = 1 ↔ g = 1 ∨ ∀ x, g.val.val x = -x := by
    obtain ⟨a, rfl⟩ := realize g
    rw [hp]
    change D.family.centralRelations.mkQ a = 0 ↔ _
    rw [occurrence_scalar_kernel _ hrel]
    have hid : E (ofAdd (0 : A ι)) = 1 := map_one E
    have hneg : (∀ x, (E (ofAdd a)).val.val x = -x) ↔ E (ofAdd a) = E (ofAdd (z ι)) := by
      refine ⟨fun h => Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_)), ?_⟩
      · exact (h x).trans (hzneg x).symm
      · intro h
        rw [h]
        exact hzneg
    rw [hneg, ← hid, E.injective.eq_iff, E.injective.eq_iff,
      ofAdd.injective.eq_iff, ofAdd.injective.eq_iff]
  -- The preimage of the quotient determinant kernel is exactly the special centralizer.
  have special_iff (g : fullParameterCentralizer ρ) :
      g.val ∈ special m (1 : ℂˣ) ↔ p g ∈ (evenProjection D.family hz).ker := by
    obtain ⟨a, rfl⟩ := realize g
    rw [hplus, hp]
    rfl
  let R : specialParameterCentralizer ρ →* (evenProjection D.family hz).ker :=
    (p.comp (includeSpecial ρ)).codRestrict _ fun g => (special_iff _).mp g.val.property
  have ontoR : Function.Surjective R := by
    intro y
    obtain ⟨g, hg⟩ := onto y.val
    have hg' := (special_iff g).mpr (hg.symm ▸ y.property)
    exact ⟨⟨⟨g.val, hg'⟩, g.property⟩, Subtype.ext hg⟩
  obtain ⟨L, hL⟩ := (evenComparison D.family hz).1
  let k : Multiplicative (D.family.SOEven hz) ≃* (evenProjection D.family hz).ker :=
    L.toAddEquiv.toMultiplicative
  have hk (y) : (k y).val = ofAdd (D.family.evenMap hz y.toAdd) := congrArg ofAdd (hL y.toAdd)
  let p₀ := k.symm.toMonoidHom.comp R
  have square (g) : (k (p₀ g)).val = p (includeSpecial ρ g) :=
    congrArg Subtype.val (k.apply_symm_apply (R g))
  refine ⟨hz, s, p, p₀, hs, onto, k.symm.surjective.comp ontoR, unique, ?_,
    fun g => (hk _).symm.trans (square g), component, scalar, ?_, ?_⟩
  · intro g a ha
    rw [eq_of_act g a ha, hp]
  · intro g
    have hinj : Function.Injective (includeSpecial ρ) := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : fullParameterCentralizer ρ => t.val) h))
    rw [← k.injective.eq_iff, map_one, Subtype.ext_iff]
    change (k (p₀ g)).val = 1 ↔ _
    rw [square, scalar, ← map_one (includeSpecial ρ), hinj.eq_iff]
    rfl
  · intro r r₀ hr hr₀
    have heq : r = p := by
      apply MonoidHom.ext
      intro g
      obtain ⟨a, rfl⟩ := realize g
      exact (hr _ a (act a)).trans (hp a).symm
    refine ⟨heq, MonoidHom.ext fun g => k.injective (Subtype.ext ?_)⟩
    rw [hk, hr₀, heq, square]

end Langlands.Endoscopy.Real
