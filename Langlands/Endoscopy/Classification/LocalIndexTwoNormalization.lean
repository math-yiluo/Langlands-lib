import Langlands.Endoscopy.Classification.LocalIndexTwoAubert
import Langlands.Endoscopy.Classification.LocalConnectedAubert

/-! # The §4.4 normalization on an index-two extension and the split rank-one test -/

noncomputable section

namespace Langlands.Aubert.Twisted.IndexTwo

universe uX

variable {X : Type uX} [Group X] {H : Subgroup X} (D : IndexTwo H)

/-- The quotient character has order dividing two. -/
theorem character_sq : D.character ^ 2 = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  by_cases hx : x ∈ H
  · rw [D.character_of_mem hx, one_pow]
  · rw [D.character_of_not_mem hx, neg_one_sq]

theorem character_pow_of_even {n : ℕ} (hn : Even n) : D.character ^ n = 1 := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  by_cases hx : x ∈ H
  · rw [D.character_of_mem hx, one_pow]
  · rw [D.character_of_not_mem hx, hn.neg_one_pow]

theorem character_pow_of_odd {n : ℕ} (hn : Odd n) : D.character ^ n = D.character := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply]
  by_cases hx : x ∈ H
  · rw [D.character_of_mem hx, one_pow]
  · rw [D.character_of_not_mem hx, hn.neg_one_pow]

end Langlands.Aubert.Twisted.IndexTwo

namespace Langlands.Endoscopy.Classification.LocalGroup

open CategoryTheory MeasureTheory HarmonicAnalysis Langlands.Aubert.General
  Langlands.Aubert.Twisted

universe g r

attribute [local instance] identity_locallyCompactSpace identityHaar_isHaarMeasure

variable {L : LocalGroup.{g}} {ι : Type} [Fintype ι] [LinearOrder ι]
  [NonarchimedeanGroup L.identity.toSubgroup]

omit [Fintype ι] [LinearOrder ι] in
/-- The quotient character has open kernel. -/
theorem ExtensionData.isOpen_ker_character (S : ExtensionData.{g} L ι) :
    IsOpen ((S.D.character.ker : Subgroup L.X) : Set L.X) := by
  refine Subgroup.isOpen_mono (fun x hx => ?_) L.identity.isOpen
  rw [MonoidHom.mem_ker, S.D.character_of_mem hx]

omit [Fintype ι] [LinearOrder ι] [NonarchimedeanGroup L.identity.toSubgroup] in
theorem twist_iso_of_eq_one (χ : L.X →* ℂˣ) (hχ : IsOpen ((χ.ker : Subgroup L.X) : Set L.X))
    (A : SmoothRep.{0, g, r} ℂ L.X) (h1 : χ = 1) : Nonempty (A.twist χ hχ ≅ A) := by
  subst h1
  exact ⟨SmoothRep.twistOneIso hχ A⟩

omit [Fintype ι] [LinearOrder ι] [NonarchimedeanGroup L.identity.toSubgroup] in
theorem twist_iso_of_eq (χ η : L.X →* ℂˣ) (hχ : IsOpen ((χ.ker : Subgroup L.X) : Set L.X))
    (hη : IsOpen ((η.ker : Subgroup L.X) : Set L.X)) (A : SmoothRep.{0, g, r} ℂ L.X)
    (h : χ = η) : Nonempty (A.twist χ hχ ≅ A.twist η hη) := by
  subst h
  exact ⟨Iso.refl _⟩

namespace ExtensionSystem

variable {S : ExtensionData.{g} L ι} (I : ExtensionSystem.{g, r} L ι S)

/-- If `z + zε` is even, the terminal model is the terminal cokernel. -/
theorem sharp_iso_terminal_of_even (h : Even (S.z + S.zε)) (π : L.Irr.{g, max g r}) :
    Nonempty (I.sharp π ≅ I.terminal π) :=
  twist_iso_of_eq_one _ (S.isOpen_ker _) (I.terminal π) (S.D.character_pow_of_even h)

/-- If `z + zε` is odd, the terminal model is the twist of the terminal cokernel by the
quotient character. -/
theorem sharp_iso_twist_of_odd (h : Odd (S.z + S.zε)) (π : L.Irr.{g, max g r}) :
    Nonempty (I.sharp π ≅ (I.terminal π).twist S.D.character S.isOpen_ker_character) :=
  twist_iso_of_eq _ _ (S.isOpen_ker _) S.isOpen_ker_character (I.terminal π)
    (S.D.character_pow_of_odd h)

/-- On tests vanishing on the identity subgroup, the character of the terminal model is
`(-1)^(z + zε)` times the character of the terminal cokernel. -/
theorem character_sharp_of_vanish_on (π : L.Irr.{g, max g r}) (f : SchwartzBruhat L.X)
    (hf : ∀ y, y ∈ L.identity → f y = 0) :
    Character.distribution L.haar (I.sharp π).representation (I.sharp_admissible π) f =
      (-1 : ℂ) ^ (S.z + S.zε) * Character.distribution L.haar (I.terminal π).representation
        (I.cokernel_admissible π) f :=
  character_twist_of_vanish_on L.identity.isOpen L.haar (identityHaar L) rfl S.D
    (I.cokernel π) (S.z + S.zε) (I.cokernel_admissible π) (I.sharp_admissible π)
    (I.cokernel_comp_admissible π) f hf

/-- **The twist is visible.** If `z + zε` is odd and the terminal model is isomorphic to
the terminal cokernel, then the character of the terminal cokernel vanishes on every test
vanishing on the identity subgroup. -/
theorem character_eq_zero_of_odd (h : Odd (S.z + S.zε)) (π : L.Irr.{g, max g r})
    (e : Nonempty (I.sharp π ≅ I.terminal π)) (f : SchwartzBruhat L.X)
    (hf : ∀ y, y ∈ L.identity → f y = 0) :
    Character.distribution L.haar (I.terminal π).representation (I.cokernel_admissible π) f =
      0 := by
  obtain ⟨e⟩ := e
  let u := SmoothRep.equivOfIso e
  have h1 := Character.distribution_eq_of_equivariant L.haar (I.sharp π).representation
    (I.sharp_admissible π) (I.terminal π).representation (I.cokernel_admissible π)
    u.toLinearEquiv u.toIntertwiningMap.isIntertwining
  have h2 := I.character_sharp_of_vanish_on π f hf
  rw [h1, h.neg_one_pow] at h2
  linear_combination h2 / 2

/-- **Split rank-one test.** Let `ι` be empty and `z = 1`, `zε = 0`: the case of the split
torus `SO(2) ≅ GL₁` with `ε` acting by inversion, whose split centre has dimension one and
whose `ε`-fixed points `{±1}` contain no split torus. Then `rank π = 1`, the terminal model
is the twist of the terminal cokernel by the quotient character, and on tests vanishing on
the identity subgroup the outer sum is the natural twisted trace of the single term `∅`,
the character of the terminal model is minus the outer sum, and it is minus the character
of the terminal cokernel. -/
theorem rankOne [IsEmpty ι] (hz : S.z = 1) (hzε : S.zε = 0) (π : L.Irr.{g, max g r}) :
    I.rank π = 1 ∧
      Nonempty (I.sharp π ≅ (I.terminal π).twist S.D.character S.isOpen_ker_character) ∧
      ∀ f : SchwartzBruhat L.X, (∀ y, y ∈ L.identity → f y = 0) →
        I.outer π f = naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π)
          (S.epsilon_spec π) (I.adm π) ∅ (outerRestriction L.identity.isOpen S.D f) ∧
        Character.distribution L.haar (I.sharp π).representation (I.sharp_admissible π) f =
          -I.outer π f ∧
        Character.distribution L.haar (I.sharp π).representation (I.sharp_admissible π) f =
          -Character.distribution L.haar (I.terminal π).representation
            (I.cokernel_admissible π) f := by
  have hdeg : I.deg π = 0 := by
    show Fintype.card ι - _ = 0
    rw [Fintype.card_eq_zero, Nat.zero_sub]
  have hrank : I.rank π = 1 := by
    show S.z + I.deg π = 1
    rw [hdeg, hz]
  have hodd : Odd (S.z + S.zε) := by
    rw [hz, hzε]
    exact odd_one
  refine ⟨hrank, I.sharp_iso_twist_of_odd hodd π, fun f hf => ?_⟩
  have houter : I.outer π f = naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π)
      (S.epsilon_spec π) (I.adm π) ∅ (outerRestriction L.identity.isOpen S.D f) := by
    have hmem : (∅ : Finset ι) ∈
        Finset.univ.filter (fun s : Finset ι => s.map S.F.a.toEmbedding = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.map_empty _⟩
    rw [I.outer_apply, Finset.sum_eq_single_of_mem ∅ hmem
      (fun s _ hs => absurd (Finset.eq_empty_of_isEmpty s) hs), hzε]
    simp [orbitCount]
  have hc := (I.computes π f).2 hf
  change I.outer π f = (-1 : ℂ) ^ I.rank π *
    Character.distribution L.haar (I.sharp π).representation (I.sharp_admissible π) f at hc
  refine ⟨houter, ?_, ?_⟩
  · rw [hc, hrank]
    ring
  · rw [I.character_sharp_of_vanish_on π f hf, hodd.neg_one_pow]
    ring

/-- The rank is the split-centre exponent of the connected models at the support. -/
theorem rank_eq_exponent (π : L.Irr.{g, max g r}) :
    I.rank π = ConnectedSystem.exponent S.z (I.support π) :=
  rfl

/-- **Rank of a constituent.** If an irreducible class `τ` of a connected local group with a
`ConnectedSystem` on the same index type has a cuspidal support index of the same size as
`support π`, then the rank of `π` in `models` is the rank of `τ` in the connected models
with the same split-centre dimension `z`. -/
theorem models_rank_eq_connected {L' : LocalGroup.{g}} [NonarchimedeanGroup L'.X]
    (C : ConnectedSystem.{g, 0, r} L' ι) (π : L.Irr.{g, max g r}) (τ : L'.Irr.{g, max g 0 r})
    (h : (C.support τ).card = (I.support π).card) :
    I.models.rank π = (C.models S.z).rank τ := by
  show S.z + (Fintype.card ι - (I.support π).card) = S.z + (Fintype.card ι - (C.support τ).card)
  rw [h]

end ExtensionSystem

end Langlands.Endoscopy.Classification.LocalGroup
