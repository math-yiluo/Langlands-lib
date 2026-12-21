import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Representation.Aubert.Twisted.IndexTwoCosets
import Langlands.Representation.Aubert.Twisted.IndexTwoSeparation
import Langlands.Representation.CompactCoefficient.AmbientProjector
import Langlands.Representation.Category.Twist

/-! # The index-two Aubert calculation on the local packet models -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Classification.LocalGroup

open CategoryTheory MeasureTheory HarmonicAnalysis BaseChange Langlands.Aubert.General
  Langlands.Aubert.Twisted

universe g r

section Identity

variable (L : LocalGroup.{g})

theorem identity_locallyCompactSpace : LocallyCompactSpace L.identity.toSubgroup :=
  L.identity.isOpen.locallyCompactSpace

attribute [local instance] identity_locallyCompactSpace

/-- The Haar measure of the identity subgroup: the restriction of the Haar measure of
`L.X`. -/
abbrev identityHaar : Measure L.identity.toSubgroup := L.haar.comap Subtype.val

theorem identityHaar_isHaarMeasure : (identityHaar L).IsHaarMeasure :=
  isHaarMeasure_comap_subtypeVal _ L.identity.isOpen L.haar

/-- The restriction of the model of `π` to the identity subgroup. -/
def restrictIdentity (π : L.Irr.{g, max g r}) :
    SmoothRep.{0, g, max g r} ℂ L.identity.toSubgroup :=
  SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)

end Identity

attribute [local instance] identity_locallyCompactSpace identityHaar_isHaarMeasure

variable (L : LocalGroup.{g}) (ι : Type) [Fintype ι] [LinearOrder ι]
  [NonarchimedeanGroup L.identity.toSubgroup]

/-- Standard parabolic data of the identity subgroup, with the involution `ε` of an
index-two extension acting on it. -/
structure ExtensionData where
  D : IndexTwo L.identity.toSubgroup
  P : Finset ι → Subgroup L.identity.toSubgroup
  M : Finset ι → Subgroup L.identity.toSubgroup
  U : Finset ι → Subgroup L.identity.toSubgroup
  h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s)
  closed : ∀ s, IsClosed (U s : Set L.identity.toSubgroup)
  unimodular : ∀ s, IsUnimodularModulus (U s) (closed s)
  hP : Antitone P
  hU : Monotone U
  F : FamilyTwist P M U
  hF : ∀ g, F.θ g = D.conjugation g
  ha : Function.Involutive F.a
  z : ℕ
  zε : ℕ

namespace ExtensionData

variable {L ι} (S : ExtensionData L ι)

/-- The operator of `ε` on the restriction. -/
abbrev epsilon (π : L.Irr.{g, max g r}) : L.restrictIdentity π →ₗ[ℂ] L.restrictIdentity π :=
  (L.model π).representation S.D.ε

omit [Fintype ι] [LinearOrder ι] in
theorem epsilon_spec (π : L.Irr.{g, max g r}) (g : L.identity.toSubgroup) (v : L.restrictIdentity π) :
    S.epsilon π ((L.restrictIdentity π).representation g v) =
      (L.restrictIdentity π).representation (S.F.θ g) (S.epsilon π v) := by
  rw [S.hF]
  exact S.D.restrict_epsilon (L.model π).representation g v

omit [Fintype ι] [LinearOrder ι] in
theorem epsilon_epsilon (π : L.Irr.{g, max g r}) (v : L.restrictIdentity π) :
    S.epsilon π (S.epsilon π v) = v :=
  S.D.epsilon_epsilon (L.model π).representation v

omit [Fintype ι] [LinearOrder ι] in
/-- The representation of `L.X` rebuilt from the restriction and `ε` is the model. -/
theorem extension_eq (π : L.Irr.{g, max g r}) :
    extension S.D S.F S.hF (L.restrictIdentity π) (S.epsilon π) (S.epsilon_spec π) (S.epsilon_epsilon π) =
      (L.model π).representation :=
  S.D.extend_restrict _

/-- The `X`-representation on the terminal cokernel of the restriction in degree `k`. -/
abbrev terminalRep (π : L.Irr.{g, max g r}) (k : ℕ) :=
  terminalExtension S.D S.h S.closed S.unimodular S.hP S.hU S.F S.hF S.ha (L.restrictIdentity π)
    (S.epsilon π) (S.epsilon_spec π) (S.epsilon_epsilon π) k

omit [Fintype ι] [LinearOrder ι] in
/-- The `n`-th power of the quotient character has open kernel. -/
theorem isOpen_ker (n : ℕ) : IsOpen (((S.D.character ^ n : L.X →* ℂˣ).ker : Subgroup L.X) : Set L.X) := by
  refine Subgroup.isOpen_mono (fun x hx => ?_) L.identity.isOpen
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, S.D.character_of_mem hx, one_pow]

end ExtensionData

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Connected inputs for the index-two Aubert calculation. For each admissible
irreducible `π` of `L.X`: a cuspidal support index `support π` with terminal degree
`card ι − |support π|`; exactness of the induction–Jacquet complex of the restriction
of `π` to the identity subgroup before that degree, vanishing of its terms beyond it,
and admissibility; an irreducible subrepresentation `W π` of the restriction; and the
connected irreducibility and separation statements for `W π`. -/
structure ExtensionSystem (S : ExtensionData.{g} L ι) where
  support : L.Irr.{g, max g r} → Finset ι
  adm : ∀ (π : L.Irr.{g, max g r}) k, IsAdmissible
    (Complex.degreeRepresentation S.P S.M S.U S.h S.closed (L.restrictIdentity π) k)
  exact : ∀ π : L.Irr.{g, max g r}, ∀ k < Fintype.card ι - (support π).card,
    LinearMap.ker (Complex.differential S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (L.restrictIdentity π) k).toLinearMap =
    Complex.boundary S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (L.restrictIdentity π) k
  vanish : ∀ (π : L.Irr.{g, max g r}) (s : Finset ι), Fintype.card ι - (support π).card < s.card →
    Subsingleton (Complex.Term S.P S.M S.U S.h S.closed (L.restrictIdentity π) s)
  terminal_adm : ∀ π : L.Irr.{g, max g r}, IsAdmissible (Complex.terminalRepresentation S.P S.M S.U S.h S.closed
    S.unimodular S.hP S.hU (L.restrictIdentity π) (Fintype.card ι - (support π).card))
  degree_eq : ∀ (π σ : L.Irr.{g, max g r}) (f : Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (L.restrictIdentity π) (Fintype.card ι - (support π).card) →ₗ[ℂ]
      Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (L.restrictIdentity σ) (Fintype.card ι - (support σ).card)),
    (∀ g y, f (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (L.restrictIdentity π) _ g y) = Complex.terminalRepresentation S.P S.M S.U S.h S.closed
      S.unimodular S.hP S.hU (L.restrictIdentity σ) _ g (f y)) →
    f ≠ 0 → (support π).card = (support σ).card
  W : L.Irr.{g, max g r} → SmoothRep.{0, g, max g r} ℂ L.identity.toSubgroup
  irreducible : ∀ π : L.Irr.{g, max g r}, (W π).IsIrreducible
  j : ∀ π : L.Irr.{g, max g r}, W π ⟶ L.restrictIdentity π
  j_ne : ∀ π : L.Irr.{g, max g r}, j π ≠ 0
  simple : ∀ π : L.Irr.{g, max g r}, (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
    (W π) (Fintype.card ι - (support π).card)).IsIrreducible
  conj : ∀ (π : L.Irr.{g, max g r}) (e : Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (W π) (Fintype.card ι - (support π).card) →ₗ[ℂ]
      Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (W π) (Fintype.card ι - (support π).card)),
    (∀ g y, e (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (W π) _ g y) = Complex.terminalRepresentation S.P S.M S.U S.h S.closed
      S.unimodular S.hP S.hU (W π) _ (S.D.conjugation g) (e y)) →
    e ≠ 0 → ∃ f : W π →ₗ[ℂ] W π,
      (∀ g w, f ((W π).representation g w) = (W π).representation (S.D.conjugation g) (f w)) ∧
        f ≠ 0
  sep : ∀ (π σ : L.Irr.{g, max g r}) (k : ℕ), k = Fintype.card ι - (support π).card →
    k = Fintype.card ι - (support σ).card →
    ∀ f : Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (W π) k →ₗ[ℂ]
      Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (W σ) k,
    (∀ g y, f (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (W π) k g y) = Complex.terminalRepresentation S.P S.M S.U S.h S.closed
      S.unimodular S.hP S.hU (W σ) k g (f y)) →
    f ≠ 0 → ∃ φ : W π →ₗ[ℂ] W σ,
      (∀ g w, φ ((W π).representation g w) = (W σ).representation g (φ w)) ∧ φ ≠ 0
  sep' : ∀ (π σ : L.Irr.{g, max g r}) (k : ℕ), k = Fintype.card ι - (support π).card →
    k = Fintype.card ι - (support σ).card →
    ∀ f : Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (W π) k →ₗ[ℂ]
      Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (W σ) k,
    (∀ g y, f (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
      (W π) k g y) = Complex.terminalRepresentation S.P S.M S.U S.h S.closed
      S.unimodular S.hP S.hU (W σ) k (S.D.conjugation g) (f y)) →
    f ≠ 0 → ∃ φ : W π →ₗ[ℂ] W σ,
      (∀ g w, φ ((W π).representation g w) = (W σ).representation (S.D.conjugation g) (φ w)) ∧
        φ ≠ 0

namespace ExtensionSystem

variable {L ι} {S : ExtensionData.{g} L ι} (I : ExtensionSystem.{g, r} L ι S)

/-- The terminal degree `card ι − |support π|`. -/
abbrev deg (π : L.Irr.{g, max g r}) : ℕ := Fintype.card ι - (I.support π).card

/-- The representation of `L.X` on the terminal cokernel of the restriction of `π`, in
the terminal degree. -/
abbrev cokernel (π : L.Irr.{g, max g r}) := S.terminalRep π (I.deg π)

/-- The terminal cokernel as a smooth representation of `L.X`. -/
def terminal (π : L.Irr.{g, max g r}) : SmoothRep.{0, g, max g r} ℂ L.X :=
  terminalExtensionObject S.D S.h S.closed S.unimodular S.hP S.hU S.F S.hF S.ha
    (L.restrictIdentity π) (S.epsilon π) (S.epsilon_spec π) (S.epsilon_epsilon π)
    L.identity.isOpen (I.deg π)

theorem terminal_representation (π : L.Irr.{g, max g r}) :
    (I.terminal π).representation = I.cokernel π := rfl

theorem terminal_irreducible (π : L.Irr.{g, max g r}) : (I.terminal π).IsIrreducible :=
  terminalExtension_isIrreducible S.D S.h S.closed S.unimodular S.hP S.hU S.F S.hF S.ha
    (S.epsilon π) (S.epsilon_spec π) (S.epsilon_epsilon π)
    (by rw [S.extension_eq]; exact π.val.exists_eq.choose_spec.choose)
    (by rw [S.extension_eq]; exact π.property)
    (I.irreducible π) (I.j π) (I.j_ne π) (I.deg π) (I.simple π) (I.conj π)

theorem cokernel_comp_admissible (π : L.Irr.{g, max g r}) :
    IsAdmissible ((I.cokernel π).comp L.identity.toSubgroup.subtype) := by
  rw [terminalExtension_comp_subtype]
  exact I.terminal_adm π

theorem cokernel_admissible (π : L.Irr.{g, max g r}) : IsAdmissible (I.cokernel π) :=
  isAdmissible_of_comp_subtype L.identity.isOpen _ (I.cokernel_comp_admissible π)

/-- The terminal model: the terminal cokernel twisted by the `(z + zε)`-th power of the
quotient character. -/
def sharp (π : L.Irr.{g, max g r}) : SmoothRep.{0, g, max g r} ℂ L.X :=
  (I.terminal π).twist (S.D.character ^ (S.z + S.zε)) (S.isOpen_ker _)

theorem sharp_irreducible (π : L.Irr.{g, max g r}) : (I.sharp π).IsIrreducible :=
  (SmoothRep.isIrreducible_twist_iff _ (S.isOpen_ker _) _).mpr (I.terminal_irreducible π)

theorem sharp_admissible (π : L.Irr.{g, max g r}) : IsAdmissible (I.sharp π).representation :=
  (Langlands.isAdmissible_twist_iff _ _ (S.isOpen_ker _)).mpr (I.cokernel_admissible π)

theorem separates_aux (π σ : L.Irr.{g, max g r}) (k k' : ℕ) (hk : I.deg π = k)
    (hk' : I.deg σ = k') (hkk : k = k')
    (u : (S.terminalRep π k).Equiv (S.terminalRep σ k')) : π = σ := by
  subst hkk
  have hp := π.val.exists_eq.choose_spec.choose
  have hs := σ.val.exists_eq.choose_spec.choose
  have hsimple := I.simple σ
  have hadmT := I.terminal_adm σ
  have hsimpleπ := I.simple π
  rw [show Fintype.card ι - (I.support σ).card = k from hk'] at hsimple hadmT
  rw [show Fintype.card ι - (I.support π).card = k from hk] at hsimpleπ
  have hnt : Nontrivial
      (Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU (I.W π) k) := by
    have : Representation.IsIrreducible (Complex.terminalRepresentation S.P S.M S.U S.h
        S.closed S.unimodular S.hP S.hU (I.W π) k) := hsimpleπ
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.identity.toSubgroup)
      (Complex.terminalRepresentation S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
        (I.W π) k).asModule
  obtain ⟨v⟩ := terminalExtension_separation S.D S.h S.closed S.unimodular S.hP S.hU S.F S.hF
    S.ha (S.epsilon π) (S.epsilon_spec π) (S.epsilon_epsilon π) (S.epsilon σ)
    (S.epsilon_spec σ) (S.epsilon_epsilon σ)
    (by rw [S.extension_eq]; exact hp) (by rw [S.extension_eq]; exact hs)
    (I.irreducible π) (I.irreducible σ) (I.j π) (I.j_ne π) (I.j σ) (I.j_ne σ) k hnt
    (I.sep π σ k hk.symm hk'.symm) (I.sep' π σ k hk.symm hk'.symm) hsimple hadmT u
  rw [S.extension_eq, S.extension_eq] at v
  exact Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv hp hs v).trans
      σ.val.exists_eq.choose_spec.choose_spec))

/-- Isomorphic terminal models come from the same `π`. -/
theorem separates (π σ : L.Irr.{g, max g r}) (h : Nonempty (I.sharp π ≅ I.sharp σ)) :
    π = σ := by
  obtain ⟨e⟩ := h
  let u0 := SmoothRep.equivOfIso e
  let f := Langlands.untwistIntertwining (rho := I.cokernel π) (sigma := I.cokernel σ)
    (S.D.character ^ (S.z + S.zε)) u0.toIntertwiningMap
  let u : (I.cokernel π).Equiv (I.cokernel σ) :=
    Representation.Equiv.mk u0.toLinearEquiv fun g => f.isIntertwining' g
  have hdeg : (I.support π).card = (I.support σ).card := by
    refine I.degree_eq π σ u.toLinearEquiv.toLinearMap (fun g y => ?_) ?_
    · have := Representation.IntertwiningMap.isIntertwining _ _ u.toIntertwiningMap (g : L.X) y
      rw [terminalExtension_apply_of_mem, terminalExtension_apply_of_mem] at this
      exact this
    · intro h0
      have hnt : Nontrivial (Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular S.hP S.hU
          (L.restrictIdentity π) (I.deg π)) := by
        have : Representation.IsIrreducible (I.cokernel π) := I.terminal_irreducible π
        exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (I.cokernel π).asModule
      obtain ⟨y, hy⟩ := exists_ne (0 : Complex.Terminal S.P S.M S.U S.h S.closed S.unimodular
        S.hP S.hU (L.restrictIdentity π) (I.deg π))
      apply hy
      apply u.toLinearEquiv.injective
      rw [LinearEquiv.map_zero]
      exact LinearMap.congr_fun h0 y
  exact I.separates_aux π σ (I.deg π) (I.deg σ) rfl rfl
    (show Fintype.card ι - _ = Fintype.card ι - _ by rw [hdeg]) u

/-- The support rank `z + (card ι − |support π|)`. -/
def rank (π : L.Irr.{g, max g r}) : ℕ := S.z + I.deg π

/-- The ordinary alternating sum: `(-1)^z` times the sum over all `s` of `(-1)^|s|`
times the character of the identity subgroup on the term of index `s`, evaluated at the
restriction of the test function to the identity subgroup. -/
def inner (π : L.Irr.{g, max g r}) : Distribution L.X :=
  (-1 : ℂ) ^ S.z • ∑ s : Finset ι, (-1 : ℂ) ^ s.card •
    (Character.distribution (identityHaar L)
      (Complex.termRepresentation S.P S.M S.U S.h S.closed (L.restrictIdentity π) s)
      (termAdmissible (I.adm π) s) ∘ₗ innerRestriction L.identity.isOpen)

/-- The twisted alternating sum: `(-1)^zε` times the sum over the `F.a`-stable `s` of
`(-1)` to the number of orbits of `F.a` on `s` times the twisted trace of the natural
transport on the term of index `s`, evaluated at the outer restriction of the test
function. -/
def outer (π : L.Irr.{g, max g r}) : Distribution L.X :=
  (-1 : ℂ) ^ S.zε • ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map S.F.a.toEmbedding = s),
    (-1 : ℂ) ^ orbitCount S.F.a s •
      (naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π) (S.epsilon_spec π)
        (I.adm π) s ∘ₗ outerRestriction L.identity.isOpen S.D)

theorem inner_apply (π : L.Irr.{g, max g r}) (f : SchwartzBruhat L.X) :
    I.inner π f = (-1 : ℂ) ^ S.z * ∑ s : Finset ι, (-1 : ℂ) ^ s.card *
      Character.distribution (identityHaar L)
        (Complex.termRepresentation S.P S.M S.U S.h S.closed (L.restrictIdentity π) s)
        (termAdmissible (I.adm π) s) (innerRestriction L.identity.isOpen f) := by
  simp only [inner, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, smul_eq_mul]

theorem outer_apply (π : L.Irr.{g, max g r}) (f : SchwartzBruhat L.X) :
    I.outer π f = (-1 : ℂ) ^ S.zε *
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map S.F.a.toEmbedding = s),
        (-1 : ℂ) ^ orbitCount S.F.a s *
          naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π) (S.epsilon_spec π)
            (I.adm π) s (outerRestriction L.identity.isOpen S.D f) := by
  simp only [outer, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, smul_eq_mul]

/-- The Aubert models of the index-two calculation. -/
def models : AubertModels.{g, max g r} L where
  sharp := I.sharp
  irreducible := I.sharp_irreducible
  admissible := I.sharp_admissible
  separates := I.separates
  rank := I.rank
  inner := I.inner
  outer := I.outer

/-- **Both character computations.** On tests vanishing off the identity subgroup the
ordinary alternating sum, and on tests vanishing on it the twisted alternating sum, equal
`(-1)^rank` times the character of the terminal model. -/
theorem computes (π : L.Irr.{g, max g r}) : I.models.Computes π := by
  intro f
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · show I.inner π f = (-1 : ℂ) ^ (S.z + I.deg π) * Character.distribution L.haar
      (Langlands.twist (S.D.character ^ (S.z + S.zε)) (I.cokernel π)) (I.sharp_admissible π) f
    rw [character_twist_of_vanish_off L.identity.isOpen L.haar (identityHaar L) rfl S.D
      (I.cokernel π) (S.z + S.zε) (I.cokernel_admissible π) (I.sharp_admissible π)
      (I.cokernel_comp_admissible π) f hf, I.inner_apply,
      terminalExtension_inner S.D L.identity.isOpen L.haar (identityHaar L) rfl S.h S.closed
        S.unimodular S.hP S.hU S.F S.hF S.ha (L.restrictIdentity π) (S.epsilon π)
        (S.epsilon_spec π) (S.epsilon_epsilon π) (I.adm π) (I.deg π) (I.exact π)
        (I.vanish π) (I.terminal_adm π) (I.cokernel_admissible π) f hf]
    ring
  · show I.outer π f = (-1 : ℂ) ^ (S.z + I.deg π) * Character.distribution L.haar
      (Langlands.twist (S.D.character ^ (S.z + S.zε)) (I.cokernel π)) (I.sharp_admissible π) f
    rw [character_twist_of_vanish_on L.identity.isOpen L.haar (identityHaar L) rfl S.D
      (I.cokernel π) (S.z + S.zε) (I.cokernel_admissible π) (I.sharp_admissible π)
      (I.cokernel_comp_admissible π) f hf, I.outer_apply,
      terminalExtension_outer S.D L.identity.isOpen L.haar (identityHaar L) rfl S.h S.closed
        S.unimodular S.hP S.hU S.F S.hF S.ha (L.restrictIdentity π) (S.epsilon π)
        (S.epsilon_spec π) (S.epsilon_epsilon π) (I.adm π) (I.deg π) (I.exact π)
        (I.vanish π) (I.terminal_adm π) (I.cokernel_admissible π) f hf]
    have hz : (-1 : ℂ) ^ S.z * (-1 : ℂ) ^ S.z = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-((-1 : ℂ) ^ S.zε * (-1 : ℂ) ^ I.deg π *
      Character.distribution L.haar (I.cokernel π) (I.cokernel_admissible π) f)) * hz

end ExtensionSystem

end Langlands.Endoscopy.Classification.LocalGroup
