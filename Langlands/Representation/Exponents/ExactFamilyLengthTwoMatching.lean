import Langlands.Representation.Filtration.LengthTwoMatching
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.SubquotientAlgebraProof
import Langlands.Representation.Category.IrreducibleSubquotientExistence
import Langlands.Representation.Category.SubrepresentationSums

/-! # Matching composition factors through a detecting family of exact functors

Renard's maximal-Levi argument in VI.5.4 measures a representation `τ` by the total length
`l'(τ) = ∑ l(r_Q τ)` of its images under finitely many exact Jacquet functors. If these
functors detect every irreducible subquotient of two representations `π` and `π'`, if
`l'(π), l'(π') ≤ 2`, if there are nonzero intertwiners in both directions, and if such an
intertwiner can be nonzero on a subrepresentation of total length one only when `π ≅ π'`,
then `π` and `π'` have the same Jordan–Hölder factors. This module derives that from the
published `lengthTwoFactorMatchingCriterion`.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.RepresentedParabolic

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  {ι : Type*} [Fintype ι]

/-- The total length of the images of a smooth representation under a finite family of
functors. -/
def familyLength (J : ι → SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (A : SmoothRep.{0, uG, uV} ℂ G) : ℕ∞ :=
  ∑ i, repLength ((J i).obj A).representation

variable {J : ι → SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H}

theorem familyLength_congr {A B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ B) :
    familyLength J A = familyLength J B :=
  Finset.sum_congr rfl fun i _ => repLength_congr (SmoothRep.equivOfIso ((J i).mapIso e))

/-- Total length is additive along short exact sequences when every functor is exact. -/
theorem familyLength_eq_add (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    {A B C : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Injective (SmoothRep.hom f)) (hg : Function.Surjective (SmoothRep.hom g))
    (hfg : LinearMap.range (SmoothRep.hom f).toLinearMap =
      LinearMap.ker (SmoothRep.hom g).toLinearMap) :
    familyLength J B = familyLength J A + familyLength J C := by
  unfold familyLength
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := hJ i A B C f g hf hg hfg
  exact repLength_eq_add_of_exact _ _ h1 h3 h2

/-- An exact functor sends a zero representation to a zero representation. -/
theorem subsingleton_obj_of_subsingleton
    {K : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H}
    (hK : Derivative.Mirabolic.MapsShortExactIntertwiners K)
    (A : SmoothRep.{0, uG, uV} ℂ G) [Subsingleton A] : Subsingleton (K.obj A) := by
  have hid : Function.Injective (SmoothRep.hom (𝟙 A)) := fun x y _ => Subsingleton.elim x y
  have hsurj : Function.Surjective (SmoothRep.hom (𝟙 A)) := fun x => ⟨x, rfl⟩
  have hex : LinearMap.range (SmoothRep.hom (𝟙 A)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (𝟙 A)).toLinearMap := Subsingleton.elim _ _
  obtain ⟨-, h2, -⟩ := hK A A A (𝟙 A) (𝟙 A) hid hsurj hex
  rw [K.map_id] at h2
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ LinearMap.ker (SmoothRep.hom (𝟙 (K.obj A))).toLinearMap := by
    rw [← h2]; exact ⟨x, rfl⟩
  have hy : y ∈ LinearMap.ker (SmoothRep.hom (𝟙 (K.obj A))).toLinearMap := by
    rw [← h2]; exact ⟨y, rfl⟩
  have hx0 : x = 0 := hx
  have hy0 : y = 0 := hy
  rw [hx0, hy0]

/-- A nontrivial subquotient makes the ambient representation nontrivial. -/
theorem nontrivial_of_isSubquotient {A B : SmoothRep.{0, uH, uV} ℂ H} (h : SmoothRep.IsSubquotient B A) [Nontrivial B] :
    Nontrivial A := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  obtain ⟨c, rfl⟩ := hq b
  have hc : c ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
  refine ⟨⟨SmoothRep.hom i c, 0, fun h0 => hc (hi (by rw [h0, map_zero]))⟩⟩

/-- Detection of irreducible subquotients makes the total length of a nonzero
representation positive. -/
theorem one_le_familyLength (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    (Y : SmoothRep.{0, uG, uV} ℂ G) [Nontrivial Y]
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible → SmoothRep.IsSubquotient X Y →
      ∃ i, Nontrivial ((J i).obj X)) :
    1 ≤ familyLength J Y := by
  obtain ⟨X, hX, hXY⟩ := SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial Y
  obtain ⟨i, hi⟩ := hdet X hX hXY
  have hsub := ExactSmoothTransport.map_isSubquotient (J i) (hJ i) hXY
  have : Nontrivial ((J i).obj Y) := nontrivial_of_isSubquotient hsub
  have hpos : 0 < repLength ((J i).obj Y).representation := repLength_pos_iff.mpr this
  calc (1 : ℕ∞) ≤ repLength ((J i).obj Y).representation := Order.one_le_iff_pos.mpr hpos
    _ ≤ familyLength J Y :=
      Finset.single_le_sum (f := fun j => repLength ((J j).obj Y).representation)
        (fun j _ => zero_le) (Finset.mem_univ i)

section Subrepresentations

variable (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
  (π : SmoothRep.{0, uG, uV} ℂ G)

include hJ in
/-- Total length of a representation splits along a subrepresentation and its quotient. -/
theorem familyLength_eq_sub_add_quotient (S : Subrepresentation π.representation) :
    familyLength J π = familyLength J (SmoothRep.subrepresentation π S) +
      familyLength J (SmoothRep.quotient π S) := by
  refine familyLength_eq_add hJ (SmoothRep.subtype π S) (SmoothRep.mkQ π S)
    (SmoothRep.subtype_injective π S) (SmoothRep.mkQ_surjective π S) ?_
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

/-- The whole invariant subspace has the total length of the representation. -/
theorem familyLength_subrepresentation_top :
    familyLength J (SmoothRep.subrepresentation π ⊤) = familyLength J π :=
  familyLength_congr (SmoothRep.mkIso ((SmoothRep.hom (SmoothRep.subtype π ⊤)).ofBijective
    ⟨SmoothRep.subtype_injective π ⊤, fun a => ⟨⟨a, Submodule.mem_top⟩, rfl⟩⟩))

include hJ in
/-- The zero invariant subspace has total length zero. -/
theorem familyLength_subrepresentation_bot :
    familyLength J (SmoothRep.subrepresentation π ⊥) = 0 := by
  have : Subsingleton (SmoothRep.subrepresentation π ⊥) := by
    refine ⟨?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    subst ha' hb'
    rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  have := subsingleton_obj_of_subsingleton (hJ i) (SmoothRep.subrepresentation π ⊥)
  exact repLength_eq_zero_iff.mpr this

include hJ in
theorem familyLength_subrepresentation_le (S : Subrepresentation π.representation) :
    familyLength J (SmoothRep.subrepresentation π S) ≤ familyLength J π := by
  rw [familyLength_eq_sub_add_quotient hJ π S]
  exact le_self_add

include hJ in
/-- Strict monotonicity of total length on invariant subspaces, under detection. -/
theorem familyLength_subrepresentation_lt
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible → SmoothRep.IsSubquotient X π →
      ∃ i, Nontrivial ((J i).obj X))
    (hfin : familyLength J π ≠ ⊤)
    {S T : Subrepresentation π.representation} (hST : S < T) :
    familyLength J (SmoothRep.subrepresentation π S) <
      familyLength J (SmoothRep.subrepresentation π T) := by
  let S' : Subrepresentation (SmoothRep.subrepresentation π T).representation :=
    SmoothRep.subrepresentationPreimage (SmoothRep.subtype π T) S
  let Q := SmoothRep.quotient (SmoothRep.subrepresentation π T) S'
  have hadd : familyLength J (SmoothRep.subrepresentation π T) =
      familyLength J (SmoothRep.subrepresentation π S) + familyLength J Q := by
    refine familyLength_eq_add hJ (SmoothRep.subrepresentationInclusion hST.le)
      (SmoothRep.mkQ _ S') (SmoothRep.subrepresentationInclusion_injective hST.le)
      (SmoothRep.mkQ_surjective _ S') ?_
    change LinearMap.range (S.toSubmodule.inclusion hST.le) = LinearMap.ker S'.toSubmodule.mkQ
    rw [Submodule.ker_mkQ]
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨w, hw⟩, hwv⟩
      have : w = v := congrArg Subtype.val hwv
      subst this
      exact hw
    · intro hvS
      exact ⟨⟨v, hvS⟩, rfl⟩
  obtain ⟨v, hvT, hvS⟩ := IsConcreteLE.exists_of_lt hST
  have hQ : Nontrivial Q := by
    refine ⟨⟨(Submodule.Quotient.mk (p := S'.toSubmodule) (⟨v, hvT⟩ : T.toSubmodule) : Q), 0,
      fun h => hvS ?_⟩⟩
    have h' := (Submodule.Quotient.mk_eq_zero S'.toSubmodule).mp h
    exact h'
  have hQπ : SmoothRep.IsSubquotient Q π := ⟨T, S', ⟨Iso.refl _⟩⟩
  have h1 : 1 ≤ familyLength J Q := one_le_familyLength hJ Q fun X hX hXQ =>
    hdet X hX (smoothSubquotientTransitivity ℂ G π Q X hXQ hQπ)
  have hfinS : familyLength J (SmoothRep.subrepresentation π S) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (familyLength_subrepresentation_le hJ π S)
  rw [hadd]
  calc familyLength J (SmoothRep.subrepresentation π S)
      < familyLength J (SmoothRep.subrepresentation π S) + 1 :=
        ENat.lt_add_one_iff hfinS |>.mpr le_rfl
    _ ≤ _ := add_le_add le_rfl h1

end Subrepresentations

/-- **Matching through a detecting exact family.** Two smooth representations with total
length at most two, detected by a finite family of exact functors, with nonzero
intertwiners in both directions which can be nonzero on a subrepresentation of total
length one only when the two representations are equivalent, have the same composition
factors. -/
theorem haveSameJordanHolderFactors_of_familyLength_le_two
    (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    (π π' : SmoothRep.{0, uG, uV} ℂ G)
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible →
      SmoothRep.IsSubquotient X π → ∃ i, Nontrivial ((J i).obj X))
    (hdet' : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible →
      SmoothRep.IsSubquotient X π' → ∃ i, Nontrivial ((J i).obj X))
    (hπ : familyLength J π ≤ 2) (hπ' : familyLength J π' ≤ 2)
    (A : π.representation.IntertwiningMap π'.representation)
    (A' : π'.representation.IntertwiningMap π.representation) (hA : A ≠ 0) (hA' : A' ≠ 0)
    (hone : ∀ S : Subrepresentation π.representation,
      familyLength J (SmoothRep.subrepresentation π S) = 1 → (∃ v ∈ S, A v ≠ 0) →
        Nonempty (π.representation.Equiv π'.representation))
    (hone' : ∀ S' : Subrepresentation π'.representation,
      familyLength J (SmoothRep.subrepresentation π' S') = 1 → (∃ w ∈ S', A' w ≠ 0) →
        Nonempty (π.representation.Equiv π'.representation)) :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj π) (SmoothRep.toRep.obj π') := by
  have two_ne_top : (2 : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 2
  have hfin : familyLength J π ≠ ⊤ := ne_top_of_le_ne_top two_ne_top hπ
  have hfin' : familyLength J π' ≠ ⊤ := ne_top_of_le_ne_top two_ne_top hπ'
  let μ : Subrepresentation π.representation → ℕ := fun S =>
    (familyLength J (SmoothRep.subrepresentation π S)).toNat
  let ν : Subrepresentation π'.representation → ℕ := fun S =>
    (familyLength J (SmoothRep.subrepresentation π' S)).toNat
  have hμc : ∀ S, (μ S : ℕ∞) = familyLength J (SmoothRep.subrepresentation π S) := fun S =>
    ENat.natCast_toNat (ne_top_of_le_ne_top hfin (familyLength_subrepresentation_le hJ π S))
  have hνc : ∀ S, (ν S : ℕ∞) = familyLength J (SmoothRep.subrepresentation π' S) := fun S =>
    ENat.natCast_toNat (ne_top_of_le_ne_top hfin' (familyLength_subrepresentation_le hJ π' S))
  have hmono : StrictMono μ := fun S T hST => by
    have := familyLength_subrepresentation_lt hJ π hdet hfin hST
    rw [← hμc, ← hμc] at this
    exact_mod_cast this
  have hmono' : StrictMono ν := fun S T hST => by
    have := familyLength_subrepresentation_lt hJ π' hdet' hfin' hST
    rw [← hνc, ← hνc] at this
    exact_mod_cast this
  have hbot : μ ⊥ = 0 := by
    have h := hμc ⊥
    rw [familyLength_subrepresentation_bot hJ π] at h
    exact_mod_cast h
  have hbot' : ν ⊥ = 0 := by
    have h := hνc ⊥
    rw [familyLength_subrepresentation_bot hJ π'] at h
    exact_mod_cast h
  have htop : μ ⊤ ≤ 2 := by
    have h := hμc ⊤
    rw [familyLength_subrepresentation_top π] at h
    have : (μ ⊤ : ℕ∞) ≤ 2 := h ▸ hπ
    exact_mod_cast this
  have htop' : ν ⊤ ≤ 2 := by
    have h := hνc ⊤
    rw [familyLength_subrepresentation_top π'] at h
    have : (ν ⊤ : ℕ∞) ≤ 2 := h ▸ hπ'
    exact_mod_cast this
  -- The corestriction of an intertwiner onto its image.
  have hsplit : ∀ (B B' : SmoothRep.{0, uG, uV} ℂ G)
      (f : B.representation.IntertwiningMap B'.representation),
      familyLength J B = familyLength J (SmoothRep.subrepresentation B f.ker) +
        familyLength J (SmoothRep.subrepresentation B' f.range) := by
    intro B B' f
    let g : B ⟶ SmoothRep.subrepresentation B' f.range := SmoothRep.ofHom
      { toLinearMap := f.toLinearMap.rangeRestrict
        isIntertwining' := fun x => by
          ext v
          exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f x v) }
    refine familyLength_eq_add hJ (SmoothRep.subtype B f.ker) g
      (SmoothRep.subtype_injective B f.ker) ?_ ?_
    · rintro ⟨w, v, rfl⟩
      exact ⟨v, rfl⟩
    · change LinearMap.range (f.ker.toSubmodule.subtype) = LinearMap.ker f.toLinearMap.rangeRestrict
      rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
      rfl
  have hadd : μ ⊤ = μ A.ker + ν A.range := by
    have h := hsplit π π' A
    rw [← familyLength_subrepresentation_top π (J := J), ← hμc, ← hμc, ← hνc] at h
    exact_mod_cast h
  have hadd' : ν ⊤ = ν A'.ker + μ A'.range := by
    have h := hsplit π' π A'
    rw [← familyLength_subrepresentation_top π' (J := J), ← hνc, ← hνc, ← hμc] at h
    exact_mod_cast h
  refine LengthTwo.lengthTwoFactorMatchingCriterion ℂ G π π' π.representation π'.representation μ ν
    hmono hmono' hbot hbot' htop htop' A A' hA hA' hadd hadd' ?_ ?_
  · intro S hS hAS
    refine hone S ?_ hAS
    rw [← hμc, hS]
    rfl
  · intro S hS hAS
    refine hone' S ?_ hAS
    rw [← hνc, hS]
    rfl

end Langlands.Aubert.General.RepresentedParabolic
