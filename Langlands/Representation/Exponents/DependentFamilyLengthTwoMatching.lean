import Langlands.Representation.Exponents.ExactFamilyLengthTwoMatching

/-! # Matching composition factors through a detecting family of exact functors with varying
targets

The criterion `haveSameJordanHolderFactors_of_familyLength_le_two` measures a representation
by the total length of its images under finitely many exact functors into one fixed group.
Jacquet functors along the standard parabolics of a fixed rank land in different Levi
subgroups, so this module restates the total length and the criterion for a finite family of
exact functors `J i : SmoothRep G ⥤ SmoothRep (H i)` whose target group depends on the index.
The proofs are those of the fixed-target module, read index by index.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.RepresentedParabolic

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {ι : Type*} [Fintype ι]
  {H : ι → Type uH} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- The total length of the images of a smooth representation under a finite family of
functors with varying target groups. -/
def dependentFamilyLength (J : ∀ i, SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ (H i))
    (A : SmoothRep.{0, uG, uV} ℂ G) : ℕ∞ :=
  ∑ i, repLength ((J i).obj A).representation

variable {J : ∀ i, SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ (H i)}

theorem dependentFamilyLength_congr {A B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ B) :
    dependentFamilyLength J A = dependentFamilyLength J B :=
  Finset.sum_congr rfl fun i _ => repLength_congr (SmoothRep.equivOfIso ((J i).mapIso e))

/-- Total length is additive along short exact sequences when every functor is exact. -/
theorem dependentFamilyLength_eq_add
    (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    {A B C : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Injective (SmoothRep.hom f)) (hg : Function.Surjective (SmoothRep.hom g))
    (hfg : LinearMap.range (SmoothRep.hom f).toLinearMap =
      LinearMap.ker (SmoothRep.hom g).toLinearMap) :
    dependentFamilyLength J B = dependentFamilyLength J A + dependentFamilyLength J C := by
  unfold dependentFamilyLength
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := hJ i A B C f g hf hg hfg
  exact repLength_eq_add_of_exact _ _ h1 h3 h2

/-- Detection of irreducible subquotients makes the total length of a nonzero
representation positive. -/
theorem one_le_dependentFamilyLength
    (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    (Y : SmoothRep.{0, uG, uV} ℂ G) [Nontrivial Y]
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible → SmoothRep.IsSubquotient X Y →
      ∃ i, Nontrivial ((J i).obj X)) :
    1 ≤ dependentFamilyLength J Y := by
  obtain ⟨X, hX, hXY⟩ := SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial Y
  obtain ⟨i, hi⟩ := hdet X hX hXY
  have hsub := ExactSmoothTransport.map_isSubquotient (J i) (hJ i) hXY
  have : Nontrivial ((J i).obj Y) := nontrivial_of_isSubquotient hsub
  have hpos : 0 < repLength ((J i).obj Y).representation := repLength_pos_iff.mpr this
  calc (1 : ℕ∞) ≤ repLength ((J i).obj Y).representation := Order.one_le_iff_pos.mpr hpos
    _ ≤ dependentFamilyLength J Y :=
      Finset.single_le_sum (f := fun j => repLength ((J j).obj Y).representation)
        (fun j _ => zero_le) (Finset.mem_univ i)

section Subrepresentations

variable (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
  (π : SmoothRep.{0, uG, uV} ℂ G)

include hJ in
/-- Total length of a representation splits along a subrepresentation and its quotient. -/
theorem dependentFamilyLength_eq_sub_add_quotient (S : Subrepresentation π.representation) :
    dependentFamilyLength J π = dependentFamilyLength J (SmoothRep.subrepresentation π S) +
      dependentFamilyLength J (SmoothRep.quotient π S) := by
  refine dependentFamilyLength_eq_add hJ (SmoothRep.subtype π S) (SmoothRep.mkQ π S)
    (SmoothRep.subtype_injective π S) (SmoothRep.mkQ_surjective π S) ?_
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

/-- The whole invariant subspace has the total length of the representation. -/
theorem dependentFamilyLength_subrepresentation_top :
    dependentFamilyLength J (SmoothRep.subrepresentation π ⊤) = dependentFamilyLength J π :=
  dependentFamilyLength_congr (SmoothRep.mkIso ((SmoothRep.hom (SmoothRep.subtype π ⊤)).ofBijective
    ⟨SmoothRep.subtype_injective π ⊤, fun a => ⟨⟨a, Submodule.mem_top⟩, rfl⟩⟩))

include hJ in
/-- The zero invariant subspace has total length zero. -/
theorem dependentFamilyLength_subrepresentation_bot :
    dependentFamilyLength J (SmoothRep.subrepresentation π ⊥) = 0 := by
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
theorem dependentFamilyLength_subrepresentation_le (S : Subrepresentation π.representation) :
    dependentFamilyLength J (SmoothRep.subrepresentation π S) ≤ dependentFamilyLength J π := by
  rw [dependentFamilyLength_eq_sub_add_quotient hJ π S]
  exact le_self_add

include hJ in
/-- Strict monotonicity of total length on invariant subspaces, under detection. -/
theorem dependentFamilyLength_subrepresentation_lt
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible → SmoothRep.IsSubquotient X π →
      ∃ i, Nontrivial ((J i).obj X))
    (hfin : dependentFamilyLength J π ≠ ⊤)
    {S T : Subrepresentation π.representation} (hST : S < T) :
    dependentFamilyLength J (SmoothRep.subrepresentation π S) <
      dependentFamilyLength J (SmoothRep.subrepresentation π T) := by
  let S' : Subrepresentation (SmoothRep.subrepresentation π T).representation :=
    SmoothRep.subrepresentationPreimage (SmoothRep.subtype π T) S
  let Q := SmoothRep.quotient (SmoothRep.subrepresentation π T) S'
  have hadd : dependentFamilyLength J (SmoothRep.subrepresentation π T) =
      dependentFamilyLength J (SmoothRep.subrepresentation π S) +
        dependentFamilyLength J Q := by
    refine dependentFamilyLength_eq_add hJ (SmoothRep.subrepresentationInclusion hST.le)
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
  have h1 : 1 ≤ dependentFamilyLength J Q := one_le_dependentFamilyLength hJ Q fun X hX hXQ =>
    hdet X hX (smoothSubquotientTransitivity ℂ G π Q X hXQ hQπ)
  have hfinS : dependentFamilyLength J (SmoothRep.subrepresentation π S) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (dependentFamilyLength_subrepresentation_le hJ π S)
  rw [hadd]
  calc dependentFamilyLength J (SmoothRep.subrepresentation π S)
      < dependentFamilyLength J (SmoothRep.subrepresentation π S) + 1 :=
        ENat.lt_add_one_iff hfinS |>.mpr le_rfl
    _ ≤ _ := add_le_add le_rfl h1

end Subrepresentations

/-- **Matching through a detecting exact family with varying targets.** Two smooth
representations with total length at most two, detected by a finite family of exact functors,
with nonzero intertwiners in both directions which can be nonzero on a subrepresentation of
total length one only when the two representations are equivalent, have the same composition
factors. -/
theorem haveSameJordanHolderFactors_of_dependentFamilyLength_le_two
    (hJ : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (J i))
    (π π' : SmoothRep.{0, uG, uV} ℂ G)
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible →
      SmoothRep.IsSubquotient X π → ∃ i, Nontrivial ((J i).obj X))
    (hdet' : ∀ X : SmoothRep.{0, uG, uV} ℂ G, X.IsIrreducible →
      SmoothRep.IsSubquotient X π' → ∃ i, Nontrivial ((J i).obj X))
    (hπ : dependentFamilyLength J π ≤ 2) (hπ' : dependentFamilyLength J π' ≤ 2)
    (A : π.representation.IntertwiningMap π'.representation)
    (A' : π'.representation.IntertwiningMap π.representation) (hA : A ≠ 0) (hA' : A' ≠ 0)
    (hone : ∀ S : Subrepresentation π.representation,
      dependentFamilyLength J (SmoothRep.subrepresentation π S) = 1 → (∃ v ∈ S, A v ≠ 0) →
        Nonempty (π.representation.Equiv π'.representation))
    (hone' : ∀ S' : Subrepresentation π'.representation,
      dependentFamilyLength J (SmoothRep.subrepresentation π' S') = 1 → (∃ w ∈ S', A' w ≠ 0) →
        Nonempty (π.representation.Equiv π'.representation)) :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj π) (SmoothRep.toRep.obj π') := by
  have two_ne_top : (2 : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 2
  have hfin : dependentFamilyLength J π ≠ ⊤ := ne_top_of_le_ne_top two_ne_top hπ
  have hfin' : dependentFamilyLength J π' ≠ ⊤ := ne_top_of_le_ne_top two_ne_top hπ'
  let μ : Subrepresentation π.representation → ℕ := fun S =>
    (dependentFamilyLength J (SmoothRep.subrepresentation π S)).toNat
  let ν : Subrepresentation π'.representation → ℕ := fun S =>
    (dependentFamilyLength J (SmoothRep.subrepresentation π' S)).toNat
  have hμc : ∀ S, (μ S : ℕ∞) = dependentFamilyLength J (SmoothRep.subrepresentation π S) :=
    fun S => ENat.natCast_toNat
      (ne_top_of_le_ne_top hfin (dependentFamilyLength_subrepresentation_le hJ π S))
  have hνc : ∀ S, (ν S : ℕ∞) = dependentFamilyLength J (SmoothRep.subrepresentation π' S) :=
    fun S => ENat.natCast_toNat
      (ne_top_of_le_ne_top hfin' (dependentFamilyLength_subrepresentation_le hJ π' S))
  have hmono : StrictMono μ := fun S T hST => by
    have := dependentFamilyLength_subrepresentation_lt hJ π hdet hfin hST
    rw [← hμc, ← hμc] at this
    exact_mod_cast this
  have hmono' : StrictMono ν := fun S T hST => by
    have := dependentFamilyLength_subrepresentation_lt hJ π' hdet' hfin' hST
    rw [← hνc, ← hνc] at this
    exact_mod_cast this
  have hbot : μ ⊥ = 0 := by
    have h := hμc ⊥
    rw [dependentFamilyLength_subrepresentation_bot hJ π] at h
    exact_mod_cast h
  have hbot' : ν ⊥ = 0 := by
    have h := hνc ⊥
    rw [dependentFamilyLength_subrepresentation_bot hJ π'] at h
    exact_mod_cast h
  have htop : μ ⊤ ≤ 2 := by
    have h := hμc ⊤
    rw [dependentFamilyLength_subrepresentation_top π] at h
    have : (μ ⊤ : ℕ∞) ≤ 2 := h ▸ hπ
    exact_mod_cast this
  have htop' : ν ⊤ ≤ 2 := by
    have h := hνc ⊤
    rw [dependentFamilyLength_subrepresentation_top π'] at h
    have : (ν ⊤ : ℕ∞) ≤ 2 := h ▸ hπ'
    exact_mod_cast this
  -- The corestriction of an intertwiner onto its image.
  have hsplit : ∀ (B B' : SmoothRep.{0, uG, uV} ℂ G)
      (f : B.representation.IntertwiningMap B'.representation),
      dependentFamilyLength J B = dependentFamilyLength J (SmoothRep.subrepresentation B f.ker) +
        dependentFamilyLength J (SmoothRep.subrepresentation B' f.range) := by
    intro B B' f
    let g : B ⟶ SmoothRep.subrepresentation B' f.range := SmoothRep.ofHom
      { toLinearMap := f.toLinearMap.rangeRestrict
        isIntertwining' := fun x => by
          ext v
          exact Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f x v) }
    refine dependentFamilyLength_eq_add hJ (SmoothRep.subtype B f.ker) g
      (SmoothRep.subtype_injective B f.ker) ?_ ?_
    · rintro ⟨w, v, rfl⟩
      exact ⟨v, rfl⟩
    · change LinearMap.range (f.ker.toSubmodule.subtype) =
        LinearMap.ker f.toLinearMap.rangeRestrict
      rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
      rfl
  have hadd : μ ⊤ = μ A.ker + ν A.range := by
    have h := hsplit π π' A
    rw [← dependentFamilyLength_subrepresentation_top π (J := J), ← hμc, ← hμc, ← hνc] at h
    exact_mod_cast h
  have hadd' : ν ⊤ = ν A'.ker + μ A'.range := by
    have h := hsplit π' π A'
    rw [← dependentFamilyLength_subrepresentation_top π' (J := J), ← hνc, ← hνc, ← hμc] at h
    exact_mod_cast h
  refine LengthTwo.lengthTwoFactorMatchingCriterion ℂ G π π' π.representation π'.representation
    μ ν hmono hmono' hbot hbot' htop htop' A A' hA hA' hadd hadd' ?_ ?_
  · intro S hS hAS
    refine hone S ?_ hAS
    rw [← hμc, hS]
    rfl
  · intro S hS hAS
    refine hone' S ?_ hAS
    rw [← hνc, hS]
    rfl

end Langlands.Aubert.General.RepresentedParabolic
