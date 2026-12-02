import Langlands.Representation.CompactCoefficient.CentralCharacterProjectivity
import Langlands.Representation.Category.ConstituentDichotomy

/-!
# Irreducible subquotients that are projective and injective with a central character

Let `ω` be an irreducible smooth representation with central character `χ` which is projective
and injective in the full subcategory `M(G)_χ` of smooth representations with central character
`χ`. Then `ω` is a quotient of every smooth representation of finite length that has `ω` as a
subquotient. This gives a categorical criterion for the quotient conclusion of
Bernstein–Zelevinsky 2.4 (b) at finite length. The representation of finite length need not
have a central character.
-/

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.CentralCharacterQuotient

open Langlands.CentralCharacterProjectivity

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- An irreducible representation has a nonzero vector. -/
theorem exists_ne_zero_of_isIrreducible {ω : SmoothRep.{0, uG, uV} ℂ G}
    (hω : ω.IsIrreducible) : ∃ w : ω, w ≠ 0 := by
  have : ω.representation.IsIrreducible := hω
  have : Nontrivial ω.representation.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  obtain ⟨d, hd⟩ := exists_ne (0 : ω.representation.asModule)
  exact ⟨d, hd⟩

/-- The target of a surjective intertwiner out of a representation of finite length has finite
length. -/
theorem hasFiniteLength_of_surjective {X Y : SmoothRep.{0, uG, uV} ℂ G} (hX : X.HasFiniteLength)
    (p : X ⟶ Y) (hp : Function.Surjective (SmoothRep.hom p)) : Y.HasFiniteLength :=
  IsFiniteLength.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom p)) hX hp

/-- A subrepresentation, up to an injective intertwiner, of a representation of finite length
has finite length. -/
theorem hasFiniteLength_of_injective {X Y : SmoothRep.{0, uG, uV} ℂ G} (hY : Y.HasFiniteLength)
    (i : X ⟶ Y) (hi : Function.Injective (SmoothRep.hom i)) : X.HasFiniteLength :=
  IsFiniteLength.of_injective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom i)) hY hi

/-- The central defect `z - χ z` commutes with intertwiners, pointwise. -/
theorem centralDefect_apply_hom (χ : Subgroup.center G →* ℂˣ) {A B : SmoothRep.{0, uG, uV} ℂ G}
    (f : A ⟶ B) (z : Subgroup.center G) (v : A) :
    SmoothRep.hom (centralDefect χ B z) (SmoothRep.hom f v) =
      SmoothRep.hom f (SmoothRep.hom (centralDefect χ A z) v) :=
  congrArg (fun k : A ⟶ B => SmoothRep.hom k v) (comp_centralDefect χ f z)

/-- If a central defect `z - χ z` is injective on a representation of finite length, then no
irreducible representation with central character `χ` is a subquotient of it: on a subquotient
the defect is still injective, hence surjective by the Artinian property, while it vanishes on
the irreducible quotient. -/
theorem false_of_injective_centralDefect (χ : Subgroup.center G →* ℂˣ)
    {ω Y : SmoothRep.{0, uG, uV} ℂ G} (hω : ω.IsIrreducible) (hχ : ω.HasCentralCharacter χ)
    (hY : Y.HasFiniteLength) (h : SmoothRep.IsSubquotient ω Y) (z : Subgroup.center G)
    (hz : Function.Injective (SmoothRep.hom (centralDefect χ Y z))) : False := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  have hC : C.HasFiniteLength := hasFiniteLength_of_injective hY i hi
  have hCinj : Function.Injective (SmoothRep.hom (centralDefect χ C z)) := by
    intro a b hab
    apply hi
    apply hz
    rw [centralDefect_apply_hom χ i z a, centralDefect_apply_hom χ i z b, hab]
  have hArt : IsArtinian ℂ[G] C.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hC).2
  have hCsurj : Function.Surjective (SmoothRep.hom (centralDefect χ C z)) :=
    IsArtinian.surjective_of_injective_endomorphism
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (SmoothRep.hom (centralDefect χ C z))) hCinj
  obtain ⟨w, hw⟩ := exists_ne_zero_of_isIrreducible hω
  obtain ⟨c, rfl⟩ := hq w
  obtain ⟨c', rfl⟩ := hCsurj c
  apply hw
  rw [← centralDefect_apply_hom χ q z c', centralDefect_eq_zero χ hχ]
  rfl

/-- Projectivity and injectivity of `ω` in `M(G)_χ`: every object of `M(G)_χ` having `ω` as a
subquotient maps onto `ω`. -/
theorem exists_surjective_of_projective_of_injective (χ : Subgroup.center G →* ℂˣ)
    {ω : SmoothRep.{0, uG, uV} ℂ G} (hχ : ω.HasCentralCharacter χ)
    (hP : Projective (C := (centralCharacterProperty.{uG, uV} χ).FullSubcategory) ⟨ω, hχ⟩)
    (hI : Injective (C := (centralCharacterProperty.{uG, uV} χ).FullSubcategory) ⟨ω, hχ⟩)
    {Y : SmoothRep.{0, uG, uV} ℂ G} (hY : Y.HasCentralCharacter χ)
    (h : SmoothRep.IsSubquotient ω Y) :
    ∃ f : Y ⟶ ω, Function.Surjective (SmoothRep.hom f) := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  have hC : C.HasCentralCharacter χ := fun z v => hi (by
    rw [(SmoothRep.hom i).isIntertwining _ _ (z : G) v, hY z, map_smul])
  let ωs : (centralCharacterProperty.{uG, uV} χ).FullSubcategory := ⟨ω, hχ⟩
  let Cs : (centralCharacterProperty.{uG, uV} χ).FullSubcategory := ⟨C, hC⟩
  let Ys : (centralCharacterProperty.{uG, uV} χ).FullSubcategory := ⟨Y, hY⟩
  let qs : Cs ⟶ ωs := ObjectProperty.homMk q
  let is : Cs ⟶ Ys := ObjectProperty.homMk i
  have hqs : Epi qs := ⟨fun {Z} g k hgk => by
    apply ObjectProperty.hom_ext
    apply hom_ext'
    intro w
    obtain ⟨c, rfl⟩ := hq w
    exact congrArg (fun t : Cs ⟶ Z => SmoothRep.hom t.hom c) hgk⟩
  let s : ωs ⟶ Cs := Projective.factorThru (𝟙 ωs) qs
  have hs : s ≫ qs = 𝟙 ωs := Projective.factorThru_comp (𝟙 ωs) qs
  have hsq : ∀ w : ω, SmoothRep.hom q (SmoothRep.hom s.hom w) = w := fun w =>
    congrArg (fun t : ωs ⟶ ωs => SmoothRep.hom t.hom w) hs
  let j : ωs ⟶ Ys := s ≫ is
  have hjinj : Function.Injective (SmoothRep.hom j.hom) := by
    intro a b hab
    have hab' : SmoothRep.hom s.hom a = SmoothRep.hom s.hom b := hi hab
    rw [← hsq a, ← hsq b, hab']
  have hj : Mono j := ⟨fun {Z} g k hgk => by
    apply ObjectProperty.hom_ext
    apply hom_ext'
    intro v
    exact hjinj (congrArg (fun t : Z ⟶ Ys => SmoothRep.hom t.hom v) hgk)⟩
  let r : Ys ⟶ ωs := Injective.factorThru (𝟙 ωs) j
  have hr : j ≫ r = 𝟙 ωs := Injective.comp_factorThru (𝟙 ωs) j
  refine ⟨r.hom, fun w => ⟨SmoothRep.hom j.hom w, ?_⟩⟩
  exact congrArg (fun t : ωs ⟶ ωs => SmoothRep.hom t.hom w) hr

/-- Let `ω` be irreducible with central character `χ`, and suppose every smooth representation
with central character `χ` having `ω` as a subquotient maps onto `ω`. Then every smooth
representation of finite length having `ω` as a subquotient maps onto `ω`.

Among the surjections `p : X → Y` such that `ω` is a subquotient of `Y`, choose one whose kernel
is maximal (the invariant subspaces of `X` are Noetherian). For a central `z`, if the central
defect `d = z - χ z` is nonzero on `Y`, then `ω` is not a subquotient of `Y / d(Y)`, so it is a
subquotient of `d(Y) ≅ Y / ker d`; maximality forces `ker d = 0`, which
`false_of_injective_centralDefect` excludes. Hence `Y` has central character `χ`. -/
theorem exists_surjective_of_isSubquotient (χ : Subgroup.center G →* ℂˣ)
    {ω : SmoothRep.{0, uG, uV} ℂ G} (hω : ω.IsIrreducible) (hχ : ω.HasCentralCharacter χ)
    (hext : ∀ Y : SmoothRep.{0, uG, uV} ℂ G, Y.HasCentralCharacter χ →
      SmoothRep.IsSubquotient ω Y → ∃ f : Y ⟶ ω, Function.Surjective (SmoothRep.hom f))
    {X : SmoothRep.{0, uG, uV} ℂ G} (hX : X.HasFiniteLength) (h : SmoothRep.IsSubquotient ω X) :
    ∃ f : X ⟶ ω, Function.Surjective (SmoothRep.hom f) := by
  classical
  obtain ⟨hN, -⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hX
  have hGT : WellFoundedGT (Subrepresentation X.representation) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := X.representation)).strictMono.wellFoundedGT
  let 𝒮 : Set (Subrepresentation X.representation) := {W | ∃ (Y : SmoothRep.{0, uG, uV} ℂ G)
    (p : X ⟶ Y), Function.Surjective (SmoothRep.hom p) ∧ (SmoothRep.hom p).ker = W ∧
      SmoothRep.IsSubquotient ω Y}
  have hne : 𝒮.Nonempty := ⟨_, X, 𝟙 X, fun x => ⟨x, rfl⟩, rfl, h⟩
  obtain ⟨W, ⟨Y, p, hp, hpW, hωY⟩, hmax⟩ :=
    (wellFounded_gt (α := Subrepresentation X.representation)).has_min 𝒮 hne
  have hYfl : Y.HasFiniteLength := hasFiniteLength_of_surjective hX p hp
  -- No proper quotient of `Y` by a nonzero kernel keeps `ω` as a subquotient.
  have hM : ∀ (Y' : SmoothRep.{0, uG, uV} ℂ G) (q : Y ⟶ Y'),
      Function.Surjective (SmoothRep.hom q) → (∃ y, y ≠ 0 ∧ SmoothRep.hom q y = 0) →
        ¬ SmoothRep.IsSubquotient ω Y' := by
    rintro Y' q hq ⟨y, hy0, hqy⟩ hω'
    have hpq : Function.Surjective (SmoothRep.hom (p ≫ q)) := hq.comp hp
    apply hmax _ ⟨Y', p ≫ q, hpq, rfl, hω'⟩
    rw [← hpW]
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      have hx' : SmoothRep.hom p x = 0 := hx
      change SmoothRep.hom q (SmoothRep.hom p x) = 0
      rw [hx', map_zero]
    · intro heq
      obtain ⟨x, rfl⟩ := hp y
      have hx : x ∈ (SmoothRep.hom (p ≫ q)).ker := hqy
      rw [← heq] at hx
      exact hy0 hx
  have hzero : ∀ (z : Subgroup.center G) (y : Y),
      SmoothRep.hom (centralDefect χ Y z) y = 0 := by
    intro z
    by_contra hne
    push Not at hne
    obtain ⟨y₀, hy₀⟩ := hne
    let d := SmoothRep.hom (centralDefect χ Y z)
    let R := d.range
    have hdR : ∀ y, d y ∈ R.toSubmodule := fun y => ⟨y, rfl⟩
    have h1 : ¬ SmoothRep.IsSubquotient ω (SmoothRep.quotient Y R) := by
      refine hM _ (SmoothRep.mkQ Y R) (SmoothRep.mkQ_surjective Y R) ⟨d y₀, hy₀, ?_⟩
      exact (Submodule.Quotient.mk_eq_zero R.toSubmodule).mpr (hdR y₀)
    have h2 : SmoothRep.IsSubquotient ω (SmoothRep.subrepresentation Y R) :=
      (SmoothRep.irreducibleSubquotient_dichotomy hω hωY R).resolve_right h1
    let d' : Y ⟶ SmoothRep.subrepresentation Y R := SmoothRep.ofHom {
      toLinearMap := d.toLinearMap.codRestrict R.toSubmodule hdR
      isIntertwining' := fun g => by
        ext y
        exact Subtype.ext (d.isIntertwining _ _ g y) }
    have hd'surj : Function.Surjective (SmoothRep.hom d') := by
      rintro ⟨w, ⟨y, rfl⟩⟩
      exact ⟨y, rfl⟩
    have hinj : Function.Injective d := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      by_contra hy0
      exact hM _ d' hd'surj ⟨y, hy0, Subtype.ext hy⟩ h2
    exact false_of_injective_centralDefect χ hω hχ hYfl hωY z hinj
  have hYχ : Y.HasCentralCharacter χ :=
    hasCentralCharacter_of_centralDefect χ fun z => hom_ext' fun y => by
      rw [hzero z y]
      rfl
  obtain ⟨f, hf⟩ := hext Y hYχ hωY
  exact ⟨p ≫ f, hf.comp hp⟩

section Compact

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]

/-- Let `ω` be irreducible with central character `χ` and compactly supported smooth-dual
coefficients on an open normal subgroup `H` such that `H ⊔ center G` has finite index. Then every
smooth representation of finite length having `ω` as a subquotient maps onto `ω`, as in the
quotient conclusion of Bernstein–Zelevinsky 2.4 (b) and its extension to covers by
Kaplan–Szpruch (p. 4368). -/
theorem exists_surjective_of_compactRestriction
    (H : OpenSubgroup G) [H.toSubgroup.Normal]
    [(H.toSubgroup ⊔ Subgroup.center G).FiniteIndex]
    (χ : Subgroup.center G →* ℂˣ) {ω : SmoothRep.{0, uG, uV} ℂ G}
    (hχ : ω.HasCentralCharacter χ) (hω : ω.IsIrreducible)
    (hc : HasCompactSmoothDualCoefficients
      (SmoothRep.restrictSubgroup H.toSubgroup ω).representation)
    {X : SmoothRep.{0, uG, uV} ℂ G} (hX : X.HasFiniteLength) (h : SmoothRep.IsSubquotient ω X) :
    ∃ f : X ⟶ ω, Function.Surjective (SmoothRep.hom f) := by
  obtain ⟨hP, hI⟩ := projective_and_injective_of_compactRestriction H χ ω hχ hω hc
  exact exists_surjective_of_isSubquotient χ hω hχ
    (fun _ hY hY' => exists_surjective_of_projective_of_injective χ hχ hP hI hY hY') hX h

end Compact

end Langlands.CentralCharacterQuotient
