import Langlands.Covering.KazhdanPatterson.LeviCoverComparison
import Langlands.Representation.Category.RestrictionSubquotients
import Langlands.Representation.CompactCoefficient.GroupTransport
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Genuine smooth representations with a fixed coefficient character -/

open CategoryTheory

namespace Langlands.KazhdanPatterson

universe uA uG uH uV uF

/-- A choice of faithful complex character of the coefficient group. -/
abbrev FaithfulCoefficientCharacter (A : Type uA) [CommGroup A] :=
  { ε : A →* ℂˣ // Function.Injective ε }

section Coefficients

variable {A : Type uA} [CommGroup A]
  {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  (ι : A →* G) (ε : FaithfulCoefficientCharacter A)

/-- The specified coefficient embedding acts on every vector by the fixed scalar. -/
def genuineSmoothProperty : ObjectProperty (SmoothRep.{0, uG, uV} ℂ G) :=
  fun V => ∀ a v, V.representation (ι a) v = (ε.val a : ℂ) • v

/-- The full smooth category with prescribed genuine coefficient action. -/
abbrev GenuineSmoothRep := (genuineSmoothProperty.{uA, uG, uV} ι ε).FullSubcategory

namespace GenuineSmoothRep

/-- The genuine scalar action on the underlying smooth representation. -/
theorem coefficient_action (V : GenuineSmoothRep.{uA, uG, uV} ι ε) (a : A) (v : V.obj) :
    V.obj.representation (ι a) v = (ε.val a : ℂ) • v :=
  V.property a v

theorem property_of_injective {V W : SmoothRep.{0, uG, uV} ℂ G} (f : V ⟶ W)
    (hf : Function.Injective (SmoothRep.hom f)) (hW : genuineSmoothProperty ι ε W) :
    genuineSmoothProperty ι ε V := by
  intro a v
  apply hf
  rw [(SmoothRep.hom f).isIntertwining _ _ (ι a) v, map_smul]
  exact hW a _

theorem property_of_surjective {V W : SmoothRep.{0, uG, uV} ℂ G} (f : V ⟶ W)
    (hf : Function.Surjective (SmoothRep.hom f)) (hV : genuineSmoothProperty ι ε V) :
    genuineSmoothProperty ι ε W := by
  intro a w
  obtain ⟨v, rfl⟩ := hf w
  rw [← (SmoothRep.hom f).isIntertwining _ _ (ι a) v, hV a v, map_smul]

/-- Genuine constituent actions descend along actual smooth subquotients. -/
theorem property_of_subquotient {V W : SmoothRep.{0, uG, uV} ℂ G}
    (hWV : W.IsSubquotient V) (hV : genuineSmoothProperty ι ε V) : genuineSmoothProperty ι ε W := by
  obtain ⟨U, i, p, hi, hp⟩ := SmoothRep.isSubquotient_iff_exists.mp hWV
  exact property_of_surjective ι ε p hp (property_of_injective ι ε i hi hV)

/-- Subgroup restriction with the same coefficient character and the inherited embedding. -/
def restrictSubgroupFunctor (S : Subgroup G) (hS : ∀ a, ι a ∈ S) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict S hS) ε :=
  (genuineSmoothProperty (ι.codRestrict S hS) ε).lift
    ((genuineSmoothProperty ι ε).ι ⋙ SmoothRep.restrictSubgroupFunctor S)
      (fun V a v => V.property a v)

/-- Pullback by an equivalence of the acting groups preserving the coefficient maps. -/
def pullbackFunctor (e : H ≃ₜ* G) (j : A →* H) (he : e.toMonoidHom.comp j = ι) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uH, uV} j ε :=
  (genuineSmoothProperty j ε).lift
    ((genuineSmoothProperty ι ε).ι ⋙ SmoothRep.pullbackFunctor e) (fun V a v => by
      change V.obj.representation ((e.toMonoidHom.comp j) a) v = (ε.val a : ℂ) • v
      rw [he]
      exact V.property a v)

/-- For an order-one coefficient group the scalar condition holds on every smooth object. -/
theorem property_of_subsingleton [Subsingleton A] (V : SmoothRep.{0, uG, uV} ℂ G) :
    genuineSmoothProperty ι ε V := by
  intro a v
  rw [Subsingleton.elim a 1]
  simp

end GenuineSmoothRep
end Coefficients

section Cover

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection_inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (T : TopologicalSpace σ.Extension) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The genuine smooth category of the ambient `GL` cocycle cover with its specified topology. -/
abbrev KPGenuineSmoothRep :=
  letI := T
  GenuineSmoothRep.{uF, uF, uV} (inl σ) ε

/-- The coefficients inside the actual preimage of a standard Levi. -/
def leviCoefficientInclusion (B : BlockShape r) : rootsOfUnity n F →* leviPreimage B σ :=
  (inl σ).codRestrict (leviPreimage B σ) (fun a => by
    change (NormalizedTwoCocycle.Extension.projection σ) (inl σ a) ∈ (B.leviEmbedding F).range
    rw [projection_inl]
    exact Subgroup.one_mem _)

/-- Genuine smooth representations of the full preimage of a standard Levi. -/
abbrev KPGenuineLeviSmoothRep (B : BlockShape r) :=
  letI := T
  GenuineSmoothRep.{uF, uF, uV} (leviCoefficientInclusion σ B) ε

/-- Ambient restriction to the Levi preimage preserves genuine scalar action. -/
def genuineLeviRestriction (B : BlockShape r) :
    KPGenuineSmoothRep.{uV, uF} σ T ε ⥤ KPGenuineLeviSmoothRep.{uV, uF} σ T ε B := by
  letI : TopologicalSpace σ.Extension := T
  exact GenuineSmoothRep.restrictSubgroupFunctor (inl σ) ε (leviPreimage B σ)
    (fun a => (leviCoefficientInclusion σ B a).property)

end Cover
end Langlands.KazhdanPatterson
