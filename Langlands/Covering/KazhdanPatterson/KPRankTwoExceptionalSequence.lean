import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalSocle
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalLength

/-! # The short exact sequence of genuine exceptional principal series in rank two -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (IsIrreducibleSocle)
open _root_.CategoryTheory

attribute [local instance] trivialCoefficientAction

/-- The irreducible socle in the first order is the kernel of the quotient onto the
irreducible socle in the reverse order. -/
def IsRankTwoExceptionalSequence {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)} {D : LocalSplitData (projection σ)}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} (P Q : KPPrincipalSeriesCharacter σ D ε)
    (S L : KPGenuineSmoothRep.{0,0} σ D.topology ε) : Prop :=
  letI := D.topology
  let V := (P.principalSeries hn).obj
  IsRankTwoExceptionalSocle hn P Q L ∧ IsIrreducibleSocle V.representation S.obj.representation ∧
  ∃ (j : S.obj.representation.IntertwiningMap V.representation)
    (q : V.representation.IntertwiningMap L.obj.representation),
    Function.Injective j ∧ Function.Surjective q ∧ Function.Exact j q

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P Q : KPPrincipalSeriesCharacter σ D ε} {hn : (n : F) ≠ 0}
  {L : KPGenuineSmoothRep.{0,0} σ D.topology ε}

namespace IsRankTwoExceptionalSocle

/-- The head has simple Borel Jacquet module, whereas the principal series has
Borel Jacquet length two. Therefore the projection cannot be an equivalence. -/
theorem not_irreducible (hL : IsRankTwoExceptionalSocle hn P Q L) :
    letI := D.topology
    ¬ (P.principalSeries hn).obj.IsIrreducible := by
  let := D.topology
  intro hi
  let V := (P.principalSeries hn).obj
  have : V.representation.IsIrreducible := hi
  obtain ⟨hiL, q, hq, _⟩ := hL.2.1
  have hinj : Function.Injective q := by
    apply (Representation.IsIrreducible.injective_or_eq_zero q).resolve_right
    intro he
    have : Nontrivial L.obj := CuspidalSupport.nontrivial_of_isIrreducible L.obj.representation
    obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
    obtain ⟨x, hx⟩ := hq v
    rw [he] at hx
    exact hv hx.symm
  let e : V ≅ L.obj := SmoothRep.mkIso (q.ofBijective ⟨hinj, hq⟩)
  obtain ⟨eJ⟩ := hL.2.2
  let J := kpNormalizedJacquetSmoothFunctor.{0,0} σ D hn (singletons 2)
  let i : J.obj V ≅ Q.torusRepresentation.obj := J.mapIso e ≪≫ (ObjectProperty.ι _).mapIso eJ
  have hs : (J.obj V).representation.IsIrreducible :=
    (Weil.IsomorphismInvariance.irreducible_iff (SmoothRep.equivOfIso i)).mpr
      (Q.isIrreducible_torusRepresentation hn)
  have he : (2 : ℕ∞) = 1 := (P.rankTwo_jacquet_length hn).symm.trans (repLength_eq_one_iff.mpr hs)
  norm_num at he

/-- The kernel of a head projection gives the other irreducible socle and a short
exact sequence with genuine end terms. -/
theorem exists_sequence (hL : IsRankTwoExceptionalSocle hn P Q L) :
    ∃ S, IsRankTwoExceptionalSequence hn P Q S L := by
  let := D.topology
  let V := (P.principalSeries hn).obj
  obtain ⟨q, hq, _⟩ := hL.2.1.2
  let S : KPGenuineSmoothRep.{0,0} σ D.topology ε :=
    ⟨V.subrepresentation q.ker, GenuineSmoothRep.property_of_injective (inl σ) ε (V.subtype q.ker)
      (V.subtype_injective q.ker) (P.principalSeries hn).property⟩
  have hS := (P.rankTwo_simple_proper_factors hn).socle_ker hL.not_irreducible hL.2.1 q hq
  refine ⟨S, hL, hS, SmoothRep.hom (V.subtype q.ker), q, V.subtype_injective q.ker, hq, ?_⟩
  intro v
  exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

end IsRankTwoExceptionalSocle
end Langlands.KazhdanPatterson
