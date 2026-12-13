import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Weil.Representation.IsomorphismInvarianceProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetProof
import Langlands.Covering.KazhdanPatterson.KPBorelJacquetCriterion
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Covering.KazhdanPatterson.CoverTwoBlockLengthTwo

/-! # Proper factors of genuine principal series in rank two -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General.RepresentedParabolic

attribute [local instance] trivialCoefficientAction

/-- Every nonzero proper invariant subspace and its complementary quotient are simple. -/
def HasSimpleProperFactors {G : Type} [Group G] [TopologicalSpace G]
    (V : SmoothRep.{0,0,0} ℂ G) : Prop :=
  ∀ S : Subrepresentation V.representation, S ≠ ⊥ → S ≠ ⊤ →
    (V.subrepresentation S).IsIrreducible ∧ (V.quotient S).IsIrreducible

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)

/-- The order of the Weyl group counts the simple Borel Jacquet factors. -/
theorem KPPrincipalSeriesCharacter.rankTwo_jacquet_length :
    letI := D.topology
    repLength ((kpNormalizedJacquet σ D hn ε (singletons 2)).obj (P.principalSeries hn)).obj.representation
      = 2 := by
  let := D.topology
  choose g hg using fun w => projection_surjective σ (GeneralLinear.permutation 2 F w)
  obtain ⟨m, e, C, hC, _⟩ := (kpPrincipalBorelJacquet F 2 n σ D hn ε P g hg).1
  have hm : m = 2 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  exact (repLength_eq_of_hasSimpleFactors C hC).trans (by rw [hm]; rfl)

/-- No proper nonzero subobject of a rank-two genuine principal series can have
more than one simple factor, and the same holds for the quotient. -/
theorem KPPrincipalSeriesCharacter.rankTwo_simple_proper_factors :
    letI := D.topology
    HasSimpleProperFactors (P.principalSeries hn).obj := by
  let := D.topology
  let J := kpNormalizedJacquetSmoothFunctor.{0,0} σ D hn (singletons 2)
  let V := (P.principalSeries hn).obj
  have hdet (X : SmoothRep.{0,0,0} ℂ σ.Extension) (hi : X.IsIrreducible)
      (hs : X.IsSubquotient V) : Nontrivial (J.obj X) := by
    let Y : KPGenuineSmoothRep.{0,0} σ D.topology ε :=
      ⟨X, GenuineSmoothRep.property_of_subquotient _ ε hs (P.principalSeries hn).property⟩
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    have : X.representation.IsIrreducible := hi
    have : Nontrivial X := CuspidalSupport.nontrivial_of_isIrreducible X.representation
    exact not_subsingleton X (subsingleton_of_torusInduction_subquotient σ D hn ε (kpRootShape_empty 2)
      P.torusRepresentation Y hs h)
  apply isIrreducible_subrepresentation_quotient_of_dependentFamilyLength_le_two
    (H := fun _ : Unit => (kpParabolicTriple σ D hn (singletons 2)).M) (J := fun _ => J)
    (fun _ => kpNormalizedJacquetSmoothFunctor_exact σ D hn (singletons 2)) V
    (fun X hi hs => ⟨(), hdet X hi hs⟩)
  rw [dependentFamilyLength, Fintype.sum_unique]
  exact (P.rankTwo_jacquet_length hn).le

open Classification (IsIrreducibleHead IsIrreducibleSocle)

/-- In a reducible object with simple proper factors and a unique irreducible head,
the kernel of any projection onto that head is its irreducible socle. -/
theorem HasSimpleProperFactors.socle_ker {G : Type} [Group G] [TopologicalSpace G]
    {V W : SmoothRep.{0,0,0} ℂ G} (h : HasSimpleProperFactors V) (hr : ¬ V.IsIrreducible)
    (hw : IsIrreducibleHead V.representation W.representation)
    (q : V.representation.IntertwiningMap W.representation) (hq : Function.Surjective q) :
    IsIrreducibleSocle V.representation (V.subrepresentation q.ker).representation := by
  obtain ⟨hi, p, hp, hu⟩ := hw
  have h₀ : q.ker ≠ ⊥ := by
    intro he
    have hj : Function.Injective q := LinearMap.ker_eq_bot.mp
      (show q.toLinearMap.ker = ⊥ from congrArg Subrepresentation.toSubmodule he)
    exact hr ((Weil.IsomorphismInvariance.irreducible_iff (q.ofBijective ⟨hj, hq⟩)).mpr hi)
  have h₁ : q.ker ≠ ⊤ := by
    intro he
    have : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible W.representation
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨v, rfl⟩ := hq w
    apply hw
    change v ∈ q.ker
    rw [he]
    exact Submodule.mem_top
  refine ⟨(h _ h₀ h₁).1, SmoothRep.hom (V.subtype q.ker), V.subtype_injective q.ker, ?_⟩
  intro U _ _ π hiπ j hj
  have hj₀ : j.range ≠ ⊥ := by
    intro he
    have : Nontrivial U := CuspidalSupport.nontrivial_of_isIrreducible π
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    apply hu
    apply hj
    rw [map_zero]
    have hmem : j u ∈ j.range := ⟨u, rfl⟩
    rw [he] at hmem
    exact hmem
  have hj₁ : j.range ≠ ⊤ := by
    intro he
    have hs : Function.Surjective j := LinearMap.range_eq_top.mp
      (show j.toLinearMap.range = ⊤ from congrArg Subrepresentation.toSubmodule he)
    exact hr ((Weil.IsomorphismInvariance.irreducible_iff (j.ofBijective ⟨hj, hs⟩)).mp hiπ)
  let t := SmoothRep.hom (V.mkQ j.range)
  have he : t.toLinearMap.ker = q.toLinearMap.ker :=
    (hu _ _ (h _ hj₀ hj₁).2 t (V.mkQ_surjective j.range)).trans (hu _ _ hi q hq).symm
  ext v
  change v ∈ j.range ↔ ∃ x : q.ker, x.val = v
  rw [← show t v = 0 ↔ v ∈ j.range from Submodule.Quotient.mk_eq_zero _]
  change v ∈ t.toLinearMap.ker ↔ _
  rw [he]
  exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

end Langlands.KazhdanPatterson
