import Langlands.Covering.KazhdanPatterson.KPCentralTraceDecay
import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Representation.Aubert.FiniteProductGrothendieck
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Character detection for sums of genuine subquotients -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands SmoothRep Aubert.FiniteProduct

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

set_option maxHeartbeats 800000 in
/-- The actual smooth product of finitely many admissible finite-length
representations is admissible and its character is the sum of the characters. -/
theorem kpFiniteProductDistribution (I : Type) [Fintype I]
    (A : I → FiniteLengthObject.{0, 0, 0} ℂ G) (ha : ∀ i, (A i).val.IsAdmissible) :
    ∃ hp : (object A).val.IsAdmissible,
      Character.distribution μ (object A).val.representation hp =
        ∑ i, Character.distribution μ (A i).val.representation (ha i) := by
  classical
  revert A
  refine Fintype.induction_empty_option (P := fun J _ =>
    ∀ (B : J → FiniteLengthObject.{0, 0, 0} ℂ G) (hb : ∀ j, (B j).val.IsAdmissible),
      ∃ hp : (object B).val.IsAdmissible,
        Character.distribution μ (object B).val.representation hp =
          ∑ j, Character.distribution μ (B j).val.representation (hb j)) ?_ ?_ ?_ I
  · intro J K _ e ih B hb
    let : Fintype J := Fintype.ofEquiv K e.symm
    obtain ⟨hp, he⟩ := ih (fun j => B (e j)) (fun j => hb (e j))
    have hp' := (isAdmissible_iff_of_equiv (reindex e B)).mpr hp
    refine ⟨hp', (Character.distribution_eq_of_equiv μ hp' hp (reindex e B)).trans (he.trans ?_)⟩
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro B hb
    have : Subsingleton (object B).val := ⟨fun x y => funext fun j => PEmpty.elim j⟩
    have hp : (object B).val.IsAdmissible := ⟨(object B).val.isSmooth, fun _ => inferInstance⟩
    refine ⟨hp, (Character.distribution_eq_zero_of_subsingleton μ _ hp).trans ?_⟩
    simp
  · intro J _ ih B hb
    obtain ⟨hp, he⟩ := ih (fun j => B (some j)) (fun j => hb (some j))
    have hs := option_shortExact B
    have hq : (object B).val.IsAdmissible := (isAdmissible_iff_of_shortExact
      Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal
      (optionIn B) (optionOut B) hs.1 hs.2.1 hs.2.2 (object B).val.isSmooth).mpr ⟨hb none, hp⟩
    refine ⟨hq, (Character.distribution_eq_add_of_isShortExact μ (B none).val (object B).val
      (object (fun j => B (some j))).val (hb none) hq hp _ _ hs).trans ?_⟩
    rw [he, Fintype.sum_option]

/-- Detection on nonzero genuine finite-length objects implies detection
of nonempty sums of irreducible subquotient characters. -/
theorem kpGenuineSumDetection {C : Type} [CommGroup C] (c : C →* G)
    (ε : FaithfulCoefficientCharacter C) (S : Set G)
    (h : ∀ V : GenuineSmoothRep.{0, 0, 0} c ε, V.obj.HasFiniteLength → Nontrivial V.obj →
      ∃ (x : G), x ∈ S ∧ ∃ (b : ℂ), b ≠ 0 ∧ ∃ ha : V.obj.IsAdmissible,
        HasLocalValue μ (Character.distribution μ V.obj.representation ha) x b)
    {ι : Type} (J : ι → GenuineSmoothRep.{0, 0, 0} c ε) :
    DetectsSubquotientSums μ S (fun j => (J j).obj) := by
  classical
  intro I A ha hi hsub s hs
  let B : s → FiniteLengthObject.{0, 0, 0} ℂ G := fun j =>
    ⟨A j.val, hasFiniteLength_of_isIrreducible (hi j.val)⟩
  have hg (j : s) : genuineSmoothProperty c ε (B j).val := by
    obtain ⟨l, hl⟩ := hsub j.val
    exact GenuineSmoothRep.property_of_subquotient c ε hl (J l).property
  let V : GenuineSmoothRep.{0, 0, 0} c ε :=
    ⟨(object B).val, fun a v => funext fun j => hg j a (v j)⟩
  have hnt : Nontrivial V.obj := by
    obtain ⟨j₀⟩ := hs.to_subtype
    have : ∀ j : s, Nontrivial (B j).val := by
      intro j
      have : IsSimpleModule (MonoidAlgebra ℂ G) (B j).val.representation.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule _).mp (hi j.val)
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (B j).val.representation.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : (B j₀).val)
    let t : ∀ j, (B j).val := Pi.single j₀ v
    refine ⟨⟨t, 0, fun he => hv ?_⟩⟩
    have he' : t j₀ = 0 := congrFun he j₀
    simpa [t] using he'
  obtain ⟨x, hx, b, hb, hv, hd⟩ := h V (object B).property hnt
  obtain ⟨hp, he⟩ := kpFiniteProductDistribution μ _ B fun j => ha j.val
  refine ⟨x, hx, b, hb, ?_⟩
  have he' : Character.distribution μ V.obj.representation hv =
      ∑ i ∈ s, Character.distribution μ (A i).representation (ha i) :=
    he.trans (Finset.sum_attach s (fun i => Character.distribution μ (A i).representation (ha i)))
  rwa [← he']

def KPGenuineSumDetectionStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (C : Type) [CommGroup C] (c : C →* G) (ε : FaithfulCoefficientCharacter C) (S : Set G),
    (∀ V : GenuineSmoothRep.{0, 0, 0} c ε, V.obj.HasFiniteLength → Nontrivial V.obj →
      ∃ x ∈ S, ∃ (b : ℂ), b ≠ 0 ∧ ∃ ha : V.obj.IsAdmissible,
        HasLocalValue μ (Character.distribution μ V.obj.representation ha) x b) →
    ∀ (ι : Type) (J : ι → GenuineSmoothRep.{0, 0, 0} c ε),
      DetectsSubquotientSums μ S (fun j => (J j).obj)

theorem kpGenuineSumDetection_proof : KPGenuineSumDetectionStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ C _ c ε S h ι
  exact kpGenuineSumDetection μ c ε S h

end Langlands.KazhdanPatterson
