import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentHeadProductIrreducibleStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadProductDerivativeSupport
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadTwistedDual
import Langlands.AllFieldBZ.Representation.Classification.MirabolicDerivativeContragredient
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeExactnessProof
import Langlands.Representation.Category.RenardFinitenessProof
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.ExactFunctorIrreducibility
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! Irreducibility of unlinked products of special heads by highest derivatives. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open MirabolicDerivativeContragredient CuspidalProductContragredient

variable {F : LocalFieldPackage} (T : F.TopologicalData)

namespace HeadDerivative

private theorem support_nonempty {n : ℕ} (hn : 0 < n)
    {σ : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear n F.Carrier)}
    {s : Multiset T.CuspidalDatum.{0,0}} (hs : T.IsSupercuspidalSupport σ s) :
    {ρ | ρ ∈ s}.Nonempty := by
  obtain ⟨l, ρ, rfl, h, _⟩ := hs
  cases l with
  | zero => simp at h; omega
  | succ l =>
    refine ⟨ρ 0, ?_⟩
    simp only [Set.mem_ofPred, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨0, rfl⟩

private theorem linked_of_dual_support {n : ℕ} (d : SegmentProductDatum.{0,0} T n)
    (s : Multiset T.CuspidalDatum.{0,0}) (hne : {ρ | ρ ∈ s}.Nonempty)
    (A B : Fin d.length → Option (T.Segment.{0,0}))
    (hA : ∀ i, Segment.IsTerminalTruncation (A i) (d.segments i))
    (hB : ∀ i, Segment.IsTerminalTruncation (B i) (d.segments i).twistedDual)
    (he : {ρ | ρ ∈ s} = ⋃ i, Segment.optionalSupport (A i))
    (he' : {ρ | ρ ∈ s.map dualDatum} = ⋃ i, Segment.optionalSupport (B i)) :
    ∃ i j, (d.segments i).IsLinked (d.segments j) := by
  let C := fun i => (B i).map Segment.twistedDual
  have hC (i) : Segment.IsInitialTruncation (C i) (d.segments i) := by
    simpa only [Segment.twistedDual_twistedDual] using (hB i).twistedDual
  have hU : (⋃ i, Segment.optionalSupport (C i)) =
      (fun ρ : T.CuspidalDatum.{0,0} => ρ.twist 1) '' {ρ | ρ ∈ s} := by
    have hmap : {ρ | ρ ∈ s.map dualDatum} = dualDatum '' {ρ | ρ ∈ s} := by
      ext ρ
      simp [Set.mem_image]
    simp only [C, Segment.optionalSupport_twistedDual, ← Set.image_iUnion, ← he', hmap,
      Set.image_image, dualShift, dualDatum_dualDatum]
  exact segmentTruncationObstruction T d.length d.segments A C hA hC
    (by rw [← he]; exact hU) (by rw [hU]; exact hne.image _)

private theorem quotient_of_nonzero {G : Type} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0,0,0} ℂ G} (hY : Y.IsIrreducible) (q : X ⟶ Y)
    (hq : SmoothRep.hom q ≠ 0) : SmoothRep.IsSubquotient Y X := by
  let f := SmoothRep.hom q
  have hi : Y.representation.IsIrreducible := hY
  have hr : f.range = ⊤ := by
    apply (hi.eq_bot_or_eq_top f.range).resolve_left
    intro h
    apply hq
    ext x
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [h] at hx
    exact hx
  refine SmoothRep.isSubquotient_iff_exists.mpr ⟨X, 𝟙 X, q, Function.injective_id, ?_⟩
  intro y
  have hy : y ∈ f.range := by rw [hr]; trivial
  exact hy

/-- The pairing detects the dual of an irreducible submodule of the highest
 derivative in the same order of the twisted dual product. -/
private theorem paired_support
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    {N : ℕ} (d : SegmentProductDatum.{0,0} T (N + 1))
    (hd : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i))
    (k : ℕ) (hk : 0 < k ∧ k ≤ N + 1) (hlt : k < N + 1) :
    letI := T.topology
    ∀ (ω : SmoothRep.{0,0,0} ℂ (GeneralLinear (N + 1) F.Carrier)),
      SmoothRep.IsSubquotient ω d.induced →
      level T ψ ((generalLinearRestriction T N).obj ω) = k →
    ∀ (σ : SmoothRep.{0,0,0} ℂ (GeneralLinear (N + 1 - k) F.Carrier)),
      σ.IsIrreducible →
    ∀ (i : σ ⟶ (generalLinearDerivative T ψ (N + 1) k hk.2).obj ω),
      Function.Injective (SmoothRep.hom i) →
    ∀ s : Multiset T.CuspidalDatum.{0,0}, T.IsSupercuspidalSupport σ s →
    ∃ B : Fin d.length → Option (T.Segment.{0,0}),
      (∀ j, Segment.IsTerminalTruncation (B j) (d.segments j).twistedDual) ∧
      {ρ | ρ ∈ s.map dualDatum} = ⋃ j, Segment.optionalSupport (B j) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (N + 1)
  let := T.generalLinearTopologicalGroup (N + 1 - k)
  intro ω hOcc hlevel σ hσ i hi s hs
  let W := (generalLinearRestriction T N).obj ω
  let J := generalLinearDerivative T ψ (N + 1) k hk.2
  obtain ⟨β, hβ⟩ := exists_determinant_pairing (T := T) ω (T.shiftedContragr ω)
    (Representation.Equiv.refl _) W (𝟙 W) Function.injective_id
  obtain ⟨q, hq⟩ := exists_derivative_hom_contragredient ψ (T.shiftedContragr ω) W β hβ
    k hk hlevel σ (by
      unfold W
      rw [mirabolicDerivativeOfOrder_restriction ψ N k hk ω]
      exact ⟨hσ, SmoothRep.hom i, hi⟩)
  have ha := (CuspidalSupport.cuspidalEmbedding.{0,0} F T _ σ hσ).1
  have hirr := (SmoothRep.isIrreducible_contragredient_iff
    (compactOpen_cofinal_allFieldBZ F T _) σ ha).mpr hσ
  have hJ := generalLinearDerivativeExactness.{0,0} F T ψ (N + 1) k hk.2
  have hJω := ExactSmoothTransport.map_isSubquotient J hJ (d.twistedDual_subquotient hd ω hOcc)
  have hsub := smoothSubquotientTransitivity ℂ _ _ _ _ (quotient_of_nonzero hirr q hq) hJω
  obtain ⟨t, B, ht, hB, he⟩ := (product T ψ d.length d.twistedDual rfl
    (d.twistedDual_heads hd) k hk.2).2 σ.contragredient hirr hsub
  have ht' := glSupercuspidalSupportUniqueness.{0,0} F T (N + 1 - k) (by omega)
    σ.contragredient hirr t _ ht (isSupercuspidalSupport_contragredient hs)
  rw [ht'] at he
  exact ⟨B, hB, he⟩

/-- Every irreducible constituent has full level. Otherwise the paired supports
would exhibit a linked pair. -/
private theorem full_level
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (N : ℕ) (d : SegmentProductDatum.{0,0} T (N + 1))
    (hd : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i))
    (hu : ∀ i j, ¬ (d.segments i).IsLinked (d.segments j)) :
    letI := T.topology
    ∀ (ω : SmoothRep.{0,0,0} ℂ (GeneralLinear (N + 1) F.Carrier)),
      ω.IsIrreducible → SmoothRep.IsSubquotient ω d.induced →
      Nontrivial ((generalLinearDerivative T ψ (N + 1) (N + 1) le_rfl).obj ω) := by
  let _ := T.topology
  intro ω hω hOcc
  let : ω.representation.IsIrreducible := hω
  let : Nontrivial ω := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (N + 1) F.Carrier))
    ω.representation.asModule
  let R := (generalLinearRestriction T N).obj ω
  let : Nontrivial R := ‹Nontrivial ω›
  let k := level T ψ R
  have hk : 0 < k ∧ k ≤ N + 1 := ⟨LevelCalculus.level_pos T ψ R, level_le T ψ R⟩
  let J := generalLinearDerivative T ψ (N + 1) k hk.2
  have hnonzero : Nontrivial (J.obj ω) := by
    rw [← mirabolicDerivativeOfOrder_restriction ψ N k hk ω]
    exact (hasNonzeroDerivative_iff T ψ hk R).mp
      (LevelCalculus.hasNonzeroDerivative_level T ψ R hk.1.ne')
  let : Nontrivial (J.obj ω) := hnonzero
  have hJ := generalLinearDerivativeExactness.{0,0} F T ψ (N + 1) k hk.2
  have hJω := ExactSmoothTransport.map_isSubquotient J hJ hOcc
  have hcalc := product T ψ d.length d rfl hd k hk.2
  have hlen := SmoothRep.hasFiniteLength_of_isSubquotient hcalc.1 hJω
  obtain ⟨σ, hσ, i, hi⟩ := SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength
    (J.obj ω) ((SmoothRep.renardFiniteLength_iff _).mpr hlen)
  have hσJ : SmoothRep.IsSubquotient σ (J.obj ω) :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨i, hi⟩
  have heq : k = N + 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hk.2 hne
    obtain ⟨s, A, hs, hA, he⟩ := hcalc.2 σ hσ
      (smoothSubquotientTransitivity ℂ _ _ _ _ hσJ hJω)
    obtain ⟨B, hB, he'⟩ := paired_support T ψ d hd k hk hlt ω hOcc rfl σ hσ i hi s hs
    obtain ⟨a, b, hab⟩ := linked_of_dual_support T d s (support_nonempty T (by omega) hs)
      A B hA hB he he'
    exact hu a b hab
  have transport (l : ℕ) (hl : l ≤ N + 1) (e : l = N + 1) :
      Nontrivial ((generalLinearDerivative T ψ (N + 1) l hl).obj ω) →
      Nontrivial ((generalLinearDerivative T ψ (N + 1) (N + 1) le_rfl).obj ω) := by
    subst l
    exact id
  exact transport k hk.2 heq hnonzero

end HeadDerivative

/-- Products of pairwise unlinked special heads are irreducible. -/
theorem unlinkedSegmentHeadProductIrreducible : UnlinkedSegmentHeadProductIrreducibleStatement := by
  intro F T
  let _ := T.topology
  let := T.valuativeRel
  let := T.localField
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier
  intro n hn d hd hu
  let J := generalLinearDerivative.{0,0} T ψ n n le_rfl
  have hlen : d.induced.HasFiniteLength :=
    (HeadDerivative.product T ψ d.length d rfl hd 0 (Nat.zero_le _)).1
  let e := finiteProductTopDerivativeLineEquiv T ψ hn d.shape d.blocks (fun i =>
    (Classical.choice (Module.nonempty_linearEquiv_of_finrank_eq_one
      (HeadDerivative.top_line T ψ (d.segments i) (d.blocks i) (hd i)))).symm)
  refine ExactFunctorIrreducibility.isIrreducible_of_finrank_obj_eq_one J
    (generalLinearDerivativeExactness F T ψ n n le_rfl) d.induced hlen ?_
    (e.finrank_eq.trans (Module.finrank_self ℂ))
  cases n with
  | zero => omega
  | succ N => exact HeadDerivative.full_level T ψ N d hd hu

end Langlands.AllFieldBZ.Classification
