import Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoods
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Closed stages and bounded open neighborhoods

This file proves `BoundedNeighborhoodsStatement`. For a presentation of finite
type, the images `stageRange n` of the rational points of the stages are closed
in the final topology, natural transformations carry each of them into some
stage of the target, and a cover by translates of one stage meeting each stage
only finitely often gives bounded open neighborhoods.

The supporting lemmas `exists_stageInclusion`, `stageRange_mono` and
`BoundedNeighborhoods.lift_closed` are stated for reuse. -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F G : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (Q : IndSchemePresentation (k := CommRingCat.of K) G)

/-- For `n ≤ m`, the composite of the transition maps is a closed immersion
`X n ⟶ X m` through which the points maps of the two stages agree on every
affine test. -/
theorem exists_stageInclusion {n m : ℕ} (h : n ≤ m) :
    ∃ j : P.X n ⟶ P.X m, IsClosedImmersion j.left ∧
      ∀ (A : CommAlgCat.{u} K) (p : (algSpec (CommRingCat.of K)).obj (op A) ⟶ P.X n),
        P.points m A (p ≫ j) = P.points n A p := by
  induction h with
  | refl =>
    refine ⟨𝟙 _, ?_, fun A p => by rw [Category.comp_id]⟩
    rw [Over.id_left]
    infer_instance
  | @step m _ ih =>
    obtain ⟨j, hj, he⟩ := ih
    refine ⟨j ≫ P.step m, ?_, ?_⟩
    · have := P.closed m
      rw [Over.comp_left]
      infer_instance
    · intro A p
      rw [← Category.assoc, P.compatible, he]

/-- The images of the rational points of the stages increase with the stage. -/
theorem stageRange_mono : Monotone P.stageRange := by
  intro n m h
  obtain ⟨j, _, he⟩ := P.exists_stageInclusion h
  rintro _ ⟨p, rfl⟩
  exact ⟨p ≫ j, he _ p⟩

namespace BoundedNeighborhoods

/-- A morphism over `S` from a reduced scheme whose image lies in the image of a
closed immersion factors through that immersion. The pullback of the immersion
to the reduced scheme is a surjective closed immersion, hence an isomorphism. -/
theorem lift_closed {S : Scheme.{u}} {X Y Z : Over S} [IsReduced Z.left]
    (i : X ⟶ Y) [IsClosedImmersion i.left] (p : Z ⟶ Y)
    (h : Set.range p.left ⊆ Set.range i.left) : ∃ q : Z ⟶ X, q ≫ i = p := by
  have : Surjective (pullback.fst p.left i.left) := by
    constructor
    intro x
    change x ∈ Set.range (pullback.fst p.left i.left)
    rw [Scheme.Pullback.range_fst]
    exact h ⟨x, rfl⟩
  have : IsIso (pullback.fst p.left i.left) := isIso_of_isClosedImmersion_of_surjective _
  let q := inv (pullback.fst p.left i.left) ≫ pullback.snd p.left i.left
  have hq : q ≫ i.left = p.left := by
    unfold q
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk q ?_, Over.OverMorphism.ext hq⟩
  rw [← Over.w i, ← Category.assoc, hq, Over.w]

/-- Each stage image is closed in the final topology. -/
private theorem closed_stage (n : ℕ) : @IsClosed _ P.geometricTopology (P.stageRange n) := by
  unfold geometricTopology
  apply isClosed_iSup_iff.mpr
  intro m
  apply isClosed_coinduced.mpr
  let _ := TopologicalSpace.induced (P.stageValue m) inferInstance
  rcases le_total m n with h|h
  · have he : P.points m (CommAlgCat.of K K) ⁻¹' P.stageRange n = Set.univ := by
      exact Set.eq_univ_of_forall fun x => P.stageRange_mono h ⟨x, rfl⟩
    rw [he]
    exact isClosed_univ
  obtain ⟨j, hj, he⟩ := P.exists_stageInclusion h
  apply isClosed_induced_iff.mpr
  refine ⟨Set.range j.left, j.left.isClosedMap.isClosed_range, ?_⟩
  ext x
  constructor
  · intro hx
    have hr : Set.range x.left ⊆ Set.range j.left := by
      rintro _ ⟨a, rfl⟩
      rw [show a = IsLocalRing.closedPoint K from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
      exact hx
    have : IsReduced ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
    obtain ⟨q, rfl⟩ := lift_closed j x hr
    exact ⟨q, (he _ q).symm⟩
  · rintro ⟨q, hq⟩
    have eq := P.injective m _ ((he _ q).trans hq)
    rw [← eq]
    exact ⟨P.stageValue n q, rfl⟩

/-- Every point of a scheme over `Spec k` lies in an affine open chart, the
spectrum of a `k`-algebra. -/
private theorem affine_neighborhood {k : CommRingCat.{u}} (X : Over (Spec k)) (x : X.left) :
    ∃ (A : CommAlgCat.{u} k) (j : (algSpec k).obj (op A) ⟶ X),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left := by
  obtain ⟨i, y, rfl⟩ := X.left.affineCover.exists_eq x
  let f := X.left.affineCover.f i
  let U : Over (Spec k) := Over.mk (f ≫ X.hom)
  have h : (algSpec k).essImage U := essImage_algSpec.mpr (by
    change IsAffine (X.left.affineCover.X i)
    infer_instance)
  let e : (algSpec k).obj (op h.witness.unop) ≅ U := h.getIso
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨h.witness.unop, e.hom ≫ Over.homMk f rfl, ?_, ?_⟩
  · change IsOpenImmersion (e.hom.left ≫ f)
    infer_instance
  · refine ⟨e.inv.left y, ?_⟩
    change (e.inv.left ≫ e.hom.left ≫ f) y = f y
    rw [← Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.id_comp]

/-- A rational point whose image lies in an open subscheme factors through it. -/
private theorem lift_ground_point {X Y : Over (Spec (CommRingCat.of K))}
    (j : Y ⟶ X) [IsOpenImmersion j.left]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ X)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range j.left) :
    ∃ y : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y, y ≫ j = x := by
  have hr : Set.range x.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    rw [show p = IsLocalRing.closedPoint K from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact hx
  let y := IsOpenImmersion.lift j.left x.left hr
  have hy : y ≫ j.left = x.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy⟩
  rw [← Over.w j, ← Category.assoc, hy, Over.w]

/-- For stages of finite type, a natural transformation carries each stage image
into a stage image of the target. -/
private theorem bounded_image (hP : P.FiniteType) (α : F ⟶ G) (n : ℕ) :
    ∃ m, α.app (CommAlgCat.of K K) '' P.stageRange n ⊆ Q.stageRange m := by
  classical
  have : QuasiCompact (P.X n).hom := (hP n).2
  have : CompactSpace (P.X n).left := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom
  choose A j hj hcov using affine_neighborhood (P.X n)
  choose m z hz using fun x => Q.exhaustive (A x) (α.app (A x) (P.points n (A x) (j x)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (j x).left)
    (fun x => (j x).left.isOpenEmbedding.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hcov x⟩)
  refine ⟨t.sup m, ?_⟩
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (P.stageValue n p)))
  apply Q.stageRange_mono (Finset.le_sup (f := m) hxt)
  obtain ⟨q, rfl⟩ := lift_ground_point (j x) p hx
  let f : A x ⟶ CommAlgCat.of K K := (algSpec.fullyFaithful.preimage q).unop
  have ef : (algSpec (CommRingCat.of K)).map f.op = q := algSpec.fullyFaithful.map_preimage q
  refine ⟨q ≫ z x, ?_⟩
  rw [← ef, ← P.natural, α.naturality_apply, ← hz, Q.natural]

/-- If each stage image meets only finitely many members of a family of closed
sets, every union of members is closed. -/
private theorem closed_union {ι : Type w} (T : ι → Set (F.obj (CommAlgCat.of K K)))
    (hc : ∀ i, @IsClosed _ P.geometricTopology (T i))
    (hf : ∀ n, {i | (P.stageRange n ∩ T i).Nonempty}.Finite) (J : Set ι) :
    @IsClosed _ P.geometricTopology (⋃ i ∈ J, T i) := by
  let _ := P.geometricTopology
  apply isClosed_iSup_iff.mpr
  intro m
  let I := {i | (P.stageRange m ∩ T i).Nonempty}
  have h : IsClosed (⋃ i ∈ I ∩ J, T i) :=
    ((hf m).inter_of_left J).isClosed_biUnion fun i _ => hc i
  apply isClosed_coinduced.mpr
  have he : P.points m (CommAlgCat.of K K) ⁻¹' (⋃ i ∈ J, T i) =
      P.points m (CommAlgCat.of K K) ⁻¹' (⋃ i ∈ I ∩ J, T i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, ⟨⟨_, ⟨x, rfl⟩, hx⟩, hi⟩, hx⟩,
      fun ⟨i, hi, hx⟩ => ⟨i, hi.2, hx⟩⟩
  rw [he]
  exact isClosed_coinduced.mp (isClosed_iSup_iff.mp h m)

/-- A natural automorphism carries each stage image to a closed set. -/
private theorem translate_closed (τ : F ≅ F) (d : ℕ) :
    @IsClosed _ P.geometricTopology (τ.hom.app (CommAlgCat.of K K) '' P.stageRange d) := by
  let _ := P.geometricTopology
  let e : F.obj (CommAlgCat.of K K) ≃ₜ F.obj (CommAlgCat.of K K) :=
    { toEquiv := (τ.app (CommAlgCat.of K K)).toEquiv
      continuous_toFun := (geometricContinuity P).1 P τ.hom
      continuous_invFun := (geometricContinuity P).1 P τ.inv }
  exact e.isClosedMap _ (closed_stage P d)

end BoundedNeighborhoods

open BoundedNeighborhoods

/-- The complement of the translates missing a stage is a bounded open neighborhood. -/
theorem boundedNeighborhoods : BoundedNeighborhoodsStatement.{u,v,w} := by
  intro K _ _ F P hP
  let _ := P.geometricTopology
  refine ⟨closed_stage P, fun Q α => bounded_image P Q hP α, ?_⟩
  intro ι τ d h n
  let T := fun i => (τ i).hom.app (CommAlgCat.of K K) '' P.stageRange d
  let I := {i | (P.stageRange n ∩ T i).Nonempty}
  have hf : I.Finite := h.2 n
  have hc := closed_union P T (fun i => translate_closed P (τ i) d) h.2 Iᶜ
  choose m hm using fun i => bounded_image P P hP (τ i).hom d
  obtain ⟨b, hb⟩ := (hf.image m).bddAbove
  refine ⟨_, b, hc.isOpen_compl, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact hi ⟨x, hx, hxi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := h.1 x
    have hi' : i ∈ I := by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨i, hn, hi⟩)
    exact P.stageRange_mono (hb ⟨i, hi', rfl⟩) (hm i hi)

end Langlands.IndSchemePresentation
