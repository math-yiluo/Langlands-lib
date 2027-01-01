import Langlands.Ngo.Local.LatticeStageDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveReductionProof
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Descent of a finite surjective action map -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme

namespace Langlands.Ngo.Local
namespace LatticeStage

section
variable {S T : Scheme.{u}} (f : T ⟶ S)
local notation "B" => Over.pullback f

private theorem baseSquare {V X : Over S} (a : V ⟶ X) :
    IsPullback (pullback.fst V.hom f) ((B).map a).left a.left (pullback.fst X.hom f) := by
  have h : IsPullback (pullback.fst V.hom f) (((B).map a).left ≫ pullback.snd X.hom f)
      (a.left ≫ X.hom) f := by
    rw [show ((B).map a).left ≫ pullback.snd X.hom f = pullback.snd V.hom f from
      ((B).map a).w, a.w]
    exact IsPullback.of_hasPullback V.hom f
  exact h.of_bot (by simp) (IsPullback.of_hasPullback X.hom f)

private theorem range_map {V X : Over S} (a : V ⟶ X) :
    Set.range ((B).map a).left = (pullback.fst X.hom f) ⁻¹' Set.range a.left := by
  rw [← Scheme.Pullback.range_snd]
  have h := baseSquare f a
  exact Set.Subset.antisymm
    (by rintro _ ⟨x, rfl⟩; exact ⟨h.isoPullback.hom x, by rw [← Scheme.Hom.comp_apply,
      h.isoPullback_hom_snd]⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨h.isoPullback.inv x, by rw [← Scheme.Hom.comp_apply,
      h.isoPullback_inv_snd]⟩)

private theorem liftReduced {Z V W : Over S} (i : Z ⟶ W) [IsClosedImmersion i.left]
    [Surjective i.left] (a : V ⟶ W) [IsReduced V.left] :
    ∃ z : V ⟶ Z, z ≫ i = a := by
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst a.left i.left)
  let z := inv (pullback.fst a.left i.left) ≫ pullback.snd a.left i.left
  have hz : z ≫ i.left = a.left := by
    dsimp only [z]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk z ?_, Over.OverMorphism.ext hz⟩
  rw [← i.w, ← Category.assoc, hz, a.w]

private theorem coverBound {X : Over S} {Y : Over T} [CompactSpace Y.left]
    (π : (B).obj X ⟶ Y) [Etale π.left] [Surjective π.left]
    (N : X.left.affineCover.I₀ → ℕ) :
    ∃ n : ℕ, ∀ y : Y.left, ∃ i, N i ≤ n ∧ ∃ x : ((B).obj X).left,
      (pullback.fst X.hom f) x ∈ Set.range (X.left.affineCover.f i) ∧ π.left x = y := by
  let U (i : X.left.affineCover.I₀) :=
    π.left '' ((pullback.fst X.hom f) ⁻¹' Set.range (X.left.affineCover.f i))
  have ho : ∀ i, IsOpen (U i) := fun i => π.left.isOpenMap _
    ((X.left.affineCover.f i).isOpenEmbedding.isOpen_range.preimage
      (pullback.fst X.hom f).continuous)
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨x, rfl⟩ := π.left.surjective y
    exact Set.mem_iUnion.mpr ⟨_, x, X.left.affineCover.covers ((pullback.fst X.hom f) x), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s.sup N, fun y => ?_⟩
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨i, Finset.le_sup hi, hy⟩

private theorem whiskerSquare {X Z : Over S} (D : Over S) (j : Z ⟶ X) :
    IsPullback (D ◁ j) (snd D Z) (snd D X) j where
  w := whiskerLeft_snd D j
  isLimit' := ⟨PullbackCone.isLimitAux' _ (fun s => by
    refine ⟨lift (s.fst ≫ fst D X) s.snd, ?_, lift_snd _ _, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [PullbackCone.condition]
    · intro m h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst D X) h₁
      · simpa using h₂)⟩

private theorem finiteToQuotient {X Z : Over S} {Y : Over T} [IsSeparated Y.hom]
    (π : (B).obj X ⟶ Y) [Etale π.left] (j : Z ⟶ X) [IsClosedImmersion j.left]
    [IsProper Z.hom] : IsFinite (((B).map j) ≫ π).left := by
  have : IsClosedImmersion ((B).map j).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (baseSquare f j) inferInstance
  have : IsProper ((((B).map j) ≫ π).left ≫ Y.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsProper (pullback.snd Z.hom f))
  have := IsProper.of_comp (((B).map j) ≫ π).left Y.hom
  have := Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale π.left
  have : LocallyQuasiFinite (((B).map j) ≫ π).left :=
    inferInstanceAs (LocallyQuasiFinite (((B).map j).left ≫ π.left))
  exact _root_.AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite _

private theorem descend [Flat f] [Surjective f] [QuasiCompact f] {V X : Over S}
    (a : V ⟶ X) [IsFinite ((B).map a).left] [Surjective ((B).map a).left] :
    IsFinite a.left ∧ Surjective a.left := by
  have h := (baseSquare f a).flip
  have : Surjective (pullback.fst V.hom f ≫ a.left) := by
    rw [← h.w]
    infer_instance
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h ⟨⟨inferInstance, inferInstance⟩,
      inferInstance⟩ inferInstance, Surjective.of_comp (pullback.fst V.hom f) a.left⟩

private theorem actionMap [Flat f] [Surjective f] [QuasiCompact f] {X Z : Over S}
    {Y : Over T} [IsSeparated Y.hom] {D : GroupScheme S} (b : SchemeAction D X)
    (π : (B).obj X ⟶ Y) [Etale π.left]
    (h : IsPullback ((B).map b.hom) ((B).map (snd D.X X)) π π)
    (j : Z ⟶ X) [IsClosedImmersion j.left] [IsProper Z.hom]
    [Surjective (((B).map j) ≫ π).left] :
    IsFinite ((D.X ◁ j) ≫ b.hom).left ∧ Surjective ((D.X ◁ j) ≫ b.hom).left := by
  have sq := ((whiskerSquare D.X j).map (B)).paste_horiz h
  rw [← Functor.map_comp] at sq
  have hs := (sq.map (Over.forget T)).flip
  have := finiteToQuotient f π j
  have : IsFinite ((B).map ((D.X ◁ j) ≫ b.hom)).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) hs
      (inferInstanceAs (IsFinite (((B).map j) ≫ π).left))
  have : Surjective ((B).map ((D.X ◁ j) ≫ b.hom)).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hs
      (inferInstanceAs (Surjective (((B).map j) ≫ π).left))
  exact descend f _

end

section
variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
    {M : IndSchemePresentation F} (R : M.Reduction)

private theorem affineBound {U : Over (Spec k)} (x : U ⟶ R.X)
    [IsAffine U.left] [IsReduced U.left] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Z : Over (Spec k)} (i : Z ⟶ M.X n) (j : Z ⟶ R.X),
      IsClosedImmersion i.left → Surjective i.left →
      (∀ (A : CommAlgCat.{u} k) (z : (algSpec k).obj (op A) ⟶ Z),
        R.points A (z ≫ j) = M.points n A (z ≫ i)) →
      ∃ y : U ⟶ Z, y ≫ j = x := by
  let : U.left.Over (Spec k) := ⟨U.hom⟩
  let A := CommAlgCat.of k Γ(U.left, ⊤)
  let e : U ≅ (algSpec k).obj (op A) := U.left.isoSpec.asOver (Spec k)
  obtain ⟨N, t, ht⟩ := M.exhaustive A (R.points A (e.inv ≫ x))
  refine ⟨N, fun n hn Z i j hi hsi hj => ?_⟩
  have h : ∃ t', M.points n A t' = R.points A (e.inv ≫ x) := by
    clear i j hi hsi hj
    induction hn with
    | refl => exact ⟨t, ht⟩
    | step _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨_, (M.compatible _ A a).trans ha⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨z, hz⟩ := liftReduced i (e.hom ≫ a)
  refine ⟨z, (cancel_epi e.inv).mp ?_⟩
  apply R.injective A
  rw [← Category.assoc, hj, Category.assoc, hz, e.inv_hom_id_assoc, ha]

end

end LatticeStage
open LatticeStage

/-- A finite surjective family of orbit representatives descends to the
ground field by bounding affine charts there. -/
theorem latticeStageDescent : LatticeStageDescentStatement.{u,v} := by
  intro k K _ _ _ F M hp R D b Y _ _ P π hπ hs h
  let f := Spec.algebraMap k K
  have hff : Flat f ∧ Surjective f :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hff.1
  have := hff.2
  have : QuasiCompact f := inferInstanceAs
    (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have := R.reduced
  let C := R.X.left.affineCover
  let U (l : C.I₀) := Over.mk (C.f l ≫ R.X.hom)
  let a (l : C.I₀) : U l ⟶ R.X := Over.homMk (C.f l)
  have ha (l : C.I₀) : IsAffine (U l).left := inferInstanceAs (IsAffine (C.X l))
  have hr (l : C.I₀) : IsReduced (U l).left := isReduced_of_isOpenImmersion (C.f l)
  choose N hN using fun l => affineBound R (a l)
  obtain ⟨n, hn⟩ := coverBound f π N
  obtain ⟨Z, i, j, hz, hpr, hi, hsi, hj, he⟩ :=
    (IndSchemePresentation.projectiveReduction M hp R).2 n
  have := isProper_of_isProjectiveMorphism _ hpr
  have : Surjective (P.map j ≫ π).left := by
    constructor
    intro y
    obtain ⟨l, hl, x, hx, rfl⟩ := hn y
    obtain ⟨z, hz⟩ := hN l n hl i j hi hsi he
    have hx' : x ∈ Set.range (P.map (a l)).left := by
      rw [range_map f]
      exact hx
    rw [← hz, P.map_comp] at hx'
    obtain ⟨t, rfl⟩ := hx'
    exact ⟨(P.map z).left t, rfl⟩
  exact ⟨Z, j, hz, hpr, hj, actionMap f b π h j⟩

end Langlands.Ngo.Local
