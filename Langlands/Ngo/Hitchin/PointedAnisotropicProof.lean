import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.Topology.FrontierStratificationProof
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Descent from the pointed anisotropic opens

The geometric argument for `PointedAnisotropicStatement` uses the regular locus
in the full family to produce a cover by fixed marks, as needed for the
anisotropic locus in Ngô §§5.4.7 and 6.1.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Topology (FrontierStratification)

universe u v w

namespace Langlands.Ngo.Hitchin

/-- Base change along a map landing in the open of étaleness. -/
private theorem etaleOfRange {P T A C : Scheme.{u}} {t : P ⟶ T} {p : P ⟶ A}
    {π : T ⟶ C} {e : A ⟶ C} (h : IsPullback t p π e) (U : C.Opens)
    [Etale (π ∣_ U)] (he : Set.range e ⊆ U) : Etale p := by
  rw [← Scheme.Opens.range_ι] at he
  let e' := IsOpenImmersion.lift U.ι e he
  have he' : e' ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have hU := isPullback_morphismRestrict π U
  have hw : (p ≫ e') ≫ U.ι = t ≫ π := by rw [Category.assoc, he', h.w]
  have h' := IsPullback.of_right (v₁₁ := p) (h₂₁ := e') (by
    rw [hU.lift_snd, he']
    exact h) (hU.lift_fst _ _ hw) hU.flip
  exact MorphismProperty.of_isPullback h' inferInstance

/-- No action or finiteness condition is needed for these two properties. -/
private theorem pointedProjection {B : Scheme.{u}} (X : Over B) [Smooth X.hom]
    {A : Over B} {T C : Over X.left} (π : T ⟶ C) [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C A) (x : A ⟶ X) :
    Etale (forgetToRegular X rs a π x) ∧ Surjective (pointedBase X rs a π x).hom := by
  have h := pointed_toral_isPullback X rs a π x
  have : Etale (pointedBase X rs a π x).hom := by
    apply etaleOfRange h rs
    rintro _ ⟨s, rfl⟩
    exact s.property
  exact ⟨by unfold forgetToRegular; infer_instance,
    MorphismProperty.of_isPullback h inferInstance⟩

/-- A closed point of the family is on the graph of a fixed rational mark. -/
private theorem closedPointOnMark {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom]
    (y : (family X A).left) (hy : IsClosed {y}) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      mark X (fixedMark X x A) (projection X A y) = y := by
  let f := projection X A ≫ A.hom
  let q := pointOfClosedPoint f y hy
  have hq : q ≫ projection X A ≫ A.hom = 𝟙 _ := pointOfClosedPoint_comp f y hy
  let x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (q ≫ pullback.snd A.hom X.hom) (by
      rw [Category.assoc, ← pullback.condition]; exact hq)
  have h : (q ≫ projection X A) ≫ mark X (fixedMark X x A) = q := by
    apply pullback.hom_ext
    · rw [Category.assoc, mark_projection, Category.comp_id]
    · rw [Category.assoc, mark, pullback.lift_snd]
      change (q ≫ projection X A) ≫ A.hom ≫ x.left = x.left
      rw [← Category.assoc, Category.assoc q (projection X A) A.hom, hq, Category.id_comp]
  refine ⟨x, ?_⟩
  let c : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hqy : q c = y := pointOfClosedPoint_apply f y hy c
  rw [← hqy]
  exact congrArg (fun g : Spec (CommRingCat.of k) ⟶ (family X A).left => g c) h

/-- Missing all marks would define a nonempty locally closed part of the family
on which a closed point furnishes a mark. -/
private theorem existsRegularMark {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    {A : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType A.hom]
    {C : Over X.left} (rs : C.left.Opens) (a : Parameter X C A)
    (s : A.left) (hs : s ∈ genericallyRegular X rs a) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, s ∈ regularAt X rs a (fixedMark X x A) := by
  let V := ⋃ x, (regularAt X rs a (fixedMark X x A) : Set A.left)
  have hV : IsOpen V := isOpen_iUnion fun x => (regularAt X rs a (fixedMark X x A)).isOpen
  suffices s ∈ V from Set.mem_iUnion.mp this
  by_contra h
  obtain ⟨y, hy, rfl⟩ := (mem_genericallyRegular X rs a s).mp hs
  have : JacobsonSpace (family X A).left :=
    LocallyOfFiniteType.jacobsonSpace (projection X A ≫ A.hom)
  obtain ⟨z, ⟨hz, hmiss⟩, hclosed⟩ := nonempty_inter_closedPoints
    (Z := (regularOpen X rs a : Set (family X A).left) ∩ (projection X A) ⁻¹' Vᶜ)
    ⟨y, hy, h⟩ ((regularOpen X rs a).isOpen.isLocallyClosed.inter
      (hV.isClosed_compl.preimage (projection X A).continuous).isLocallyClosed)
  obtain ⟨x, hx⟩ := closedPointOnMark X A z hclosed
  apply hmiss
  refine Set.mem_iUnion.mpr ⟨x, ?_⟩
  change mark X (fixedMark X x A) (projection X A z) ∈ regularOpen X rs a
  rwa [hx]

private theorem memRangeOfRegularAt {B : Scheme.{u}} (X : Over B) [Smooth X.hom]
    {A : Over B} {T C : Over X.left} (π : T ⟶ C) [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C A) (x : A ⟶ X)
    (s : (genericallyRegular X rs a).toScheme)
    (hs : (genericallyRegular X rs a).ι s ∈ regularAt X rs a x) :
    s ∈ Set.range (forgetToRegular X rs a π x) := by
  have := (pointedProjection X π rs a x).2
  obtain ⟨z, hz⟩ := (pointedBase X rs a π x).hom.surjective ⟨_, hs⟩
  refine ⟨z, (genericallyRegular X rs a).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, forgetToRegular, Category.assoc, Scheme.homOfLE_ι,
    Scheme.Hom.comp_apply, hz]
  rfl

/-- The inverse image of a selected stratum is nonempty because the whole
stratum is retained. The open embedding also commutes with taking closures. -/
private theorem restrictStrata {Y : Scheme.{u}} (S : FrontierStratification Y)
    (I : Set S.Index) (U : Y.Opens) (h : ∀ y : Y, y ∈ U ↔ S.label y ∈ I) :
    RestrictsToIndices S I U := by
  let l : U.toScheme → I := fun y => ⟨S.label (U.ι y), (h _).mp y.property⟩
  have fibre (i : I) : {y | l y = i} = U.ι ⁻¹' {y | S.label y = i.val} := by
    ext y
    exact Subtype.ext_iff
  refine ⟨h, { Index := I
               label := l
               irreducible := ?_
               locallyClosed := ?_
               frontier := ?_ }, OrderIso.refl I, fun _ => rfl⟩
  · intro i
    rw [fibre]
    apply (S.irreducible i.val).preimage U.ι.isOpenEmbedding
    rw [Scheme.Opens.range_ι]
    obtain ⟨y, hy⟩ := (S.irreducible i.val).nonempty
    refine ⟨y, hy, (h y).mpr ?_⟩
    rw [show S.label y = i.val from hy]
    exact i.property
  · intro i
    rw [fibre]
    exact (S.locallyClosed i.val).preimage U.ι.continuous
  · intro i
    rw [fibre, ← U.ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      U.ι.continuous, S.frontier]
    rfl

/-- The complement of the vanishing locus is a lower union of strata. -/
private theorem isOpenVanishing {Y : Scheme.{u}} (S : FrontierStratification Y)
    {G : Type v} [Group G] (V : Type w) [Zero V] [MulAction G V]
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F) :
    IsOpen {y | VanishingInvariants V (F (S.label y))} := by
  apply isClosed_compl_iff.mp
  apply (S.isClosed_preimage_iff {i | ¬ VanishingInvariants V (F i)}).mpr
  intro i j hji hi hj
  apply hi
  intro v hv
  exact hj v fun g hg => hv g ((hF hji).2 hg)

/-- Test any scheme point over an algebraic closure of its residue field. -/
private theorem geometricTest {Y : Scheme.{u}} (P : Y → Prop)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ Y),
      P (z (IsLocalRing.closedPoint K))) (y : Y) : P y := by
  let K := AlgebraicClosure (Y.residueField y)
  let z := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫
    Y.fromSpecResidueField y
  have hz : z (IsLocalRing.closedPoint K) = y := Scheme.fromSpecResidueField_apply y _
  exact hz ▸ h K z

/-- Descend openness along a jointly surjective family of étale morphisms,
then along an integral surjection. -/
private theorem descendOpen {Y D : Scheme.{u}} {ι : Type*} {P : ι → Scheme.{u}}
    (p : ∀ i, P i ⟶ Y) (het : ∀ i, Etale (p i))
    (hcov : ∀ y : Y, ∃ i, y ∈ Set.range (p i)) (r : Y ⟶ D) [IsIntegralHom r]
    [Surjective r] (L : Set D) (ho : ∀ i, IsOpen (p i ⁻¹' (r ⁻¹' L))) : IsOpen L := by
  have hopen : IsOpen (r ⁻¹' L) := by
    have he : r ⁻¹' L = ⋃ i, p i '' (p i ⁻¹' (r ⁻¹' L)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, z, rfl⟩ := hcov y
        exact Set.mem_iUnion.mpr ⟨i, z, hy, rfl⟩
      · intro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact Set.image_preimage_subset _ _ hi
    rw [he]
    apply isOpen_iUnion
    intro i
    have := het i
    exact (p i).isOpenMap _ (ho i)
  apply isClosed_compl_iff.mp
  rw [← Set.image_preimage_eq Lᶜ r.surjective]
  exact r.isClosedMap _ hopen.isClosed_compl

/-- The pointed étale cover, descent of the anisotropic open, and the induced
frontier stratifications on the pointed inverse images. -/
theorem pointedAnisotropic : PointedAnisotropicStatement.{u, v, w} := by
  intro k _ _ X _ A _ T C π _ rs _ a Mark P p
  have het : ∀ x : Mark, Etale (p x) := fun x =>
    (pointedProjection X π rs a (fixedMark X x A)).1
  have hcov : ∀ y : (regularBase X rs a).left, ∃ x : Mark, y ∈ Set.range (p x) := by
    intro y
    obtain ⟨x, hx⟩ := existsRegularMark X rs a ((genericallyRegular X rs a).ι y) y.property
    exact ⟨x, memRangeOfRegularAt X π rs a (fixedMark X x A) y hx⟩
  refine ⟨het, hcov, ?_⟩
  intro D r _ _ L G _ V _ _ S F hF htest
  have hmem (x : Mark) (z : P x) :
      r (p x z) ∈ L ↔ VanishingInvariants V (F x ((S x).label z)) :=
    geometricTest (Y := P x)
      (fun y => r (p x y) ∈ L ↔ VanishingInvariants V (F x ((S x).label y)))
      (fun K _ _ q => htest x K q) z
  have hopen : IsOpen L := by
    apply descendOpen (Y := (regularBase X rs a).left) (P := P) p het hcov r L
    intro x
    have he : p x ⁻¹' (r ⁻¹' L) = {z | VanishingInvariants V (F x ((S x).label z))} :=
      Set.ext (hmem x)
    exact (congrArg IsOpen he).mpr (isOpenVanishing (S x) V (F x) (hF x))
  exact ⟨⟨L, hopen⟩, rfl, fun x => restrictStrata (S x) _ _ (hmem x)⟩

end Langlands.Ngo.Hitchin
