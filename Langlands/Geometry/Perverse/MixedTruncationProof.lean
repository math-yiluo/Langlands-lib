import Langlands.Geometry.Perverse.MixedTruncation
import Langlands.Geometry.Perverse.ArithmeticMixedProof
import Langlands.Geometry.Perverse.OrdinaryMixedProof
import Langlands.Geometry.Perverse.PerverseExtensionsProof
import Langlands.Geometry.Perverse.GeometricBoundsProof
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.OpenRestrictionProof
import Langlands.Geometry.Perverse.GenericLissityProof
import Langlands.Geometry.Perverse.LisseSupportBoundProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof

/-! # Mixedness under perverse truncation by induction on closed subsets -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry.ProEtale.CondensedRing DerivedCategory.TStructure
open scoped CategoryTheory.Obj CategoryTheory.Functor ZeroObject

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ}
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

private abbrev middle (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :=
  middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)

private lemma otherHalf {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n m : ℤ)
    (h : n + 1 = m) (a : ArithmeticMixed ι X (((middle ℓ X).truncLE n).obj K)) :
    ArithmeticMixed ι X (((middle ℓ X).truncGE m).obj K) :=
  (ArithmeticMixed ι X).ext_of_isTriangulatedClosed₃ (((middle ℓ X).triangleLEGE n m h).obj K)
    ((middle ℓ X).triangleLEGE_distinguished n m h K) a hK

set_option maxHeartbeats 1200000 in
/-- Removing a mixed right-hand term by adjunction leaves a mixed fibre
with the same upper truncation. Its restriction satisfies the desired bound. -/
private lemma removeUpperPart (f : Y ⟶ X) [IsImmersion f.left] [QuasiCompact f.left]
    (hi : IsOpenImmersion f.left ∨ IsClosedImmersion f.left)
    {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n : ℤ)
    (T : Triangle (Db ℓ Y.left)) (ht : T ∈ distTriang _)
    (b : (pull ℓ f.left).obj K ≅ T.obj₂) (ha : le ℓ Y.left n T.obj₁)
    (hc : ge ℓ Y.left (n + 1) T.obj₃) (hm : ArithmeticMixed ι Y T.obj₃) :
    ∃ (C : Db ℓ X.left) (r : PushStable ℓ f.left), ArithmeticMixed ι X C ∧
      le ℓ Y.left n ((pull ℓ f.left).obj C) ∧
      Nonempty (((middle ℓ X).truncLE n).obj C ≅ ((middle ℓ X).truncLE n).obj K) ∧
      ∃ (u : C ⟶ K) (v : K ⟶ (push ℓ f.left r).obj T.obj₃)
        (w : (push ℓ f.left r).obj T.obj₃ ⟶ C⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang _ := by
  obtain ⟨r, _, _, hp⟩ := (arithmeticMixed k ℓ ι Y).2.2 X f
  let F := pull ℓ f.left
  let adj := pullPush ℓ f.left r
  let v := adj.homEquiv K T.obj₃ (b.hom ≫ T.mor₂)
  obtain ⟨C, u, w, hs⟩ := distinguished_cocone_triangle₁ v
  refine ⟨C, r, (ArithmeticMixed ι X).ext_of_isTriangulatedClosed₁ _ hs hK (hp _ hm).1,
    ?_, ?_, u, v, w, hs⟩
  · have : IsIso adj.counit := isIso_pullPush_counit ℓ f.left r hi
    let c := asIso (adj.counit.app T.obj₃)
    have eq : F.map v ≫ c.hom = b.hom ≫ T.mor₂ := (adj.homEquiv K T.obj₃).symm_apply_apply _
    have hd := F.map_distinguished _ hs
    obtain ⟨a, h₁, h₃⟩ := complete_distinguished_triangle_morphism₁ _ T hd ht b.hom c.hom eq
    let φ : F.mapTriangle.obj (Triangle.mk u v w) ⟶ T := ⟨a, b.hom, c.hom, h₁, eq, h₃⟩
    have : IsIso a := isIso₁_of_isIso₂₃ φ hd ht b.isIso_hom c.isIso_hom
    exact (le ℓ Y.left n).prop_of_iso (asIso a).symm ha
  · have : IsIso (((middle ℓ X).truncLE n).map u) :=
      (middle ℓ X).isIso₁_truncLE_map_of_isGE _ hs n (n + 1) rfl
        ⟨ge_push ℓ f.left r _ _ hc⟩
    exact ⟨asIso (((middle ℓ X).truncLE n).map u)⟩

open DerivedCategory in
/-- In a triangle `A ⟶ K ⟶ B ⟶ A[1]` with mixed middle term, it suffices
that the ordinary degrees of `A` and `B` lie on opposite sides of `m`.
Both may have nonzero cohomology in degree `m`. -/
lemma mixed_third_of_ordinary_bounds (T : Triangle (Db ℓ X.left)) (ht : T ∈ distTriang _)
    (hK : ArithmeticMixed ι X T.obj₂) (m : ℤ)
    (ha : T.obj₁.obj.IsLE m) (hb : T.obj₃.obj.IsGE m) :
    ArithmeticMixed ι X T.obj₃ := by
  refine (ArithmeticMixed ι X).ext_of_isTriangulatedClosed₃ T ht ?_ hK
  obtain ⟨w, hw⟩ := hK
  refine ⟨w, arithmeticWeightLE_of_ordinary X (K := T.obj₂) (L := T.obj₁) hw ?_⟩
  intro i
  by_cases hi : i ≤ m
  · let I := (ProEtale.boundedConstructible (coeff ℓ X.left)).ι
    have h := (HomologySequence.mono_homologyMap_mor₁_iff _ (I.map_distinguished _ ht)
      (i - 1) i (by omega)).mpr ((isZero_of_isGE T.obj₃.obj m (i - 1) (by omega)).eq_of_src _ _)
    exact Or.inl ⟨_, h⟩
  · have hz := isZero_of_isLE T.obj₁.obj m i (by omega)
    exact Or.inl ⟨0, ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩⟩

set_option maxHeartbeats 1500000 in
private lemma removeOpen (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    [IrreducibleSpace Y.left] (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n : ℤ)
    (hl : LisseCohomology ℓ ((pull ℓ j.left).obj (((middle ℓ X).truncLE n).obj K))) :
    ∃ C : Db ℓ X.left, ArithmeticMixed ι X C ∧ le ℓ Y.left n ((pull ℓ j.left).obj C) ∧
      Nonempty (((middle ℓ X).truncLE n).obj C ≅ ((middle ℓ X).truncLE n).obj K) := by
  let t := middle ℓ X
  let F := pull ℓ j.left
  let T := F.mapTriangle.obj ((t.triangleLEGE n (n + 1) rfl).obj K)
  have ht : T ∈ distTriang _ := F.map_distinguished _ (t.triangleLEGE_distinguished n (n + 1) rfl K)
  have ha : le ℓ Y.left n T.obj₁ := le_pull ℓ j.left _ n
    (t.le_of_isLE ((t.truncLE n).obj K) n)
  have hb : ge ℓ Y.left (n + 1) T.obj₃ :=
    ge_pull_open ℓ j.left (openExtensionStable ℓ j.left) X.hom _ _
      (t.ge_of_isGE ((t.truncGE (n + 1)).obj K) (n + 1))
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.hom d
  have a := (lisseSupportBound k ℓ Y d hd T.obj₁ hl n).mp ha
  have b := ordinary_of_ge ℓ T.obj₃ (n + 1) d hd.le hb
  have hm := mixed_third_of_ordinary_bounds (X := Y) T ht (hK.pull j) (n - d) a
    (DerivedCategory.TStructure.t.isGE_of_ge T.obj₃.obj (n - d) (n + 1 - d) (by omega))
  obtain ⟨C, _, hC, h, e, _⟩ :=
    removeUpperPart j (Or.inl inferInstance) hK n T ht (Iso.refl _) ha hb hm
  exact ⟨C, hC, h, e⟩

set_option maxHeartbeats 1200000 in
private lemma finishClosed (i : Y ⟶ X) [IsClosedImmersion i.left]
    {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n : ℤ)
    (h : ArithmeticMixed ι Y (((middle ℓ Y).truncLE n).obj ((pull ℓ i.left).obj K)))
    (cover : ∀ A : Db ℓ X.left, le ℓ Y.left n ((pull ℓ i.left).obj A) →
      (∀ {U : Scheme.{u}} [TopologicalSpace.NoetherianSpace U] (j : U ⟶ X.left)
        [IsOpenImmersion j], Disjoint (Set.range j.base) (Set.range i.left.base) →
        le ℓ U n ((pull ℓ j).obj K) → le ℓ U n ((pull ℓ j).obj A)) → le ℓ X.left n A) :
    ArithmeticMixed ι X (((middle ℓ X).truncLE n).obj K) := by
  let t := middle ℓ X
  let s := middle ℓ Y
  let L := (pull ℓ i.left).obj K
  let T := (s.triangleLEGE n (n + 1) rfl).obj L
  have ht := s.triangleLEGE_distinguished n (n + 1) rfl L
  obtain ⟨A, r, hm, ha, ⟨e⟩, u, v, w, hs⟩ := removeUpperPart i (Or.inr inferInstance)
    hK n T ht (Iso.refl _) (s.le_of_isLE ((s.truncLE n).obj L) n)
    (s.ge_of_isGE ((s.truncGE (n + 1)).obj L) (n + 1)) (otherHalf (hK.pull i) n _ rfl h)
  have hle : t.IsLE A n := by
    refine ⟨cover A ha ?_⟩
    intro U _ j _ hd hj
    let F := pull ℓ j
    have hz := isZero_pull_push_of_disjoint ℓ i.left r j hd T.obj₃
    have : IsIso (F.map u) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hs)).mp hz
    exact (le ℓ U n).prop_of_iso (asIso (F.map u)).symm hj
  have := (t.isLE_iff_isIso_truncLEι_app n A).mp hle
  exact (ArithmeticMixed ι X).prop_of_iso ((asIso ((t.truncLEι n).app A)).symm ≪≫ e) hm

/-- Removing a nonempty open strictly decreases any closed bound on the
image of a closed immersion. -/
lemma closedRange_lt_of_disjoint {X Y Z U : Scheme.{u}} (g : Y ⟶ X) [IsClosedImmersion g]
    (C : TopologicalSpace.Closeds X) (hg : Set.range g.base ⊆ C)
    (i : Z ⟶ Y) [IsClosedImmersion i] (j : U ⟶ Y) [Nonempty U]
    (hd : Disjoint (Set.range j.base) (Set.range i.base)) :
    (⟨Set.range (i ≫ g).base, (i ≫ g).isClosedEmbedding.isClosed_range⟩ :
      TopologicalSpace.Closeds X) < C := by
  refine lt_of_le_not_ge (fun _ ⟨z, hz⟩ ↦ hg ⟨i z, hz⟩) fun h ↦ ?_
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  obtain ⟨z, hz⟩ := h (hg ⟨j u, rfl⟩)
  exact Set.disjoint_left.mp hd ⟨u, rfl⟩ ⟨z, g.isClosedEmbedding.injective hz⟩

set_option maxHeartbeats 1800000 in
private lemma mixedInduction (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (C : TopologicalSpace.Closeds X.left) :
    ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (g : Z ⟶ X) [IsClosedImmersion g.left],
      Set.range g.left.base ⊆ C → ∀ K : Db ℓ Z.left, ArithmeticMixed ι Z K →
        ArithmeticMixed ι Z (((middle ℓ Z).truncLE n).obj K) := by
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  suffices H : ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] [AlgebraicGeometry.IsReduced Z.left] (g : Z ⟶ X)
      [IsClosedImmersion g.left], Set.range g.left.base ⊆ C →
      ∀ K : Db ℓ Z.left, ArithmeticMixed ι Z K →
        ArithmeticMixed ι Z (((middle ℓ Z).truncLE n).obj K) by
    intro Z _ _ _ g _ hg K hK
    let r := overReductionι Z
    have : IsClosedImmersion (r ≫ g).left := by rw [Over.comp_left]; infer_instance
    apply finishClosed r hK n (H _ (r ≫ g)
      (fun y ⟨z, hz⟩ ↦ hg ⟨r.left.base z, by simpa using hz⟩) _ (hK.pull r))
    intro A hA _ x
    obtain ⟨y, rfl⟩ := r.left.surjective x
    exact le_at_image_of_le_pull ℓ r.left Z.hom A n hA y
  intro Z _ _ _ _ g _ hg K hK
  rcases isEmpty_or_nonempty Z.left with hZ | hZ
  · exact (ArithmeticMixed ι Z).prop_of_isZero
      ((isZero_iff_stalks ℓ _).mpr fun y ↦ isEmptyElim y)
  obtain ⟨U, d, _, hi, he, hl⟩ :=
    genericLissity k ℓ Z.left Z.hom (((middle ℓ Z).truncLE n).obj K)
  let j := overRestrictι Z U
  let i := overClosedComplement j
  have : IrreducibleSpace (overRestrict Z U).left := hi
  have : SmoothOfRelativeDimension d (overRestrict Z U).hom := he
  have : IsClosedImmersion (i ≫ g).left := by rw [Over.comp_left]; infer_instance
  have hc : IsCompl (Set.range j.left.base) (Set.range i.left.base) :=
    (isCompl_range_overClosedComplement j).symm
  have hlt := closedRange_lt_of_disjoint g.left C hg i.left j.left hc.disjoint
  obtain ⟨B, hB, hb, ⟨e⟩⟩ := removeOpen j d hK n hl
  refine (ArithmeticMixed ι Z).prop_of_iso e
    (finishClosed i hB n (ih _ hlt _ (i ≫ g) subset_rfl _ (hB.pull i)) ?_)
  intro A ha ha'
  have cover : ∀ x : Z.left, x ∈ Set.range j.left.base ∨ x ∈ Set.range i.left.base := by
    intro x
    change x ∈ Set.range j.left.base ⊔ Set.range i.left.base
    rw [hc.sup_eq_top]
    trivial
  exact (le_iff_of_cover ℓ j.left Z.hom i.left cover A n).mpr ⟨ha' j.left hc.disjoint hb, ha⟩

lemma ArithmeticMixed.truncLE {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n : ℤ) :
    let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
    ArithmeticMixed ι X ((t.truncLE n).obj K) := by
  let j : X ⟶ X := 𝟙 X
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  exact mixedInduction ι X n ⊤ X j (Set.subset_univ _) K hK

lemma ArithmeticMixed.truncGE {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) (n : ℤ) :
    let t := middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
    ArithmeticMixed ι X ((t.truncGE n).obj K) :=
  otherHalf hK (n - 1) n (by omega) (hK.truncLE _)

theorem mixedTruncation : MixedTruncationStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ h t K
  let P := ArithmeticMixed ι X
  refine ⟨fun hK n ↦ ⟨hK.truncLE n, hK.truncGE n⟩, fun hK i ↦ ?_, fun hK ↦ ?_⟩
  · have a : ArithmeticMixed ι X (K⟦i⟧) := P.le_shift i _ hK
    exact (a.truncLE 0).truncGE 0
  · have he : ExtensionStable P := ⟨inferInstance, inferInstance, inferInstance⟩
    exact ((perverseExtensions k (.inl inferInstance) ℓ Fact.out X.left X.hom K).2 P he
      (fun i ↦ P.le_shift (-i) _ (hK i))).1

end Langlands.Geometry.Perverse
