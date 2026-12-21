import Langlands.Geometry.Perverse.MixedSubquotients
import Langlands.Geometry.Perverse.MixedTruncationProof
import Langlands.Geometry.Perverse.GenericRankProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Langlands.Geometry.Perverse.GeometricTruncationProof

/-! # Mixedness of subobjects and quotients by localization -/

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

private abbrev mid (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :=
  middleTStructure ℓ X.left (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)

private def MixedQuotients (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] : Prop :=
  ∀ (B C : Heart ℓ X.left) (g : B ⟶ C), Epi g → ArithmeticMixed ι X B.obj →
    ArithmeticMixed ι X C.obj

omit [IsSeparated X.hom] in
private def heartIso (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (K : Db ℓ X.left) (h : heart ℓ X.left K) :
    ((mid ℓ X).homology₀.obj K).obj ≅ K := by
  let t := mid ℓ X
  have : t.IsLE K 0 := ⟨h.1⟩
  have : t.IsGE K 0 := ⟨h.2⟩
  exact (asIso ((t.truncGEπ 0).app ((t.truncLE 0).obj K))).symm ≪≫ asIso ((t.truncLEι 0).app K)

set_option maxHeartbeats 1000000 in
private lemma supportedQuotient (i : Y ⟶ X) [IsClosedImmersion i.left]
    (ih : MixedQuotients ι Y) (B C : Heart ℓ X.left) (g : B ⟶ C) (hg : Epi g)
    (hb : ArithmeticMixed ι X B.obj) (hc : closedSupport ℓ C.obj ⊆ Set.range i.left.base) :
    ArithmeticMixed ι X C.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hs : (ShortComplex.kernelSequence g).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
      (inferInstanceAs (Epi g))
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) _).mp hs
  let F := pull ℓ i.left
  let s := mid ℓ Y
  have he : Epi (s.homology₀.map (F.map g.hom)) :=
    (s.homology₀_exact_epi_of_isLE₁ _ (F.map_distinguished _ hδ)
      ⟨le_pull ℓ i.left _ 0 (kernel g).property.1⟩).2
  have hm := ih _ _ _ he (((hb.pull i).truncLE 0).truncGE 0)
  obtain ⟨r, _, b, u⟩ := closedImage k ℓ Fact.out X.left Y.left X.hom i.left
  have := (u C.obj).mp hc
  let e := asIso ((pullPush ℓ i.left r).unit.app C.obj)
  have hy : heart ℓ Y.left (F.obj C.obj) :=
    ⟨(b _ 0).1.mp ((le ℓ X.left 0).prop_of_iso e C.property.1),
     (b _ 0).2.mp ((ge ℓ X.left 0).prop_of_iso e C.property.2)⟩
  have hm' := (ArithmeticMixed ι Y).prop_of_iso (heartIso Y _ hy) hm
  exact (ArithmeticMixed ι X).prop_of_iso e.symm (hm'.push i r)

set_option maxHeartbeats 900000 in
private lemma genericMixed (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    [IrreducibleSpace Y.left] (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (T : Triangle (Db ℓ X.left)) (ht : T ∈ distTriang _) (ha : le ℓ X.left 0 T.obj₁)
    (hb : ArithmeticMixed ι X T.obj₂) (hc : ge ℓ X.left 0 T.obj₃)
    (hl : LisseCohomology ℓ ((pull ℓ j.left).obj T.obj₁)) :
    ArithmeticMixed ι Y ((pull ℓ j.left).obj T.obj₃) := by
  let F := pull ℓ j.left
  let S := F.mapTriangle.obj T
  have hs := F.map_distinguished _ ht
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension Y.hom d
  have a := (lisseSupportBound k ℓ Y d hd S.obj₁ hl 0).mp (le_pull ℓ j.left _ 0 ha)
  have c := ordinary_of_ge ℓ S.obj₃ 0 d hd.le
    (ge_pull_open ℓ j.left (openExtensionStable ℓ j.left) X.hom _ _ hc)
  exact mixed_third_of_ordinary_bounds (X := Y) S hs (hb.pull j) (0 - d) a c

set_option maxHeartbeats 900000 in
omit [IsSeparated X.hom] [IsSeparated Y.hom] in
private lemma zeroOnOpen (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (K : Db ℓ X.left) (h : IsZero ((pull ℓ j.left).obj K)) :
    IsZero ((pull ℓ j.left).obj (((mid ℓ X).homology₀.obj K).obj)) := by
  let t := mid ℓ X
  let s := mid ℓ Y
  let F := pull ℓ j.left
  have hl : ∀ A n, t.IsLE A n → s.IsLE (F.obj A) n :=
    fun A n ha ↦ ⟨le_pull ℓ j.left A n ha.le⟩
  have hg : ∀ A n, t.IsGE A n → s.IsGE (F.obj A) n :=
    fun A n ha ↦ ⟨ge_pull_open ℓ j.left (openExtensionStable ℓ j.left) X.hom A n ha.ge⟩
  obtain ⟨e, _⟩ := compareTruncLE t s F hl hg 0
  obtain ⟨f, _⟩ := compareTruncGE t s F hl hg 0
  exact ((s.heart.ι).map_isZero (s.homology₀.map_isZero h)).of_iso
    ((f.app ((t.truncLE 0).obj K)) ≪≫ (s.truncGE 0).mapIso (e.app K))

set_option maxHeartbeats 1200000 in
private lemma boundaryExtension (i : Y ⟶ X) [IsClosedImmersion i.left]
    (ih : MixedQuotients ι Y) (T : Triangle (Db ℓ X.left)) (ht : T ∈ distTriang _)
    (ha : heart ℓ X.left T.obj₁) (hb : ArithmeticMixed ι X T.obj₂)
    (hc : ge ℓ X.left 0 T.obj₃)
    (hs : closedSupport ℓ (((mid ℓ X).homology₀.obj T.obj₃).obj) ⊆ Set.range i.left.base) :
    ArithmeticMixed ι X T.obj₁ := by
  let t := mid ℓ X
  let S := t.homology₀ShortComplex T ht
  obtain ⟨h, hm⟩ := t.homology₀_exact_mono_of_isGE₃ T ht ⟨hc⟩
  have he : Epi S.g := (t.homology₀_exact_epi_of_isLE₁ T ht ⟨ha.1⟩).2
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' h hm he
  have b : ArithmeticMixed ι X S.X₂.obj := (hb.truncLE 0).truncGE 0
  have c := supportedQuotient i ih S.X₂ S.X₃ S.g he b hs
  obtain ⟨δ, hd⟩ := (heart_shortExact_iff ℓ
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) S).mp hS
  exact (ArithmeticMixed ι X).prop_of_iso (heartIso X _ ha)
    ((ArithmeticMixed ι X).ext_of_isTriangulatedClosed₁ _ hd b c)

set_option maxHeartbeats 1700000 in
private lemma openStep (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left]
    (ih : MixedQuotients ι (overClosedComplementObj j))
    {A B C : Db ℓ X.left} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ A⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a b c ∈ distTriang _) (ha : heart ℓ X.left A)
    (hb : ArithmeticMixed ι X B) (hc : ge ℓ X.left 0 C)
    (hm : ArithmeticMixed ι Y ((pull ℓ j.left).obj C)) : ArithmeticMixed ι X A := by
  obtain ⟨r, _, _, _⟩ := (arithmeticMixed k ℓ ι Y).2.2 X j
  let F := pull ℓ j.left
  let adj := pullPush ℓ j.left r
  let u := adj.unit.app C
  obtain ⟨E, v, w, hs⟩ := distinguished_cocone_triangle₁ u
  obtain ⟨D, p, q, hd⟩ := distinguished_cocone_triangle₁ (b ≫ u)
  have hD : ArithmeticMixed ι X D :=
    (ArithmeticMixed ι X).ext_of_isTriangulatedClosed₁ _ hd hb (hm.push j r)
  let o := Triangulated.someOctahedron' rfl ht hs hd
  let i := overClosedComplement j
  refine boundaryExtension i ih _ o.mem ha hD ?_ ?_
  · let t := mid ℓ X
    have hr : t.IsGE ((push ℓ j.left r).obj (F.obj C)) 0 :=
      ⟨ge_push ℓ j.left r _ 0
        (ge_pull_open ℓ j.left (openExtensionStable ℓ j.left) X.hom _ _ hc)⟩
    let R := (push ℓ j.left r).obj (F.obj C)
    have hz : t.IsGE (R⟦(-1 : ℤ)⟧) 1 := t.isGE_shift R 0 (-1) 1
    exact (t.isGE₂ _ (inv_rot_of_distTriang _ hs) 0
      (t.isGE_of_ge (R⟦(-1 : ℤ)⟧) 0 1 (by decide)) ⟨hc⟩).ge
  · have hcompl : Set.range j.left.base = (Set.range i.left.base)ᶜ :=
      (isCompl_range_overClosedComplement j).symm.eq_compl
    apply (closedSupport_subset_iff ℓ i.left j.left hcompl _).mpr
    apply zeroOnOpen j E
    have : IsIso adj.counit := isIso_pullPush_counit ℓ j.left r (Or.inl inferInstance)
    have hu : IsIso (F.map u) := by
      have h : F.map u ≫ adj.counit.app (F.obj C) = 𝟙 _ := adj.left_triangle_components C
      rw [← IsIso.eq_comp_inv] at h
      rw [h]
      infer_instance
    exact (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hs)).mpr hu

set_option maxHeartbeats 2000000 in
private lemma quotientInduction (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (C : TopologicalSpace.Closeds X.left) :
    ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (g : Z ⟶ X) [IsClosedImmersion g.left],
      Set.range g.left.base ⊆ C → MixedQuotients ι Z := by
  induction C using WellFoundedLT.induction with
  | _ C ih =>
  suffices H : ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] [AlgebraicGeometry.IsReduced Z.left] (g : Z ⟶ X)
      [IsClosedImmersion g.left], Set.range g.left.base ⊆ C → MixedQuotients ι Z by
    intro Z _ _ _ g _ hg B Q f hf hb
    let r := overReductionι Z
    have : IsClosedImmersion (r ≫ g).left := by rw [Over.comp_left]; infer_instance
    exact supportedQuotient r (H _ (r ≫ g)
      (fun y ⟨z, hz⟩ ↦ hg ⟨r.left.base z, by simpa using hz⟩)) B Q f hf hb
      (fun x _ ↦ r.left.surjective x)
  intro Z _ _ _ _ g _ hg B Q f _ hb
  rcases isEmpty_or_nonempty Z.left with hZ | hZ
  · exact (ArithmeticMixed ι Z).prop_of_isZero
      ((isZero_iff_stalks ℓ _).mpr fun y ↦ isEmptyElim y)
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out Z.left Z.hom
  have hs : (ShortComplex.kernelSequence f).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
      (inferInstanceAs (Epi f))
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out Z.left Z.hom 0) _).mp hs
  obtain ⟨U, d, _, hi, he, hl⟩ := genericLissity k ℓ Z.left Z.hom (kernel f).obj
  let j := overRestrictι Z U
  let i := overClosedComplement j
  have : IrreducibleSpace (overRestrict Z U).left := hi
  have : SmoothOfRelativeDimension d (overRestrict Z U).hom := he
  have : IsClosedImmersion (i ≫ g).left := by rw [Over.comp_left]; infer_instance
  have hc : IsCompl (Set.range j.left.base) (Set.range i.left.base) :=
    (isCompl_range_overClosedComplement j).symm
  have hlt := closedRange_lt_of_disjoint g.left C hg i.left j.left hc.disjoint
  have hm := genericMixed j d _ hδ (kernel f).property.1 hb Q.property.2 hl
  have ha := openStep j (ih _ hlt _ (i ≫ g) subset_rfl) hδ (kernel f).property hb Q.property.2 hm
  exact (ArithmeticMixed ι Z).ext_of_isTriangulatedClosed₃ _ hδ ha hb

lemma ArithmeticMixed.of_epi {A B : Heart ℓ X.left} (h : ArithmeticMixed ι X A.obj)
    (f : A ⟶ B) [Epi f] : ArithmeticMixed ι X B.obj := by
  let j : X ⟶ X := 𝟙 X
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  exact quotientInduction ι X ⊤ X j (Set.subset_univ _) A B f inferInstance h

lemma ArithmeticMixed.of_mono {A B : Heart ℓ X.left} (h : ArithmeticMixed ι X B.obj)
    (f : A ⟶ B) [Mono f] : ArithmeticMixed ι X A.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hs : (ShortComplex.cokernelSequence f).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (inferInstanceAs (Mono f)) inferInstance
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ
    (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) _).mp hs
  have he : Epi (cokernel.π f) := inferInstance
  exact (ArithmeticMixed ι X).ext_of_isTriangulatedClosed₁ _ hδ h
    (ArithmeticMixed.of_epi (A := B) (B := cokernel f) h (cokernel.π f))

theorem mixedSubquotients : MixedSubquotientsStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ A B f
  exact ⟨fun _ h ↦ h.of_mono f, fun _ h ↦ h.of_epi f⟩

end Langlands.Geometry.Perverse
