import Langlands.AbelianScheme.NumberFieldAbelianModelStatement
import Langlands.AbelianScheme.GroupSchemeSubalgebraDescentProof
import Langlands.Global.AdelicSpreadProperExistenceProof
import Langlands.Global.AdelicSpreadGeometricallyConnectedProof
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange

/-! # Spreading out abelian schemes over number fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Functor
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.Global

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem pullback_map_injective_of_flat {B X : Scheme.{u}} (p : X ⟶ B)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    {T U : Over B} [Flat T.hom] [IsSeparated U.hom] :
    Function.Injective ((Over.pullback p).map : (T ⟶ U) → _) := by
  intro f g h
  apply Over.OverMorphism.ext
  apply GroupScheme.ext_of_isSchemeTheoreticallyDominant U.hom
    ((Over.w f).trans (Over.w g).symm) (pullback.fst T.hom p)
  simpa [Over.pullback_map_left] using
    congrArg (fun a => a.left ≫ pullback.fst U.hom p) h

section Operations

variable {B X : Scheme.{u}} (p : X ⟶ B) (Q : Over B)

private abbrev F := Over.pullback p

variable [GrpObj ((F p).obj Q)]

@[instance_reducible]
private def groupOfLifts [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    [Flat Q.hom] [IsSeparated Q.hom]
    (unit : 𝟙_ (Over B) ⟶ Q) (mul : Q ⊗ Q ⟶ Q) (inv : Q ⟶ Q)
    (hunit : (F p).map unit = OplaxMonoidal.η (F p) ≫ η[(F p).obj Q])
    (hmul : (F p).map mul = OplaxMonoidal.δ (F p) Q Q ≫ μ[(F p).obj Q])
    (hinv : (F p).map inv = ι[(F p).obj Q]) : GrpObj Q := by
  have flatTensor (T U : Over B) [Flat T.hom] [Flat U.hom] : Flat (T ⊗ U).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  let : Flat (𝟙_ (Over B)).hom := by
    rw [Over.tensorUnit_hom]
    exact MorphismProperty.id_mem @Flat B
  letI : Flat (Q ⊗ Q).hom := flatTensor Q Q
  letI : Flat ((𝟙_ (Over B)) ⊗ Q).hom := flatTensor (𝟙_ (Over B)) Q
  letI : Flat (Q ⊗ (𝟙_ (Over B))).hom := flatTensor Q (𝟙_ (Over B))
  letI : Flat ((Q ⊗ Q) ⊗ Q).hom := flatTensor (Q ⊗ Q) Q
  refine {
    one := unit
    mul := mul
    inv := inv
    one_mul := ?_
    mul_one := ?_
    mul_assoc := ?_
    left_inv := ?_
    right_inv := ?_ }
  · apply pullback_map_injective_of_flat p
    simp [hmul, hunit, ← OplaxMonoidal.δ_natural_left_assoc]
  · apply pullback_map_injective_of_flat p
    simp [hmul, hunit, ← OplaxMonoidal.δ_natural_right_assoc]
  · apply pullback_map_injective_of_flat p
    simp [hmul, ← OplaxMonoidal.δ_natural_left_assoc, ← OplaxMonoidal.δ_natural_right_assoc]
  · apply pullback_map_injective_of_flat p
    simp [hmul, hunit, hinv, OplaxMonoidal.η_of_cartesianMonoidalCategory]
  · apply pullback_map_injective_of_flat p
    simp [hmul, hunit, hinv, OplaxMonoidal.η_of_cartesianMonoidalCategory]

private theorem abelianSchemeOfLifts [IsSchemeTheoreticallyDominant p] [QuasiCompact p]
    [Smooth Q.hom] [IsProper Q.hom] [GeometricallyConnected Q.hom]
    [IsCommMonObj ((F p).obj Q)]
    (A : AbelianScheme X) (e : (F p).obj Q ≅ A.X) [IsMonHom e.hom]
    (unit : 𝟙_ (Over B) ⟶ Q) (mul : Q ⊗ Q ⟶ Q) (inv : Q ⟶ Q)
    (hunit : (F p).map unit = OplaxMonoidal.η (F p) ≫ η[(F p).obj Q])
    (hmul : (F p).map mul = OplaxMonoidal.δ (F p) Q Q ≫ μ[(F p).obj Q])
    (hinv : (F p).map inv = ι[(F p).obj Q]) :
    ∃ B₀ : AbelianScheme B, Nonempty ((baseChange p).obj B₀ ≅ A) := by
  let : GrpObj Q := groupOfLifts p Q unit mul inv hunit hmul hinv
  let : IsCommMonObj Q := ⟨by
    have : Flat (Q ⊗ Q).hom := by rw [Over.tensorObj_hom]; infer_instance
    change (β_ Q Q).hom ≫ mul = mul
    apply pullback_map_injective_of_flat p
    simp [hmul]⟩
  let B₀ : AbelianScheme B := { toGrp := Grp.mk Q }
  let eGrp : ((baseChange p).obj B₀).toGrp ≅ A.toGrp := Grp.mkIso e
    (by
      change LaxMonoidal.ε (F p) ≫ (F p).map unit ≫ e.hom = η[A.X]
      simp only [hunit, Category.assoc, Monoidal.ε_η_assoc, IsMonHom.one_hom])
    (by
      change LaxMonoidal.μ (F p) Q Q ≫ (F p).map mul ≫ e.hom = _
      simp only [hmul, Category.assoc, Monoidal.μ_δ_assoc, IsMonHom.mul_hom])
  exact ⟨B₀, ⟨⟨Additive.ofMul eGrp.hom, Additive.ofMul eGrp.inv,
    congrArg Additive.ofMul eGrp.hom_inv_id, congrArg Additive.ofMul eGrp.inv_hom_id⟩⟩⟩

end Operations

section RelativeMorphisms

open Langlands.AlgebraicGeometry.EtaleEquivalenceRelation.Action.TargetLimit
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms
open Langlands.AlgebraicGeometry.AffineLimit
open Langlands.AlgebraicGeometry.SchemeLimitModel.Geometry (transition_isAffineHom)

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {B : Scheme.{u}}
  (D : I ⥤ Scheme.{u}) (t : D ⟶ (Functor.const I).obj B)
  (c : Cone D) (p : c.pt ⟶ B) (hp : ∀ i, c.π.app i ≫ t.app i = p)

/-- Factor a generic morphism of relative models at a stage, retaining its
compatibility at every later stage. The stage bases may be nonaffine. -/
private theorem relativeMorphismAtLevel
    [∀ {i j} (r : i ⟶ j), IsAffineHom (D.map r)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {V Q : Over B} [QuasiCompact V.hom] [QuasiSeparated V.hom]
    [LocallyOfFinitePresentation Q.hom]
    (f : (Over.pullback p).obj V ⟶ (Over.pullback p).obj Q) :
    ∃ i : I, ∀ {i' : I} (_ : i' ⟶ i),
      ∃ fi : (Over.pullback (t.app i')).obj V ⟶ (Over.pullback (t.app i')).obj Q,
        (Over.pullback (c.π.app i')).map fi ≫
            (modelPullbackCompIso (t.app i') (c.π.app i') p (hp i') Q).hom =
          (modelPullbackCompIso (t.app i') (c.π.app i') p (hp i') V).hom ≫ f := by
  let E := diagram D t V.hom
  let v : E ⟶ (Functor.const I).obj B := comparison D t V.hom ≫ (Functor.const I).map V.hom
  let z := cone D t V.hom c p hp
  let : ∀ (i : I), CompactSpace (E.obj i) := fun i => by
    change CompactSpace ↑(pullback (t.app i) V.hom : Scheme.{u})
    infer_instance
  let : ∀ (i : I), QuasiSeparatedSpace (E.obj i) := fun i =>
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (t.app i) V.hom)
  let a := (pullbackSymmetry p V.hom).hom ≫ f.left ≫ pullback.fst Q.hom p
  have hw : f.left ≫ pullback.snd Q.hom p = pullback.snd V.hom p := Over.w f
  have ha : a ≫ Q.hom = pullback.snd p V.hom ≫ V.hom := by
    simp only [a, Category.assoc, pullback.condition, reassoc_of% hw,
      pullbackSymmetry_hom_comp_snd_assoc]
  obtain ⟨i, g, hg, hgb⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    E v Q.hom z (isLimitCone D t V.hom c p hp hc) a (by
      ext i
      simp only [v, z, NatTrans.comp_app, Functor.const_map_app, comparison,
        cone_π_snd_assoc, ha])
  refine ⟨i, fun {i'} r => ?_⟩
  let l := (pullbackSymmetry V.hom (t.app i')).hom ≫ E.map r ≫ g
  have hl : l ≫ Q.hom = pullback.snd V.hom (t.app i') ≫ t.app i' := by
    simp only [l, Category.assoc, hgb]
    have hv : E.map r ≫ v.app i = v.app i' := by
      have h := v.naturality r
      change E.map r ≫ v.app i = v.app i' ≫ 𝟙 B at h
      exact h.trans (Category.comp_id _)
    rw [hv]
    change (pullbackSymmetry V.hom (t.app i')).hom ≫
      pullback.snd (t.app i') V.hom ≫ V.hom = _
    simp only [pullbackSymmetry_hom_comp_snd_assoc, pullback.condition]
  let fi : (Over.pullback (t.app i')).obj V ⟶ (Over.pullback (t.app i')).obj Q :=
    Over.homMk (pullback.lift l (pullback.snd V.hom (t.app i')) hl) (by simp)
  refine ⟨fi, modelConeLeg_naturality D t c p hp V Q i' f fi ?_⟩
  apply pullback.hom_ext
  · simp only [fi, Over.homMk_left, Category.assoc, pullback.lift_fst,
      l, modelConeLeg, pullbackSymmetry_hom_hom_assoc]
    rw [← Category.assoc (z.π.app i') (E.map r), z.w r, hg]
    simp [a]
  · simp only [fi, Over.homMk_left, Category.assoc, pullback.lift_snd,
      modelConeLeg_snd, reassoc_of% hw]

end RelativeMorphisms

section AbelianSchemeDescent

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms

private theorem abelianSchemeAtLevel
    {I : Type u} [Category.{u} I] [IsCofiltered I] {B : Scheme.{u}}
    (D : I ⥤ Scheme.{u}) (t : D ⟶ (Functor.const I).obj B)
    [∀ {i j} (r : i ⟶ j), IsAffineHom (D.map r)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (p : c.pt ⟶ B) (hp : ∀ i, c.π.app i ≫ t.app i = p) (hc : IsLimit c)
    (Q : Over B) [IsProper Q.hom] [LocallyOfFinitePresentation Q.hom]
    (A : AbelianScheme c.pt) (e : (Over.pullback p).obj Q ≅ A.X) :
    ∃ i : I, ∀ {j : I} (_ : j ⟶ i)
      [IsSchemeTheoreticallyDominant (c.π.app j)] [QuasiCompact (c.π.app j)]
      [Smooth ((Over.pullback (t.app j)).obj Q).hom]
      [GeometricallyConnected ((Over.pullback (t.app j)).obj Q).hom],
      ∃ B' : AbelianScheme (D.obj j), Nonempty ((baseChange (c.π.app j)).obj B' ≅ A) := by
  let L := Over.pullback p
  let : GrpObj (L.obj Q) := GrpObj.ofIso e.symm
  let : IsMonHom e.inv := isMonHom_ofIso e.symm
  let : IsCommMonObj (L.obj Q) := GroupScheme.isCommMonObj_of_iso e.symm
  let V := 𝟙_ (Over B)
  have : IsProper V.hom := by
    change IsProper (𝟙 B)
    exact MorphismProperty.id_mem @IsProper B
  have : IsProper (Q ⊗ Q).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  obtain ⟨iu, hu⟩ := relativeMorphismAtLevel D t c p hp hc
    (V := V) (OplaxMonoidal.η L ≫ η[L.obj Q])
  obtain ⟨im, hm⟩ := relativeMorphismAtLevel D t c p hp hc
    (V := Q ⊗ Q) (OplaxMonoidal.δ L Q Q ≫ μ[L.obj Q])
  obtain ⟨ii, hi⟩ := relativeMorphismAtLevel D t c p hp hc ι[L.obj Q]
  let ium := IsCofiltered.min iu im
  refine ⟨IsCofiltered.min ium ii, ?_⟩
  intro j r _ _ _ _
  let a := r ≫ IsCofiltered.minToLeft ium ii
  obtain ⟨uj, huj⟩ := hu (a ≫ IsCofiltered.minToLeft iu im)
  obtain ⟨mj, hmj⟩ := hm (a ≫ IsCofiltered.minToRight iu im)
  obtain ⟨ij, hij⟩ := hi (r ≫ IsCofiltered.minToRight ium ii)
  let G := Over.pullback (t.app j)
  let H := Over.pullback (c.π.app j)
  let Q' := G.obj Q
  let cmp (W : Over B) := modelPullbackCompIso (t.app j) (c.π.app j) p (hp j) W
  let : GrpObj (H.obj Q') := GrpObj.ofIso (cmp Q).symm
  let : IsMonHom (cmp Q).inv := isMonHom_ofIso (cmp Q).symm
  have : IsMonHom (cmp Q).hom := inferInstanceAs (IsMonHom (cmp Q).symm.inv)
  have : IsCommMonObj (H.obj Q') := GroupScheme.isCommMonObj_of_iso (cmp Q).symm
  have : IsProper Q'.hom := by
    change IsProper (pullback.snd Q.hom (t.app j))
    infer_instance
  let e' := cmp Q ≪≫ e
  have : IsMonHom e'.hom :=
    have : IsMonHom e.hom := inferInstanceAs (IsMonHom e.symm.inv)
    inferInstanceAs (IsMonHom ((cmp Q).hom ≫ e.hom))
  have hη : H.map (LaxMonoidal.ε G) ≫ (cmp V).hom ≫ OplaxMonoidal.η L =
      OplaxMonoidal.η H := isTerminalTensorUnit.hom_ext _ _
  have hδ : H.map (LaxMonoidal.μ G Q Q) ≫ (cmp (Q ⊗ Q)).hom ≫ OplaxMonoidal.δ L Q Q =
      OplaxMonoidal.δ H Q' Q' ≫ ((cmp Q).hom ⊗ₘ (cmp Q).hom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, OplaxMonoidal.δ_fst]
      rw [← pullbackComp_naturality, ← Functor.map_comp_assoc, Monoidal.μ_fst]
      rw [tensorHom_fst, OplaxMonoidal.δ_fst_assoc]
    · simp only [Category.assoc, OplaxMonoidal.δ_snd]
      rw [← pullbackComp_naturality, ← Functor.map_comp_assoc, Monoidal.μ_snd]
      rw [tensorHom_snd, OplaxMonoidal.δ_snd_assoc]
  refine abelianSchemeOfLifts (c.π.app j) Q' A e'
    (LaxMonoidal.ε G ≫ uj) (LaxMonoidal.μ G Q Q ≫ mj) ij ?_ ?_ ?_
  · apply (cancel_mono (cmp Q).hom).mp
    change H.map (LaxMonoidal.ε G ≫ uj) ≫ (cmp Q).hom =
      (OplaxMonoidal.η H ≫ η[H.obj Q']) ≫ (cmp Q).hom
    rw [Functor.map_comp, Category.assoc, huj, Category.assoc,
      reassoc_of% hη, IsMonHom.one_hom]
  · apply (cancel_mono (cmp Q).hom).mp
    change H.map (LaxMonoidal.μ G Q Q ≫ mj) ≫ (cmp Q).hom =
      (OplaxMonoidal.δ H Q' Q' ≫ μ[H.obj Q']) ≫ (cmp Q).hom
    rw [Functor.map_comp, Category.assoc, hmj, Category.assoc, IsMonHom.mul_hom,
      ← Category.assoc (OplaxMonoidal.δ H Q' Q'), ← hδ]
    simp only [Category.assoc]
    rfl
  · apply (cancel_mono (cmp Q).hom).mp
    change H.map ij ≫ (cmp Q).hom = ι[H.obj Q'] ≫ (cmp Q).hom
    rw [hij, GrpObj.inv_hom]

end AbelianSchemeDescent

section NumberFieldModels

open Langlands.AlgebraicGeometry.AffineLimit
open Langlands.AlgebraicGeometry.SchemeLimitModel
open Langlands.AlgebraicGeometry.SchemeLimitModel.Geometry

private theorem structurePullback {R T : Scheme.{u}} (a : T ⟶ R)
    {M : Over R} {X : Over T} (e : (Over.pullback a).obj M ≅ X) :
    IsPullback X.hom (e.inv.left ≫ pullback.fst M.hom a) a M.hom := by
  refine (IsPullback.of_hasPullback M.hom a).flip.of_iso'
    ((Over.forget T).mapIso e.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change e.inv.left ≫ ((Over.pullback a).obj M).hom = X.hom ≫ 𝟙 _
    rw [Category.comp_id, Over.w]
  · simp
  · simp
  · simp

private theorem relativePullback {R T : Scheme.{u}} (a : T ⟶ R)
    {M N : Over R} {X Y : Over T} (gm : N ⟶ M) (g : Y ⟶ X)
    (eM : (Over.pullback a).obj M ≅ X) (eN : (Over.pullback a).obj N ≅ Y)
    (h : (Over.pullback a).map gm ≫ eM.hom = eN.hom ≫ g) :
    IsPullback (eN.inv.left ≫ pullback.fst N.hom a) g.left
      gm.left (eM.inv.left ≫ pullback.fst M.hom a) := by
  have h' : eN.inv ≫ (Over.pullback a).map gm = g ≫ eM.inv := by
    rw [← cancel_mono eM.hom, Category.assoc, h, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (GroupScheme.RelativeIdentityComponent.overPullback_isPullback a gm).flip.of_iso'
    ((Over.forget T).mapIso eN.symm) (Iso.refl N.left)
    ((Over.forget T).mapIso eM.symm) (Iso.refl M.left) ?_ ?_ ?_ ?_
  · simp
  · exact congrArg (fun f => f.left) h'
  · simp
  · simp

/-- View a cartesian square as an isomorphism in the category over its
bottom-left scheme. -/
private def overIsoOfPullback {X R : Scheme.{u}} {Y : Over X} {N : Over R}
    {a : Y.left ⟶ N.left} {g : X ⟶ R} (h : IsPullback a Y.hom N.hom g) :
    (Over.pullback g).obj N ≅ Y :=
  (Over.isoMk h.isoPullback (by exact h.isoPullback_hom_snd)).symm

variable (K : Type u) [Field K] [NumberField K]
  (S : Finset (FinitePlace K))

private abbrev integerD :=
  spectrumDiagram ((S : Set (FinitePlace K)).integer K) (numberFieldSIntegersOverDiagram K S)

private abbrev integerT :=
  spectrumStructure ((S : Set (FinitePlace K)).integer K) (numberFieldSIntegersOverDiagram K S)

private abbrev integerC :=
  spectrumCone ((S : Set (FinitePlace K)).integer K) (numberFieldSIntegersOverDiagram K S)
    (numberFieldSIntegersOverCocone K S)

private abbrev genericMap :=
  Spec.map (CommRingCat.ofHom ((S : Set (FinitePlace K)).integer K).toSubring.subtype)

private theorem integerCone_compat (i : (AdelicLevelIndexAbove S)ᵒᵖ) :
    (integerC K S).π.app i ≫ (integerT K S).app i = genericMap K S :=
  spectrumCone_compat _ _ _ i

private theorem propertyAtLevel
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] [P.IsStableUnderBaseChange]
    (desc : NumberFieldSpreadEventualPropertyStatement.{u} P)
    {M N : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K)))}
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom]
    [LocallyOfFiniteType N.hom] [QuasiCompact N.hom] (f : N ⟶ M)
    (h : P ((Over.pullback (genericMap K S)).map f).left) :
    ∃ i : (AdelicLevelIndexAbove S)ᵒᵖ, ∀ {j : (AdelicLevelIndexAbove S)ᵒᵖ} (_ : j ⟶ i),
      P (baseChangeMap N.hom M.hom f.left (Over.w f) ((integerT K S).app j)) := by
  obtain ⟨i, hi⟩ := (desc K S N M f).mp h
  refine ⟨op i, fun r => ?_⟩
  exact MorphismProperty.of_isPullback (P := P)
    (morphismDiagram_cartesian N.hom M.hom f.left (Over.w f)
      (integerD K S) (integerT K S) r).flip
    ((property_baseChangeMap_iff P N M f ((integerT K S).app (op i))).mpr hi)

private theorem terminalMap_iff
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {R T : Scheme.{u}} (a : T ⟶ R) (M : Over R) :
    P ((Over.pullback a).map (Over.homMk M.hom : M ⟶ Over.mk (𝟙 R))).left ↔
      P ((Over.pullback a).obj M).hom := by
  have : IsIso ((Over.pullback a).obj (Over.mk (𝟙 R))).hom := by
    change IsIso (pullback.snd (𝟙 R) a)
    infer_instance
  rw [← Over.w ((Over.pullback a).map (Over.homMk M.hom : M ⟶ Over.mk (𝟙 R)))]
  exact (P.cancel_right_of_respectsIso _ _).symm

private theorem structureAtLevel
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] [P.IsStableUnderBaseChange]
    (desc : NumberFieldSpreadEventualPropertyStatement.{u} P)
    {M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K)))}
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom]
    {X : Over (Spec (CommRingCat.of K))} (e : numberFieldModelGenericFiber K S M ≅ X)
    (h : P X.hom) :
    ∃ i : (AdelicLevelIndexAbove S)ᵒᵖ, ∀ {j : (AdelicLevelIndexAbove S)ᵒᵖ} (_ : j ⟶ i),
      P (pullback.fst ((integerT K S).app j) M.hom) := by
  let Z := Over.mk (𝟙 (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K))))
  let f : M ⟶ Z := Over.homMk M.hom
  have : LocallyOfFiniteType Z.hom := by dsimp [Z]; infer_instance
  have : QuasiCompact Z.hom := by dsimp [Z]; infer_instance
  have : IsIso e.hom.left := by
    change IsIso ((Over.forget _).map e.hom)
    infer_instance
  have hg : P ((Over.pullback (genericMap K S)).obj M).hom := by
    change P (numberFieldModelGenericFiber K S M).hom
    rw [← Over.w e.hom, P.cancel_left_of_respectsIso]
    exact h
  obtain ⟨i, hi⟩ := propertyAtLevel K S P desc f ((terminalMap_iff P _ M).mpr hg)
  refine ⟨i, fun {j} r => ?_⟩
  let a := (integerT K S).app j
  have hp := (terminalMap_iff P a M).mp ((property_baseChangeMap_iff P M Z f a).mp (hi r))
  apply (P.cancel_left_of_respectsIso (pullbackSymmetry M.hom a).hom _).mp
  change P ((pullbackSymmetry M.hom a).hom ≫ pullback.fst a M.hom)
  rwa [pullbackSymmetry_hom_comp_fst]

end NumberFieldModels

open Langlands.AlgebraicGeometry.AffineLimit
open Langlands.AlgebraicGeometry.EtaleEquivalenceRelation.Action.TargetLimit
open Langlands.AlgebraicGeometry.SchemeLimitModel
open Langlands.AlgebraicGeometry.SchemeLimitModel.Geometry

/-- Spread a smooth proper scheme and its abelian scheme to one ring of
outside-set integers, with a compatible abelian scheme on the generic fibre. -/
theorem numberFieldAbelianModel : NumberFieldAbelianModelStatement.{u} := by
  intro K _ _ X _ _ A
  let Y : Over (Spec (CommRingCat.of K)) := Over.mk (A.X.hom ≫ X.hom)
  let g : Y ⟶ X := Over.homMk A.X.hom rfl
  have : IsProper g.left := inferInstanceAs (IsProper A.X.hom)
  obtain ⟨S₀, N, M, _, _, _, _, _, _, eN, eM, gm, hgm, he⟩ :=
    numberFieldSpreadProperExistence K ∅ Y X g
  let S := S₀.val
  let φ := genericMap K S
  let p := eM.inv.left ≫ pullback.fst M.hom φ
  let Q : Over M.left := Over.mk gm.left
  have hX : IsPullback X.hom p φ M.hom := structurePullback φ eM
  let eA : (Over.pullback p).obj Q ≅ A.X :=
    overIsoOfPullback (relativePullback φ gm g eM eN he)
  have : IsNoetherianRing ((S : Set (FinitePlace K)).integer K) :=
    (adelicSIntegersNoetherian.2 K S).1
  have : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
  have : IsProper Q.hom := hgm
  have : LocallyOfFinitePresentation Q.hom := inferInstance
  obtain ⟨is, hs⟩ := structureAtLevel K S @Smooth numberFieldSpreadEventualSmoothness eM
    (show Smooth X.hom from inferInstance)
  obtain ⟨ip, hp⟩ := structureAtLevel K S @IsProper numberFieldSpreadEventualProperness eM
    (show IsProper X.hom from inferInstance)
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @GeometricallyConnected
  have : P.RespectsIso :=
    inferInstanceAs (MorphismProperty.RespectsIso (@Smooth ⊓ @GeometricallyConnected))
  have : P.IsStableUnderBaseChange :=
    inferInstanceAs (MorphismProperty.IsStableUnderBaseChange (@Smooth ⊓ @GeometricallyConnected))
  have hP : P ((Over.pullback φ).map gm).left := by
    have : IsIso eM.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eM.hom))
    have : IsIso eN.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eN.hom))
    have h : ((Over.pullback φ).map gm).left ≫ eM.hom.left = eN.hom.left ≫ g.left :=
      congrArg (fun f => f.left) he
    apply (P.cancel_right_of_respectsIso _ eM.hom.left).mp
    rw [h, P.cancel_left_of_respectsIso]
    exact ⟨A.smooth, A.geometricallyConnected⟩
  obtain ⟨ir, hr⟩ := propertyAtLevel K S P numberFieldSpreadEventualSmoothGeometricallyConnected gm hP
  let D := integerD K S
  let t := integerT K S
  let c := integerC K S
  let D' := diagram D t M.hom
  let t' := comparison D t M.hom
  let c' := coneOfPullback D t M.hom c φ (integerCone_compat K S) hX
  have hc : IsLimit c := spectrumConeIsLimit _ _ _ (numberFieldSIntegersOverIsColimit K S)
  have hc' : IsLimit c' := isLimitConeOfPullback _ _ _ _ _ _ hX hc
  have hcompat (i : (AdelicLevelIndexAbove S)ᵒᵖ) : c'.π.app i ≫ t'.app i = p :=
    coneOfPullback_π_snd _ _ _ _ _ _ hX i
  have : ∀ {i j : (AdelicLevelIndexAbove S)ᵒᵖ} (r : i ⟶ j), IsAffineHom (D.map r) :=
    fun r => inferInstanceAs (IsAffineHom ((integerD K S).map r))
  have : ∀ {i j : (AdelicLevelIndexAbove S)ᵒᵖ} (r : i ⟶ j), IsAffineHom (D'.map r) :=
    fun r => transition_isAffineHom M.hom D t r
  have : ∀ i, CompactSpace (D'.obj i) := fun i =>
    have : CompactSpace (D.obj i) := inferInstanceAs (CompactSpace ((integerD K S).obj i))
    model_compactSpace M.hom D t i
  have : ∀ i, QuasiSeparatedSpace (D'.obj i) := fun i =>
    have : QuasiSeparatedSpace (D.obj i) :=
      inferInstanceAs (QuasiSeparatedSpace ((integerD K S).obj i))
    model_quasiSeparatedSpace M.hom D t i
  obtain ⟨ia, ha⟩ := abelianSchemeAtLevel D' t' c' p hcompat hc' Q A eA
  let isp := IsCofiltered.min is ip
  let ira := IsCofiltered.min ir ia
  let j := IsCofiltered.min isp ira
  let rsp := IsCofiltered.minToLeft isp ira
  let rra := IsCofiltered.minToRight isp ira
  let U := j.unop.val
  let a := t.app j
  let k := c'.π.app j
  let M' : Over (Spec (CommRingCat.of ((U : Set (FinitePlace K)).integer K))) :=
    Over.mk (pullback.fst a M.hom)
  have hMs : Smooth M'.hom := hs (rsp ≫ IsCofiltered.minToLeft is ip)
  have hMp : IsProper M'.hom := hp (rsp ≫ IsCofiltered.minToRight is ip)
  have hMr : P (baseChangeMap N.hom M.hom gm.left (Over.w gm) a) :=
    hr (rra ≫ IsCofiltered.minToLeft ir ia)
  have hrel := (baseChangeMap_cartesian N.hom M.hom gm.left (Over.w gm) a).flip
  have hrelP : P ((Over.pullback (t'.app j)).obj Q).hom := by
    change P (pullback.snd gm.left (pullback.snd a M.hom))
    exact (P.cancel_left_of_respectsIso hrel.isoPullback.hom _).mp
      (by rwa [hrel.isoPullback_hom_snd])
  have : Smooth ((Over.pullback (t'.app j)).obj Q).hom := hrelP.1
  have : GeometricallyConnected ((Over.pullback (t'.app j)).obj Q).hom := hrelP.2
  have hX' : IsPullback k X.hom M'.hom (genericMap K U) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd a M.hom) (h₂₂ := a)
      (v₁₃ := M.hom) ?_ ?_ (IsPullback.of_hasPullback a M.hom).flip
    · have hbase : genericMap K U ≫ a = φ := integerCone_compat K S j
      rw [hbase, show k ≫ pullback.snd a M.hom = p from hcompat j]
      exact hX.flip
    · exact coneOfPullback_π_fst _ _ _ _ _ _ hX j
  have : IsSchemeTheoreticallyDominant (genericMap K U) :=
    GroupScheme.isSchemeTheoreticallyDominant_specMap Subtype.val_injective
  have : QuasiCompact (genericMap K U) := by dsimp [genericMap]; infer_instance
  have : Flat M'.hom := inferInstance
  have : IsSchemeTheoreticallyDominant (c'.π.app j) := .of_isPullback hX'.flip
  have : QuasiCompact (c'.π.app j) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hX'.flip inferInstance
  obtain ⟨B, hB⟩ := ha (rra ≫ IsCofiltered.minToRight ir ia)
  let e : numberFieldModelGenericFiber K U M' ≅ X := overIsoOfPullback hX'
  have hk : e.inv.left ≫ pullback.fst M'.hom (genericMap K U) = k := hX'.isoPullback_hom_fst
  exact ⟨U, M', e, B, hMs, hMp, hk ▸ hB⟩

end Langlands.AbelianScheme
