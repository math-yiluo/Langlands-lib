import Langlands.Endoscopy.Global.UnramifiedZExtension
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Derived.CommutativeTriviality
import Langlands.GroupScheme.Rational.SplitTorusCentralizerCocenterProof
import Langlands.GroupScheme.Rational.TorusCentralizerDerivedSplit
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Reductive.PerfectFieldSemisimpleRadicalProof
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower
import Langlands.GroupScheme.SimplyConnected.DerivedCoverMaximalTorusPreimageProof
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerCoverPreimageProof
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.Stabilization.TwistedElliptic.RegularPrenormQuasiSplit

/-! # One z-extension with kernel split over every splitting field of the group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.GroupScheme

namespace UnramifiedKernel

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  {A Z : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A torus is its own maximal torus. -/
theorem maximal_id (T : CommGroupScheme (Spec (CommRingCat.of k))) (hT : IsTorus T.toGrp) :
    IsMaximalTorus (T := T) (𝟙 T.toGrp) := by
  refine isMaximalTorus_of_torusCentralizer_eq hT (IsClosedSubgroup.of_iso (Iso.refl T.toGrp)) ?_
  apply le_antisymm
  · rw [SubgroupFunctor.range_id]
    intro U x _
    exact Subgroup.mem_top _
  · exact range_le_torusCentralizer (T := T) (𝟙 T.toGrp)

/-- If a split subtorus has torus centralizer, the centralizer splits over every
extension that splits the ambient reductive group. -/
private theorem split_centralizer (hG : IsConnectedReductive G)
    {a : A.toGrp ⟶ G} (ha : IsSplitSubtorus a)
    {M : GroupScheme (Spec (CommRingCat.of k))} {j : M ⟶ G}
    (hj : (torusCentralizer a).IsRepresentedBy j) (hM : IsTorus M)
    (L : Type u) [Field L] [Algebra k L]
    (hs : HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj G)) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj M) := by
  let b := algebraBaseMap k L
  let B := GroupScheme.baseChange b
  let AL := (CommGroupScheme.baseChange b).obj A
  have haL : IsSplitSubtorus (T := AL) (B.map a) := ⟨ha.1.baseChange b, ha.2.baseChange b⟩
  have hjL : (torusCentralizer (T := AL) (B.map a)).IsRepresentedBy (B.map j) := by
    rw [torusCentralizer_baseChange b (T := A) a]
    exact hj.baseChange b
  obtain ⟨T, t, hT, ht, -⟩ := exists_split_maximalTorus_of_torusCentralizer
    (A := AL) (connectedReductiveFieldExtensionStatement k L G hG) hs (B.map a) haL (B.map j) hjL
  let : IsIso t := ht.isIso_of_torus (hM.baseChange (K := L))
  exact IsSplitTorus.of_iso (asIso t).symm hT

/-- A torus centralizing a split subtorus as its full centralizer in a simply
connected group is induced, by applying the cocenter theorem to its identity. -/
private theorem induced_centralizer (hC : IsSimplyConnected C) {a : A.toGrp ⟶ C}
    (ha : IsSplitSubtorus a) {j : Z.toGrp ⟶ C}
    (hj : (torusCentralizer a).IsRepresentedBy j) (hZ : IsTorus Z.toGrp) :
    IsInducedTorus Z := by
  let : IsAffineHom Z.toGrp.X.hom := hZ.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsCommMonObj Z.toGrp.X := hZ.isCommMonObj
  have hd : IsDerivedSubgroup (kernelUnit Z.toGrp) :=
    ⟨kernelUnit_isClosedSubgroup _, by rw [range_kernelUnit, derivedSubgroup_eq_bot_of_isCommMonObj Z.toGrp]⟩
  apply splitTorusCentralizerCocenterInduced k C hC A a ha Z.toGrp j hj _ _ hd Z (𝟙 Z.toGrp)
  rw [range_kernelUnit]
  exact PerfectFieldSemisimpleRadical.isFppfQuotient_id _

/-- Pull the centralizer torus back to the simply connected derived cover.
The inverse image contains all elements mapping into the center of `G`. -/
private theorem exists_induced_preimage {d : D ⟶ G} {π : C ⟶ D}
    (h : IsSimplyConnectedDerivedCover d π) (hq : IsQuasiSplit G) :
    ∃ (Z : CommGroupScheme (Spec (CommRingCat.of k))) (j : Z.toGrp ⟶ C),
      IsInducedTorus Z ∧ Mono j.hom.hom ∧ (center G).comap (π ≫ d) ≤ SubgroupFunctor.range j ∧
      ∀ (L : Type u) [Field L] [Algebra k L],
        HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) →
        IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj Z.toGrp) := by
  obtain ⟨A, a, ha, M, i, hi, hic, hM⟩ :=
    hq.exists_maximalSplitTorus_with_torusCentralizer dynamicCentralizerReductive parabolicDynamic
  let T : TorusCentralizerTorusData a :=
    { torus := { toGrp := M, comm := hM.isCommMonObj }
      inclusion := i
      isTorus := hM
      isClosedSubgroup := hic
      represents := hi }
  obtain ⟨DM, CM, dM, πM, hcov⟩ := simplyConnectedDerivedCoverExistence k M
    hM.isConnectedReductive_of_fieldSplitting
  have hC := h.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨A', a', M', j, _, ha', hj, -, -, heq, -, -, U, t, _, ht, -, hsplit⟩ :=
    splitTorusCentralizerCoverPreimage k G D C d π h.isConnectedReductive h.isDerivedSubgroup hC
      h.isSimplyConnectedCover.isCentralIsogeny A a ha.1 M i hi DM CM dM πM hcov T.torus
      (𝟙 M) (maximal_id T.torus hM)
  have hjpre : ((torusCentralizer a).comap (π ≫ d)).IsRepresentedBy j :=
    ⟨hj.1, by rw [heq, hi.2]⟩
  have hM' : IsTorus M' := IsTorus.of_iso
    (hjpre.isoOfIsRepresentedBy (hi.comap_subgroupIntersectionFst hic (π ≫ d)))
    (derivedCoverMaximalTorusPreimage k G D C T.torus d π i h T.isMaximalTorus)
  let Z : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := M', comm := hM'.isCommMonObj }
  refine ⟨Z, j, induced_centralizer (Z := Z) hC ha' hj hM', hj.1, ?_, ?_⟩
  · rw [hjpre.2]
    intro V x hx
    rw [SubgroupFunctor.mem_comap] at hx ⊢
    intro W f y
    exact hx W f (y ≫ a.hom.hom)
  · intro L _ _ hs
    let : IsIso t := ht.isIso_of_torus hM'
    exact IsSplitTorus.of_iso ((GroupScheme.baseChange (algebraBaseMap k L)).mapIso (asIso t)).symm
      (hsplit L (split_centralizer h.isConnectedReductive ha.1 hi hM L hs))

open ZExtensionPushout CommutatorCoverImage

/-- On the kernel the second coordinate determines the first, and its image in
`G` is central. Thus the second projection embeds the kernel in `Z`. -/
private theorem kernel_embedding {R : CommGroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {π : C ⟶ D} {i : R.toGrp ⟶ G} (hi : IsCentral i) (hic : IsClosedSubgroup i)
    {j : Z.toGrp ⟶ C} (hj : Mono j.hom.hom)
    (hle : (center G).comap (π ≫ d) ≤ SubgroupFunctor.range j) :
    ∃ κ : kernel (coverMultiplication (d := d) (π := π) i hi) ⟶ Z.toGrp, Mono κ.hom.hom := by
  let m := coverMultiplication (d := d) (π := π) i hi
  let q : kernel m ⟶ C := kernelι m ≫ snd R.toGrp C
  have hq : q.hom.hom = (kernelι m).hom.hom ≫ snd R.X C.X := rfl
  have heq (V : Over (Spec (CommRingCat.of k))) (x : V ⟶ (kernel m).X) :
      (((x ≫ (kernelι m).hom.hom) ≫ fst R.X C.X) ≫ i.hom.hom) *
        ((x ≫ q.hom.hom) ≫ (π ≫ d).hom.hom) = 1 := by
    rw [hq, ← Category.assoc x (kernelι m).hom.hom, ← comp_subgroupMultiplication,
      lift_comp_fst_snd]
    exact (mem_range_kernelι_iff m _).mp (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  have hmono : Mono q.hom.hom := by
    let : IsClosedImmersion i.hom.hom.left := hic
    let : Mono i.hom.hom := Over.mono_of_mono_left _
    apply mono_of_comp_eq_one q
    intro V x hx
    have h1 := heq V x
    rw [hx, MonObj.one_comp, mul_one] at h1
    apply (cancel_mono (kernelι m).hom.hom).mp
    apply CartesianMonoidalCategory.hom_ext
    · let p : kernel m ⟶ R.toGrp := kernelι m ≫ fst R.toGrp C
      rw [Category.assoc (1 : V ⟶ (kernel m).X)]
      change _ = (1 : V ⟶ (kernel m).X) ≫ p.hom.hom
      rw [MonObj.one_comp]
      apply (cancel_mono i.hom.hom).mp
      rw [h1, MonObj.one_comp]
    · simp only [Category.assoc, ← hq, hx, MonObj.one_comp]
  have hr : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj, rfl⟩
  have hqj : SubgroupFunctor.range q ≤ SubgroupFunctor.range j := by
    refine le_trans ?_ hle
    intro V y hy
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    rw [SubgroupFunctor.mem_comap, eq_inv_of_mul_eq_one_right (heq V x)]
    exact inv_mem (hi V _)
  let κ := hr.liftOfLE q hqj
  have hκ : κ.hom.hom ≫ j.hom.hom = q.hom.hom := by
    rw [← Grp.comp_hom_hom, SubgroupFunctor.IsRepresentedBy.liftOfLE_comp]
  exact ⟨κ, mono_of_mono_fac hκ⟩

/-- Choose the induced kernel before passing to any splitting field. -/
theorem exists_zExtension (hG : IsConnectedReductive G) (hq : IsQuasiSplit G) :
    ∃ z : ZExtension G, ∀ (L : Type u) [Field L] [Algebra k L],
      HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) →
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj z.Z.toGrp) := by
  classical
  obtain ⟨D, C, d, π, h⟩ := simplyConnectedDerivedCoverExistence k G hG
  obtain ⟨Z, j, hZ, hj, hle, hs⟩ := exists_induced_preimage h hq
  -- Use the central cover and commutator calculation of `exists_auxiliaryTorus_for_zExtension`.
  obtain ⟨R, i, hRaff, hRlft, hRt, hic, hi, hsurj⟩ :=
    reductiveCentralTorusSurjectivity k G D d hG h.isDerivedSubgroup
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  have hCr : IsConnectedReductive C := hC.isSemisimple.isConnectedReductive
  have hRr : IsConnectedReductive R.toGrp := hRt.isConnectedReductive_of_fieldSplitting
  -- the cover `m : R × C ⟶ G`, `(r, c) ↦ i(r) · d(π(c))`
  let m := coverMultiplication (d := d) (π := π) i hi
  have hmd : m.hom.hom = (R.toGrp.X ◁ π.hom.hom) ≫ subgroupProductMap i d := by
    change subgroupMultiplication i (π ≫ d) = _
    rw [subgroupMultiplication, subgroupProductMap, MonObj.comp_mul, whiskerLeft_fst_assoc,
      whiskerLeft_snd_assoc]
    rfl
  have : Surjective π.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.surjective
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    (inferInstance : MorphismProperty.IsMultiplicative @Surjective.{u}).toIsStableUnderComposition
  have hwsurj : Surjective (R.toGrp.X ◁ π.hom.hom).left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u}) (inferInstance : Surjective (𝟙 _))
      (inferInstance : Surjective π.hom.hom.left) (by simp) (Over.w π.hom.hom).symm
  have : Surjective m.hom.hom.left := by
    have : Surjective (subgroupProductMap i d).left := ⟨hsurj⟩
    rw [hmd, Over.comp_left]
    infer_instance
  have : IsAffineHom R.toGrp.X.hom := hRaff
  have : LocallyOfFiniteType R.toGrp.X.hom := hRlft
  have : IsAffineHom C.X.hom := hCr.isAffineHom
  have : Smooth C.X.hom := hCr.smooth
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Flat m.hom.hom.left :=
    subgroupMultiplication_flat_of_surjective i (π ≫ d) (commute_of_isCentral i hi)
      (by assumption)
  have hm : IsCentral (kernelι m) := isCentral_kernel_coverMultiplication h i hi
  -- the source `R × C` is connected reductive
  have hA₀ : IsConnectedReductive (R.toGrp ⊗ C) :=
    (directProductReductive k R.toGrp C).2.1 hRr hCr
  -- `C` contains every commutator of `R × C`
  have hc₀ : ∀ (T : Over (Spec (CommRingCat.of k))) (x y : T ⟶ (R.toGrp ⊗ C).X),
      ∃ w : T ⟶ C.X, w ≫ (prodInr R.toGrp C).hom.hom = x * y * x⁻¹ * y⁻¹ := by
    intro T x y
    refine ⟨(x ≫ snd R.X C.X) * (y ≫ snd R.X C.X) * (x ≫ snd R.X C.X)⁻¹ *
      (y ≫ snd R.X C.X)⁻¹, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, prodInr_hom_fst, MonObj.comp_one]
      simp only [MonObj.mul_comp, GrpObj.inv_comp]
      rw [eq_comm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact mul_comm _ _
    · rw [Category.assoc, prodInr_hom_snd, Category.comp_id]
      simp only [MonObj.mul_comp, GrpObj.inv_comp]
  obtain ⟨κ, hκ⟩ := kernel_embedding (d := d) (π := π) (j := j) hi hic hj hle
  obtain ⟨z, hz⟩ := exists_zExtension_with_kernel_of_centralCover hG hA₀ m hm
    (prodInr R.toGrp C) hc₀ hC hZ κ
  refine ⟨z, ?_⟩
  rw [hz]
  exact hs

/-- Use the splitting property over a tower, with the given successive base changes. -/
theorem split_tower (z : ZExtension G)
    (hs : ∀ (L : Type u) [Field L] [Algebra k L],
      HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj G) →
      IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap k L)).obj z.Z.toGrp))
    (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra K L]
    (h : HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap K L)).obj
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap K L)).obj
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj z.Z.toGrp)) := by
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : algebraBaseMap K L ≫ algebraBaseMap k K = algebraBaseMap k L := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k K L]
  let e := StarActionFiniteStage.groupTowerIsoOf _ _ _ hc G
  obtain ⟨T, i, hT, hi⟩ := h
  have hZ := hs L ⟨T, i ≫ e.inv, hT, hi.comp_iso e.symm⟩
  exact IsSplitTorus.of_iso (StarActionFiniteStage.groupTowerIsoOf _ _ _ hc z.Z.toGrp).symm hZ

end UnramifiedKernel

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Global

open Langlands.Stabilization.Geometric Langlands.Global Langlands.GroupScheme Langlands.LocalGalois.Separable

/-- One global z-extension whose induced kernel is unramified wherever the group is. -/
theorem unramifiedZExtension : UnramifiedZExtensionStatement := by
  intro F _ _ G hG hq
  obtain ⟨z, hs⟩ := UnramifiedKernel.exists_zExtension hG hq
  refine ⟨z, ?_⟩
  intro v hv
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  let K := AtPlace F (.inr v)
  let L := ↥(inertiaFixedField K)
  have hZ := UnramifiedKernel.split_tower z hs K L hv.2
  let ZK := (GroupScheme.baseChange (algebraBaseMap F K)).obj z.Z.toGrp
  have hZK : IsTorus ZK := z.isZExtension.induced.isTorus.baseChange (K := K)
  let T : CommGroupScheme (Spec (CommRingCat.of L)) :=
    { toGrp := (GroupScheme.baseChange (algebraBaseMap K L)).obj ZK, comm := hZ.isCommMonObj }
  exact ⟨Langlands.Stabilization.TwistedElliptic.RegularPrenormQuasiSplit.isQuasiSplit_of_isTorus hZK,
    T, 𝟙 T.toGrp, hZ, UnramifiedKernel.maximal_id T hZ.isTorus⟩

end Langlands.Endoscopy.Global
