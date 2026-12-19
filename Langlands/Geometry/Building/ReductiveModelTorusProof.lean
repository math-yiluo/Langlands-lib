import Langlands.Geometry.Building.ReductiveModelTorus
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.Geometry.Building.UnramifiedConjugateTorusTransport
import Langlands.GroupScheme.RelativeLevi.HenselianQuasiSplitProof
import Langlands.GroupScheme.RelativeLevi.ParabolicMaximalTori
import Langlands.GroupScheme.RelativeLevi.BorelTransport
import Langlands.GroupScheme.Torus.HenselianSubgroupLifting
import Langlands.GroupScheme.Torus.HenselianSplitSubgroupLifting
import Langlands.GroupScheme.Torus.RelativeMaximalLocus
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.RelativeCommutativity
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.SolvableMaximalTorusConjugacyProof
import Langlands.GroupScheme.Rational.BruhatCoveringAssembly
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

/-! # A torus of a reductive model with maximally split generic fibre: the proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

universe u

section Field

variable {k : Type u} [Field k]

/-- A maximal torus of a connected reductive group over a field that factors through a
field-defined Borel subgroup is maximally split. -/
theorem isMaximallySplitMaximalTorus_of_factor_geometricBorel
    {G B : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {b : B ⟶ G} (hb : IsGeometricBorelSubgroup b)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G}
    (ht : IsMaximalTorus t) (tB : T.toGrp ⟶ B) (htB : tB ≫ b = t) :
    IsMaximallySplitMaximalTorus t := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨A, a, ha, hle⟩ :=
    hb.exists_maximalSplitTorus_centralizer_le_range parabolicDynamic hG
  obtain ⟨T₁, i₁, hi₁, f, hf⟩ :=
    exists_maximalTorus_extension_of_finiteType G a ha.1.1.isTorus ha.1.2
  have hrep : (torusCentralizer a).IsRepresentedBy i₁ :=
    quasiSplitMaximalTorusCentralizer k G ⟨hG, B, b, hb⟩ T₁ A i₁ a f hi₁ ha hf
  let : IsClosedImmersion b.hom.hom.left := hb.1.isClosedSubgroup
  have hbrep : (SubgroupFunctor.range b).IsRepresentedBy b :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  have hi₁le : SubgroupFunctor.range i₁ ≤ SubgroupFunctor.range b := by
    rw [hrep.2]
    exact hle
  let i₁B := hbrep.factorHom i₁ hi₁le
  have hi₁B : i₁B ≫ b = i₁ := hbrep.factorHom_comp i₁ hi₁le
  have hmax₁ : IsMaximalTorus i₁B := by
    apply IsMaximalTorus.of_comp hb.1.isClosedSubgroup
    rw [hi₁B]
    exact hi₁
  have hmax : IsMaximalTorus tB := by
    apply IsMaximalTorus.of_comp hb.1.isClosedSubgroup
    rw [htB]
    exact ht
  let : Smooth B.X.hom := hb.1.smooth
  let : ConnectedSpace B.X.left := hb.1.connectedSpace
  let : IsAffineHom B.X.hom := by
    rw [← Over.w b.hom.hom]
    infer_instance
  obtain ⟨g, e, he⟩ := solvableMaximalTorusConjugacy k B hb.1.isSolvableGroupScheme
    T₁ T i₁B tB hmax₁ hmax
  have hconj := conjugacy_eq_of_subgroup_factor b i₁ t i₁B tB hi₁B htB g e he
  refine ⟨ht, A, a ≫ (G.innerIso (g ≫ b.hom.hom)).hom, f ≫ e.hom, ha.comp_iso _, ?_⟩
  rw [Category.assoc, ← hconj, ← Category.assoc, hf]

end Field

open scoped ValuativeRel

set_option maxHeartbeats 1000000 in
/-- **A torus of a reductive model with maximally split generic fibre.** -/
theorem reductiveModelTorus : ReductiveModelTorusStatement.{u} := by
  intro F _ _ _ _ G N hN
  let R := ↥𝒪[F]
  let : HenselianLocalRing R := BruhatTits.IntegralModels.henselianLocalRing_integer
  have : Finite (IsLocalRing.ResidueField R) := inferInstanceAs (Finite 𝓀[F])
  let 𝒢 := N.group
  let : Smooth 𝒢.X.hom := hN.smooth
  obtain ⟨⟨_, B, i, hi⟩, -⟩ := henselianFiniteResidueQuasiSplit R 𝒢 hN
  have hP := hi.isRelativeParabolicSubgroup
  let : Smooth B.X.hom := hP.smooth
  let : IsAffineHom B.X.hom := hP.isAffineHom
  -- A maximal torus of the special fibre of the Borel subgroup.
  let k := IsLocalRing.ResidueField R
  let c : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R k
  let Bk := (GroupScheme.baseChange c).obj B
  let : IsAffineHom Bk.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd B.X.hom c))
  let : LocallyOfFiniteType Bk.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd B.X.hom c))
  obtain ⟨T₀, i₀, hi₀, -⟩ := exists_isMaximallySplitMaximalTorus Bk
  -- Its lift to a relative torus of the Borel subgroup.
  let L := HenselianTorusLifting.liftData IsLocalRing.residue_surjective B i₀ hi₀.2.1
    (IsTorus.relativeTorus hi₀.1)
  let 𝒯 : CommGroupScheme (Spec (CommRingCat.of R)) :=
    RelativeTorus.IsTorus.commGroupScheme L.relativeTorus
  let t₀ : 𝒯.toGrp ⟶ B := L.inclusion
  have hres : IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj 𝒯)
      ((GroupScheme.baseChange c).map t₀) := by
    change IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj 𝒯)
      ((GroupScheme.baseChange c).map L.inclusion)
    rw [L.residue_comm]
    exact IsMaximalTorus.iso_comp (T' := (CommGroupScheme.baseChange c).obj 𝒯)
      L.residueIso hi₀
  -- Maximality in the reductive model at the closed point, then at every point.
  have h₀B := isMaximalTorus_closedPointFibre_of_residue t₀ L.closed hres
  have h₀ : IsMaximalTorus
      (T := (CommGroupScheme.baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).obj 𝒯)
      ((GroupScheme.baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).map
          (t₀ ≫ i)) := by
    rw [Functor.map_comp]
    exact h₀B.comp_parabolic _ (hP.residueFiber _)
      (hN.isConnectedReductive_residueFiber _)
  have hcl : IsClosedSubgroup (t₀ ≫ i) :=
    L.closed.comp (relativeParabolicClosed _ 𝒢 B i hN hP)
  have hopen := hN.isOpen_maximalTorusLocus (T := 𝒯) L.relativeTorus (t₀ ≫ i) hcl
  have hfib : IsFibrewiseMaximalTorus (t₀ ≫ i) := fun s =>
    (IsLocalRing.specializes_closedPoint (R := R) s).mem_open hopen h₀
  -- The generic fibre.
  let g : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R F
  have hmaxF : IsMaximalTorus (T := (CommGroupScheme.baseChange g).obj 𝒯)
      ((GroupScheme.baseChange g).map (t₀ ≫ i)) := hfib.fieldPoint g
  have hBorelF : IsGeometricBorelSubgroup ((GroupScheme.baseChange g).map i) :=
    hi.fieldPoint hN g
  have hGF : IsConnectedReductive ((GroupScheme.baseChange g).obj 𝒢) :=
    hN.isConnectedReductive_baseChange g
  have hms : IsMaximallySplitMaximalTorus (T := (CommGroupScheme.baseChange g).obj 𝒯)
      ((GroupScheme.baseChange g).map (t₀ ≫ i)) :=
    isMaximallySplitMaximalTorus_of_factor_geometricBorel hGF hBorelF hmaxF
      ((GroupScheme.baseChange g).map t₀) (Functor.map_comp _ _ _).symm
  -- The integral model of the generic torus.
  have h𝒯smooth : Smooth 𝒯.toGrp.X.hom :=
    RelativeTorus.IsTorus.smooth_of_isLocalRing L.relativeTorus
  have h𝒯affine : IsAffineHom L.torus.X.hom := by
    let : IsClosedImmersion L.inclusion.hom.hom.left := L.closed
    rw [← Over.w L.inclusion.hom.hom]
    infer_instance
  let TN : LocalFieldIntegralModel F ((CommGroupScheme.baseChange g).obj 𝒯).toGrp :=
    { group := 𝒯.toGrp
      affine := h𝒯affine
      flat := inferInstance
      finiteType := inferInstance
      genericIso := Iso.refl _ }
  refine ⟨(CommGroupScheme.baseChange g).obj 𝒯,
    (GroupScheme.baseChange g).map (t₀ ≫ i) ≫ N.genericIso.hom, TN,
    hms.comp_iso N.genericIso, relativeTorusReductive _ _ L.relativeTorus,
    ⟨⟨t₀ ≫ i, ?_⟩⟩⟩
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]

end Langlands.Geometry.Building
