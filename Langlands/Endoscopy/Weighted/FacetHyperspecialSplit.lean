import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.GroupScheme.IntegralModel.StrictHenselianModelPinning
import Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting
import Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres
import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.Reductive.LocalSplitRootSpaces
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Galois.Local.SeparableHenselian
import Langlands.Endoscopy.Weighted.GeometricLatticeBaseChange

/-! # Integral split tori of the hyperspecial model over the separable closure -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "Ks" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)

local instance splitNormedField : NontriviallyNormedField F := localNormedField F
local instance splitUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance splitComplete : CompleteSpace F := localNormedField_complete F

local instance splitHasExtension :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F Ks) :=
  IntegralModel.UnramifiedTorusSplitting.spectralValuation_hasExtension F Ks

local instance splitIntegerAlgebra : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F Ks)

local instance splitScalarTower : IsScalarTower ↥𝒪[F] O Ks :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance splitHenselian : HenselianLocalRing O := sepClosed_henselian _

local instance splitResidue : IsSepClosed (IsLocalRing.ResidueField O) :=
  residue_isSepClosed _

/-- The hyperspecial model base changed to the valuation ring of the separable
closure carries a closed fibrewise maximal split torus whose generic fibre is
the torus of any primitive test pinning. -/
theorem exists_integralSplitTorus (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) :
    ∃ (I : Type u) (_ : Fintype I)
      (j : splitTorus (Spec (CommRingCat.of O)) I ⟶ (C.B.baseChange O Ks).group)
      (φ : splitTorus (Spec (CommRingCat.of Ks)) I ≅ a.p.toSplitPinning.torus.toGrp),
      IsClosedSubgroup j ∧ IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j ∧
      (C.B.baseChange O Ks).genericSplitTorusHom j = φ.hom ≫ a.p.toSplitPinning.inclusion := by
  obtain ⟨T, jT, hT, hjT, hres, t, ht⟩ := hC.torus
  have hred : IsReductive C.B.group := C.B.isReductive_of_reductive_localField C.redG C.special
  let : Smooth C.B.group.X.hom := hred.smooth
  let : IsAffineHom C.B.group.X.hom := hred.isAffineHom
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  let : Smooth T.toGrp.X.hom := hT.smooth
  have hTO := hT.baseChange (Spec.algebraMap ↥𝒪[F] O)
  let sd := RelativeTorus.henselianSplitting (R := O) (k := IsLocalRing.ResidueField O)
    IsLocalRing.residue_surjective hTO
  let I := sd.index
  let : Fintype I := Fintype.ofFinite I
  let e : ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] O)).obj T).toGrp ≅
      splitTorus (Spec (CommRingCat.of O)) I := sd.iso
  let N := C.B.baseChange O Ks
  let j : splitTorus (Spec (CommRingCat.of O)) I ⟶ N.group :=
    e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] O)).map jT
  have hjc : IsClosedSubgroup j := IsClosedSubgroup.iso_comp e.symm (hjT.baseChange _)
  have hloc : IsLocalHom (algebraMap ↥𝒪[F] O) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
      (vR := ValuativeRel.valuation F) (vS := spectralValuation F Ks)
  have hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j :=
    isFibrewiseMaximalTorus_baseChange_of_residue hred jT hjT hres e
  have hgsp := IntegralModel.genericSplitTorusHom_baseChange C.B T O Ks e jT
  let f := CommGroupScheme.groupHom (IntegralModel.genericTorusIso (K := F) T O Ks e).hom ≫
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F Ks)).map t.hom) ≫
      CommGroupScheme.groupHom a.torus
  have hf : N.genericSplitTorusHom j = f ≫ a.p.toSplitPinning.inclusion := by
    rw [hgsp]
    have h1 : C.B.genericTorusMap T jT = CommGroupScheme.groupHom t.hom ≫ C.P.inclusion ≫ C.i :=
      ht
    rw [h1, Functor.map_comp, Functor.map_comp]
    simp only [f, Category.assoc]
    congr 1
    have h2 : (GroupScheme.baseChange (Spec.algebraMap F Ks)).map C.P.inclusion ≫
        (GroupScheme.baseChange (Spec.algebraMap F Ks)).map C.i =
          CommGroupScheme.groupHom a.torus ≫ a.p.toSplitPinning.inclusion := a.commutes
    rw [h2]
    rfl
  have hNred : IsReductive N.group := hred.baseChange _
  let : Smooth N.group.X.hom := hNred.smooth
  have hgm := N.isMaximalTorus_genericSplitTorusHom j hmax
  have hiso : IsIso f := hgm.2.2 a.p.toSplitPinning.torus a.p.toSplitPinning.inclusion f
    (a.p.isSplitTorus.isTorus) a.p.isMaximalTorus.2.1 hf.symm
  exact ⟨I, inferInstance, j, asIso f, hjc, hmax, hf⟩

/-- The elements of the separable closure with nonnegative normalized valuation are exactly
the elements of its valuation ring. -/
theorem integers_iff (z : Ks) :
    0 ≤ LocalField.algebraicExtensionAddValuation F Ks z ↔ ∃ o : O, algebraMap O Ks o = z := by
  have h1 : (0 : WithTop ℝ) = LocalField.algebraicExtensionAddValuation F Ks 1 :=
    (AddValuation.map_one _).symm
  rw [h1, LocalField.algebraicExtensionAddValuation, LocalField.logAdditiveValuation_le_iff,
    map_one]
  constructor
  · intro h
    exact ⟨⟨z, (Valuation.mem_valuationSubring_iff _ _).mpr h⟩, rfl⟩
  · rintro ⟨o, rfl⟩
    exact o.2

/-- The geometric lattice of the hyperspecial model is the Lie lattice of its base change to
the valuation ring of the separable closure. -/
theorem mem_geometricLattice_iff_split (C : LocalLevi π ρ S)
    (x : Additive (lieKernel C.G Ks)) :
    x ∈ C.geometricLattice ↔ LocalModel.extendedLie O x ∈ (C.B.baseChange O Ks).lieLattice := by
  have hred : IsReductive C.B.group := C.B.isReductive_of_reductive_localField C.redG C.special
  exact LocalModel.mem_geometricLattice_iff_baseChange C.B O hred.smooth integers_iff x

end Langlands.Endoscopy.Weighted.Facet
