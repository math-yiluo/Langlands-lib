import Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningProof

/-! # An integral maximal torus with a regular rational cocharacter -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.LocalGalois Langlands.LocalGalois.Separable

namespace Langlands.Endoscopy.Weighted.FullLevi

local instance fullLeviTorusNormedField (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    NontriviallyNormedField F :=
  localNormedField F

local instance fullLeviTorusUltrametric (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsUltrametricDist F :=
  localNormedField_ultrametric F

local instance fullLeviTorusComplete (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    CompleteSpace F :=
  localNormedField_complete F

local instance fullLeviTorusHasExtension (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F L) :=
  UnramifiedTorusSplitting.spectralValuation_hasExtension F L

local instance fullLeviTorusIntegerAlgebra (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] :
    Algebra ↥𝒪[F] (extensionIntegers F L) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F L)

local instance fullLeviTorusAffine {k K : Type u} [Field k] [Field K]
    [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- A model with connected reductive special fibre of a connected reductive group over a
nonarchimedean local field `F` contains a closed relative torus over `𝒪[F]` whose special fibre
and generic fibre are maximal tori. Its generic fibre has a cocharacter over `F` pairing
nonzero with every root of every root datum of the torus over the separable closure. -/
theorem exists_integralTorus {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : T.toGrp ⟶ M.group),
      RelativeTorus.IsTorus T.toGrp ∧ IsClosedSubgroup j ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
      IsMaximalTorus (M.genericTorusMap T j) ∧
      ∃ ν : cocharacterLattice ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T),
        ∀ (J : Type u) (P : RootDatum J
            (characterLattice ((CommGroupScheme.baseChange
              (algebraBaseMap F (SeparableClosure F))).obj
              ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T)))
            (cocharacterLattice ((CommGroupScheme.baseChange
              (algebraBaseMap F (SeparableClosure F))).obj
              ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T)))),
          IsRootDatumOf (T := (CommGroupScheme.baseChange
              (algebraBaseMap F (SeparableClosure F))).obj
              ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T))
            ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
              (M.genericTorusMap T j)) P →
          ∀ a, P.root' a (cocharacterLattice.baseChange (algebraBaseMap F (SeparableClosure F))
            ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T) ν) ≠ 0 := by
  let : Smooth G.X.hom := hG.smooth
  -- a maximal split torus of the model
  obtain ⟨S, jS, hS, hjS, hres, hgen⟩ := exists_maximalSplitTorus_of_reductive_localField hG M hM
  -- a relative maximal torus of the model containing it
  have hred : IsReductive M.group := M.isReductive_of_reductive_localField hG hM
  let : Smooth M.group.X.hom := hred.smooth
  let : HenselianLocalRing ↥𝒪[F] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  let Lc := HenselianTorusLifting.containingMaximalData (k := 𝓀[F]) IsLocalRing.residue_surjective
    jS hS hjS
  let T₀ := Lc.torus
  have hT₀ : RelativeTorus.IsTorus T₀.toGrp := Lc.relativeTorus
  let : IsAffineHom T₀.toGrp.X.hom := hT₀.isAffineHom
  let : Smooth T₀.toGrp.X.hom := hT₀.smooth
  let T : CommGroupScheme (Spec (CommRingCat.of F)) :=
    (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T₀
  let j : T.toGrp ⟶ G := M.genericTorusMap T₀ Lc.inclusion
  let s : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S ⟶ T :=
    Additive.ofMul ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map Lc.subtorusHom)
  have hsj : CommGroupScheme.groupHom s ≫ j = M.genericTorusMap S jS := by
    change (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map Lc.subtorusHom ≫
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map Lc.inclusion ≫
          M.genericIso.hom) =
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map jS ≫ M.genericIso.hom
    rw [← Category.assoc, ← Functor.map_comp, Lc.contains]
  -- a finite unramified Galois extension splitting the torus
  obtain ⟨E', hfin, hgal, hE, hunr, hsplit⟩ :=
    UnramifiedTorusSplitting.exists_finiteUnramified_isSplitTorus F T₀ hT₀
  have hAE : IsScalarTower ↥𝒪[F] (extensionIntegers F E') E' :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A := extensionIntegers F E'
  obtain ⟨I, hI, ⟨e⟩⟩ := hsplit
  let : Fintype I := Fintype.ofFinite I
  let N := M.baseChange A E'
  let i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group :=
    e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] A)).map Lc.inclusion
  have hloc : IsLocalHom (algebraMap ↥𝒪[F] A) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
      (vR := ValuativeRel.valuation F) (vS := spectralValuation F E')
  have himax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i :=
    isFibrewiseMaximalTorus_baseChange_of_residue hred Lc.inclusion Lc.closed Lc.residueMaximal e
  let eT' := genericTorusIso (K := F) T₀ A E' e
  have hgsp : N.genericSplitTorusHom i =
      CommGroupScheme.groupHom eT'.hom ≫
        (GroupScheme.baseChange (Spec.algebraMap F E')).map j :=
    genericSplitTorusHom_baseChange M T₀ A E' e Lc.inclusion
  let gT : (splitTorus.commGroupScheme (Spec (CommRingCat.of E')) I).toGrp ≅
      ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T).toGrp :=
    { hom := CommGroupScheme.groupHom eT'.hom
      inv := CommGroupScheme.groupHom eT'.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom eT'.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom eT'.inv_hom_id }
  have hNred : IsReductive N.group := hred.baseChange _
  let : Smooth N.group.X.hom := hNred.smooth
  have hgm := N.isMaximalTorus_genericSplitTorusHom i himax
  have hjE : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F E')).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E')).map j) := by
    rw [hgsp] at hgm
    have h := IsMaximalTorus.iso_comp gT.symm hgm
    rwa [Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
  have hjc : IsClosedSubgroup j := (Lc.closed.baseChange _).comp_iso M.genericIso
  have hj : IsMaximalTorus j := IsMaximalTorus.of_baseChange (K := E') hjc hjE
  refine ⟨T₀, Lc.inclusion, hT₀, Lc.closed, Lc.residueMaximal, hj, ?_⟩
  -- quasi-splitness and a regular cocharacter defined over `F`
  have hQS : IsQuasiSplit G := by
    obtain ⟨-, B, ib, hib⟩ := (henselianFiniteResidueQuasiSplit ↥𝒪[F] M.group hred).1
    have hgeo := hib.fieldPoint hred (Spec.algebraMap ↥𝒪[F] F)
    have hq : IsQuasiSplit M.genericFibre :=
      ⟨hred.isConnectedReductive_algebraMap _, _, _, hgeo⟩
    exact hq.of_iso M.genericIso.symm
  have hSF : IsSplitTorus ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp :=
    hS.baseChange _
  let C : TorusCentralizerTorusData (M.genericTorusMap S jS) :=
    { torus := T
      inclusion := j
      isTorus := (hT₀.baseChange (Spec.algebraMap ↥𝒪[F] F)).isTorus
      isClosedSubgroup := hjc
      represents := quasiSplitMaximalTorusCentralizer F G hQS T _ j (M.genericTorusMap S jS)
        (CommGroupScheme.groupHom s) hj hgen hsj }
  have hTK : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T).toGrp :=
    GaloisPinningData.isSplitTorus_separableClosure T C.isTorus
  refine ⟨C.regularCocharacter hSF, fun J P hP a => ?_⟩
  exact hP.root'_ne_zero_of_isRegularCocharacter
    (C.regularCocharacter_baseChange_isRegular (SeparableClosure F) hSF hTK) a

end Langlands.Endoscopy.Weighted.FullLevi
