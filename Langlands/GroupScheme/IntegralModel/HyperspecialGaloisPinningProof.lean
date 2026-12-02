import Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement
import Langlands.GroupScheme.IntegralModel.HyperspecialMaximalSplitTorus
import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.GroupScheme.IntegralModel.UnramifiedSpectralIntegers
import Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres
import Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting
import Langlands.GroupScheme.IntegralModel.IntegralGaloisRootPinning
import Langlands.GroupScheme.IntegralModel.IntegralTorusInversion
import Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.SpectralIntegralPointAction
import Langlands.GroupScheme.Torus.HenselianContainingMaximal
import Langlands.GroupScheme.Reductive.LocalSplitRootSpaces
import Langlands.GroupScheme.Reductive.AffinePinnedIsomorphismTheoremProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.RelativeLevi.HenselianQuasiSplitProof
import Langlands.GroupScheme.RelativeLevi.BorelTransport
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Proof: Galois-stable pinnings and an integral pinned torus-inverting automorphism -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.LocalGalois Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.IntegralModel

local instance hyperspecialGaloisPinningProofNormedField (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    NontriviallyNormedField F :=
  localNormedField F

local instance hyperspecialGaloisPinningProofUltrametric (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    IsUltrametricDist F :=
  localNormedField_ultrametric F

local instance hyperspecialGaloisPinningProofComplete (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    CompleteSpace F :=
  localNormedField_complete F

local instance hyperspecialGaloisPinningProofHasExtension (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] :
    (ValuativeRel.valuation F).HasExtension (spectralValuation F L) :=
  UnramifiedTorusSplitting.spectralValuation_hasExtension F L

local instance hyperspecialGaloisPinningProofIntegerAlgebra (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] :
    Algebra ↥𝒪[F] (extensionIntegers F L) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := spectralValuation F L)

local instance hyperspecialGaloisPinningProofAffine {k K : Type u} [Field k] [Field K]
    [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- **Galois-stable pinnings and an integral pinned torus-inverting automorphism of a
hyperspecial model.** -/
theorem hyperspecialGaloisPinning : HyperspecialGaloisPinningStatement.{u} := by
  intro F _ _ _ _ G hG M hM
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  -- a maximal split torus of the model
  obtain ⟨S, jS, hS, hjS, hres, hgen⟩ := exists_maximalSplitTorus_of_reductive_localField hG M hM
  refine ⟨S, jS, hS, hjS, hres, hgen, ?_⟩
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
  refine ⟨T, j, s, hsj, ?_⟩
  -- a finite unramified Galois extension splitting the torus
  obtain ⟨E', hfin, hgal, hE, hunr, hsplit⟩ :=
    UnramifiedTorusSplitting.exists_finiteUnramified_isSplitTorus F T₀ hT₀
  have hAE : IsScalarTower ↥𝒪[F] (extensionIntegers F E') E' :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨E', extensionIntegers F E', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hAE, inferInstance, hfin, hgal,
    fun x => spectralIntegerRange_intersection (F := F) E' x, ?_⟩
  let A := extensionIntegers F E'
  -- the integral split maximal torus over `A`
  obtain ⟨I, hI, ⟨e⟩⟩ := hsplit
  let : Fintype I := Fintype.ofFinite I
  let N := M.baseChange A E'
  let i : splitTorus (Spec (CommRingCat.of A)) I ⟶ N.group :=
    e.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] A)).map Lc.inclusion
  have hic : IsClosedSubgroup i := IsClosedSubgroup.iso_comp e.symm (Lc.closed.baseChange _)
  have hloc : IsLocalHom (algebraMap ↥𝒪[F] A) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
      (vR := ValuativeRel.valuation F) (vS := spectralValuation F E')
  have himax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i :=
    isFibrewiseMaximalTorus_baseChange_of_residue hred Lc.inclusion Lc.closed Lc.residueMaximal e
  have hNred : IsReductive N.group := hred.baseChange _
  let : Smooth N.group.X.hom := hNred.smooth
  obtain ⟨J, P, hP, hlines⟩ := localSplitDataOfFibrewiseMaximalTorus A N.group hNred I i hic himax
  have : Finite J := hP.finite
  -- the generic fibre of the torus and its root datum
  let eT' := genericTorusIso (K := F) T₀ A E' e
  have hgsp : N.genericSplitTorusHom i =
      CommGroupScheme.groupHom eT'.hom ≫
        (GroupScheme.baseChange (Spec.algebraMap F E')).map j :=
    genericSplitTorusHom_baseChange M T₀ A E' e Lc.inclusion
  let PE := genericRootDatum (K := F) T₀ A E' e P
  have hPE := isRootDatumOf_genericRootDatum M T₀ A E' e Lc.inclusion hP
  have : PE.IsReduced := genericRootDatum_isReduced M T₀ A E' e Lc.inclusion hP
  have hGE : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F E')).obj G) :=
    connectedReductiveFieldExtensionStatement F E' G hG
  let gT : (splitTorus.commGroupScheme (Spec (CommRingCat.of E')) I).toGrp ≅
      ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T).toGrp :=
    { hom := CommGroupScheme.groupHom eT'.hom
      inv := CommGroupScheme.groupHom eT'.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom eT'.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom eT'.inv_hom_id }
  have hTE : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T).toGrp :=
    IsSplitTorus.of_iso gT.symm (isSplitTorus_splitTorus I)
  have hgm := N.isMaximalTorus_genericSplitTorusHom i himax
  have hjE : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F E')).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F E')).map j) := by
    rw [hgsp] at hgm
    have h := IsMaximalTorus.iso_comp gT.symm hgm
    rwa [Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
  have hjc : IsClosedSubgroup j := (Lc.closed.baseChange _).comp_iso M.genericIso
  have hj : IsMaximalTorus j := IsMaximalTorus.of_baseChange (K := E') hjc hjE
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
  let ν₀ := C.regularCocharacter hSF
  have hreg := C.regularCocharacter_baseChange_isRegular E' hSF hTE
  have hν : ∀ a, PE.root' a (cocharacterLattice.baseChange (algebraBaseMap F E') T ν₀) ≠ 0 :=
    hPE.root'_ne_zero_of_isRegularCocharacter hreg
  have hν' : ∀ a,
      PE.root' a (cocharacterLattice.baseChange (algebraBaseMap F E') T (-ν₀)) ≠ 0 := by
    intro a
    rw [map_neg, map_neg, neg_ne_zero]
    exact hν a
  let Dp := GaloisCompatiblePinningData.ofRegularCocharacter j hPE ν₀ hν hGE hTE hjE
  let Dm := GaloisCompatiblePinningData.ofRegularCocharacter j hPE (-ν₀) hν' hGE hTE hjE
  -- the simple roots of `-ν₀` are the negatives of those of `ν₀`
  have hnegroot : ∀ k : J, PE.root (PE.reflectionPerm k k) = -PE.root k := fun k => by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hposneg : ∀ k : J,
      Dm.pinning.base.IsPos (PE.reflectionPerm k k) ↔ Dp.pinning.base.IsPos k := by
    intro k
    rw [GaloisCompatiblePinningData.ofRegularCocharacter_isPos,
      GaloisCompatiblePinningData.ofRegularCocharacter_isPos, hnegroot]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact Iff.rfl
  have hsupp : ∀ k : J, k ∈ (negBase Dp.pinning.base).support ↔ k ∈ Dm.pinning.base.support := by
    intro k
    rw [mem_negBase_support]
    have h := RootDatum.mem_support_iff_of_neg PE Dp.pinning.base Dm.pinning.base
      (fun k => PE.reflectionPerm k k) hnegroot (fun k => negIndex_negIndex PE k) hposneg
      (PE.reflectionPerm k k)
    have hk : PE.reflectionPerm (PE.reflectionPerm k k) (PE.reflectionPerm k k) = k :=
      negIndex_negIndex PE k
    rw [hk] at h
    exact h.symm
  -- integral structure: uniformizer, Lie lattice and integral root generators
  obtain ⟨hdvr, ϖ, hϖ, c₀, hc₀⟩ :=
    UnramifiedTorusSplitting.exists_uniformizer_of_arithmeticUnramified F E' hunr
  have hϖk : ∀ σ : E' ≃ₐ[F] E', σ (algebraMap A E' ϖ) = algebraMap A E' ϖ := by
    intro σ
    change σ (ϖ : E') = (ϖ : E')
    rw [hc₀]
    exact σ.commutes c₀
  have hNsmooth : N.IsSmooth := hNred.smooth
  let X0 : ∀ α : J, CommRingCat.of A ≃ₗ[CommRingCat.of A]
      splitTorus.exponentWeightSpace I N.group i (P.root α) := fun α => (hlines α).some.symm
  let x : J → Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F E')).obj G)
      (CommRingCat.of E')) := fun α =>
    GenericLie.equiv A _ (N.lieMap (X0 α 1 : N.LieModule))
  have hxw : ∀ α : J,
      x α ∈ weightSpace ((GroupScheme.baseChange (algebraBaseMap F E')).map j) (PE.root α) := by
    intro α
    have h1 := N.lieMap_mem_weightSpace_genericSplitTorusHom i (P.root α) (X0 α 1).property
    have h2 := mem_weightSpace_precomp_torus_hom
      (S := splitTorus.commGroupScheme (Spec (CommRingCat.of E')) I)
      (S' := (CommGroupScheme.baseChange (algebraBaseMap F E')).obj T)
      (N.genericSplitTorusHom i) (splitTorus.exponentCharacter _ I (P.root α)) eT'.inv h1
    have hc : CommGroupScheme.groupHom eT'.inv ≫ N.genericSplitTorusHom i =
        (GroupScheme.baseChange (algebraBaseMap F E')).map j := by
      rw [hgsp, ← Category.assoc]
      change CommGroupScheme.groupHom (eT'.inv ≫ eT'.hom) ≫ _ = _
      rw [Iso.inv_hom_id]
      exact Category.id_comp _
    have hmem : ∀ (f g : ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T).toGrp ⟶
        (GroupScheme.baseChange (algebraBaseMap F E')).obj G), f = g →
        ∀ (y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F E')).obj G)
          (CommRingCat.of E'))) (χ : characterLattice
            ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T)),
          y ∈ weightSpace f χ → y ∈ weightSpace g χ := by
      rintro f g rfl y χ h
      exact h
    have h3 := hmem _ _ hc _ _ h2
    have hroot : PE.root α = eT'.inv ≫ splitTorus.exponentCharacter _ I (P.root α) := by
      change characterLattice.congr eT' ((CoordinateRootDatum.fieldRealization E' P).root α) = _
      rw [CoordinateRootDatum.fieldRealization_root]
      rfl
    rw [hroot]
    exact h3
  have hx0 : ∀ α, x α ≠ 0 := by
    intro α h
    have h1 : N.lieMap (X0 α 1 : N.LieModule) = 0 :=
      (GenericLie.equiv A ((GroupScheme.baseChange (Spec.algebraMap F E')).obj G)).injective
        (h.trans (LinearEquiv.map_zero _).symm)
    have h2 : (X0 α 1 : N.LieModule) = 0 :=
      N.lieMap_injective (h1.trans (LinearMap.map_zero _).symm)
    have h3 : X0 α 1 = 0 := Subtype.ext h2
    exact one_ne_zero ((X0 α).map_eq_zero_iff.mp h3)
  have hxs : ∀ (α : J) (c : E'),
      (GenericLie.equiv A _).symm (c • x α) ∈ N.lieLattice ↔
        c ∈ Set.range (algebraMap A E') := by
    intro α c
    rw [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply]
    constructor
    · exact mem_range_of_smul_lieMap_mem_lieLattice N hNsmooth i (P.root α) (X0 α) c
    · rintro ⟨r, hr⟩
      rw [← hr, algebraMap_smul]
      exact ⟨r • (X0 α 1 : N.LieModule), LinearMap.map_smul N.lieMap r _⟩
  have hΛ : ∀ (σ : E' ≃ₐ[F] E') (y : GenericLie A ((GroupScheme.baseChange
        (algebraBaseMap F E')).obj G)), y ∈ N.lieLattice →
      (GenericLie.equiv A _).symm
        (Lie.baseChangeGaloisEquiv F E' G σ (GenericLie.equiv A _ y)) ∈ N.lieLattice := by
    rintro σ _ ⟨Z, rfl⟩
    exact ⟨M.coefficientConjugateLie A E' (UnramifiedTorusSplitting.integerGaloisEquiv F E' σ) Z,
      M.lieMap_coefficientConjugateLie A E' _ σ
        (UnramifiedTorusSplitting.algebraMap_comp_integerGaloisEquiv F E' σ) Z⟩
  -- rescaled Galois-compatible pinnings by integral generators
  obtain ⟨qp, up, hqpv, hqpg⟩ := RootPinning.exists_integral_galoisCompatible
    Dp.pinning.pinning Dp.action Dp.rootVectors_compatible ϖ hϖ hϖk N.lieLattice hΛ
    (fun a => x a.1) (fun a => hxw a.1) (fun a => hx0 a.1) (fun a c => hxs a.1 c)
  obtain ⟨qm, um, hqmv, hqmg⟩ := RootPinning.exists_integral_galoisCompatible
    Dm.pinning.pinning Dm.action Dm.rootVectors_compatible ϖ hϖ hϖk N.lieLattice hΛ
    (fun a => x a.1) (fun a => hxw a.1) (fun a => hx0 a.1) (fun a c => hxs a.1 c)
  -- the integral bases and pinnings
  let eqv : RootPairing.Equiv PE P :=
    ((torusTransportRootDatumEquiv eT' (CoordinateRootDatum.fieldRealization E' P)).comp
      (CoordinateRootDatum.fieldRealizationEquiv E' P)).symm
  let bI : P.Base := Dp.pinning.base.map eqv
  have hbI : ∀ k : J, k ∈ bI.support ↔ k ∈ Dp.pinning.base.support := by
    intro k
    have : DecidableEq J := Classical.decEq J
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain rfl : a = k := h
      exact ha
    · intro h
      exact ⟨k, h, rfl⟩
  have hnegI : ∀ k : J, k ∈ (negBase bI).support ↔ k ∈ Dm.pinning.base.support := by
    intro k
    rw [mem_negBase_support, hbI, ← hsupp, mem_negBase_support]
    rfl
  let Xint : ∀ a : bI.support, CommRingCat.of A ≃ₗ[CommRingCat.of A]
      splitTorus.exponentWeightSpace I N.group i (P.root a) := fun a =>
    (LinearEquiv.smulOfUnit (up ⟨a.1, (hbI a.1).mp a.2⟩)).trans (X0 a.1)
  let Yint : ∀ a : (negBase bI).support, CommRingCat.of A ≃ₗ[CommRingCat.of A]
      splitTorus.exponentWeightSpace I N.group i (P.root a) := fun a =>
    (LinearEquiv.smulOfUnit (um ⟨a.1, (hnegI a.1).mp a.2⟩)).trans (X0 a.1)
  -- the pinned integral automorphism negating the root datum
  obtain ⟨φ, ⟨⟨τ, hτ, hτchar⟩, hφLie⟩, -⟩ := affinePinnedIsomorphismTheorem A N.group N.group
    hNred hNred I I i i J J P P hic himax hP hlines hic himax hP hlines bI (negBase bI) Xint Yint
    (negEquiv P) (fun j' => mem_negBase_support)
  have hτneg : τ.hom = CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme _ I)) := by
    apply splitTorus.eq_neg_of_pointsEquiv τ.hom
    intro U y m
    have h := hτchar U y m
    simpa [negEquiv] using h
  have hiφ : i ≫ φ.hom =
      CommGroupScheme.groupHom (-𝟙 (splitTorus.commGroupScheme _ I)) ≫ i := by
    rw [hτ, hτneg]
  let ψ := N.genericAut φ
  have hψT := N.genericSplitTorusHom_comp_genericAut φ i hiφ
  -- the field pinnings
  let p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F E')).obj G) :=
    { Dp.pinning with pinning := qp }
  let Y : RootPinning p.inclusion p.rootDatum (negBase p.base) :=
    { trivialization := fun a => qm.trivialization ⟨a.1, (hsupp a.1).mp a.2⟩ }
  refine ⟨p, Dp.torusIso, Y, ψ, Dp.inclusion_eq, ?_, ?_, ?_, ?_, ⟨N.isoOfAut φ⟩⟩
  · -- Galois compatibility of `p`
    intro σ a
    exact ⟨Dp.action σ a, hqpg σ a⟩
  · -- Galois compatibility of `Y`
    intro σ a
    refine ⟨⟨(Dm.action σ ⟨a.1, (hsupp a.1).mp a.2⟩).1,
      (hsupp _).mpr (Dm.action σ ⟨a.1, (hsupp a.1).mp a.2⟩).2⟩, ?_⟩
    exact hqmg σ ⟨a.1, (hsupp a.1).mp a.2⟩
  · -- `ψ` inverts the torus
    have hjE' : (GroupScheme.baseChange (algebraBaseMap F E')).map j =
        CommGroupScheme.groupHom eT'.inv ≫ N.genericSplitTorusHom i := by
      rw [hgsp, ← Category.assoc]
      change _ = CommGroupScheme.groupHom (eT'.inv ≫ eT'.hom) ≫ _
      rw [Iso.inv_hom_id]
      exact (Category.id_comp _).symm
    change (GroupScheme.baseChange (algebraBaseMap F E')).map j ≫ ψ.hom =
      CommGroupScheme.groupHom (-𝟙 ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj T)) ≫
        (GroupScheme.baseChange (algebraBaseMap F E')).map j
    rw [hjE', Category.assoc, hψT]
    simp only [← Category.assoc]
    congr 1
    change CommGroupScheme.groupHom (eT'.inv ≫ (-𝟙 _)) =
      CommGroupScheme.groupHom ((-𝟙 _) ≫ eT'.inv)
    rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
  · -- the differential of `ψ` sends the pinning of `b` to that of `-b`
    intro a
    have hma : a.1 ∈ (negBase bI).support := (hnegI a.1).mpr ((hsupp a.1).mp a.2)
    let a' : (negBase bI).support := ⟨a.1, hma⟩
    have hkb : P.reflectionPerm a.1 a.1 ∈ bI.support := mem_negBase_support.mp hma
    have hL : Lie.targetMapLinear φ.hom (CommRingCat.of A)
        (Xint ⟨P.reflectionPerm a.1 a.1, hkb⟩ 1).val = (Yint a' 1).val := hφLie a'
    have hp : p.pinning.rootVector (ChevalleyData.negSimple a) =
        GenericLie.equiv A _ (N.lieMap (Xint ⟨P.reflectionPerm a.1 a.1, hkb⟩ 1 : N.LieModule)) := by
      change qp.rootVector ⟨P.reflectionPerm a.1 a.1, (hbI _).mp hkb⟩ = _
      refine (hqpv _).trans ?_
      exact (N.equiv_lieMap_smulOfUnit_trans _ (X0 (P.reflectionPerm a.1 a.1))
        (up ⟨P.reflectionPerm a.1 a.1, (hbI _).mp hkb⟩)).symm
    have hy : Y.rootVector a =
        GenericLie.equiv A _ (N.lieMap (Yint a' 1 : N.LieModule)) := by
      change qm.rootVector ⟨a.1, (hsupp a.1).mp a.2⟩ = _
      refine (hqmv _).trans ?_
      exact (N.equiv_lieMap_smulOfUnit_trans _ (X0 a.1)
        (um ⟨a.1, (hsupp a.1).mp a.2⟩)).symm
    have hfin : Lie.targetMapLinear (N.genericAut φ).hom (CommRingCat.of E')
        (GenericLie.equiv A _ (N.lieMap (Xint ⟨P.reflectionPerm a.1 a.1, hkb⟩ 1 : N.LieModule))) =
        GenericLie.equiv A _ (N.lieMap (Yint a' 1 : N.LieModule)) :=
      (N.genericAut_targetMapLinear_lieMap φ _).trans
        (congrArg (fun Z => GenericLie.equiv A _ (N.lieMap Z)) hL)
    exact ((congrArg (Lie.targetMapLinear (N.genericAut φ).hom (CommRingCat.of E')) hp).trans
      hfin).trans hy.symm

end Langlands.GroupScheme.IntegralModel
