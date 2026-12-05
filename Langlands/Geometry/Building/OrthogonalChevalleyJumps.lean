import Langlands.Geometry.Building.AlgebraicSL2RootCoordinatesConstruction
import Langlands.Geometry.Building.ChevalleyPinningTranslation
import Langlands.Geometry.Building.ChevalleyCoordinateJumps
import Langlands.Geometry.Building.UnitaryChevalleyDepths
import Langlands.Geometry.Building.ValuedRankOneCoordinateAssembly

/-! # Chevalley jumps in a nonmultipliable simple direction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.FieldTheory
open Langlands.Geometry.Building

namespace Langlands.GroupScheme.SplitPinning

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
private local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
private local instance : p.rootDatum.IsReduced := p.isReduced

/-- Each pinned Weyl matrix belongs to the stabilizer of the split Chevalley origin. -/
theorem rootSL2_weylMatrix_mem_chevalleyOriginStabilizer
    {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup K)
    (ω : AddValuation K (WithTop ℝ)) (order : Kˣ → ℝ)
    (horder : ∀ t : Kˣ, ω (t : K) = ((order t : ℝ) : WithTop ℝ))
    (hvalues : 3 ≤ (Set.range ω).encard)
    (x : p.NormalizedSimpleRootParametrizations) (a : p.base.support) :
    rootSL2 x a SpecialLinear.BinaryUpper.weylMatrix ∈
      p.chevalleyOriginStabilizer M ω order horder hvalues := by
  exact ⟨rootWeyl x a, p.rootWeyl_smul_chevalleyApartmentOrigin M ω order horder hvalues x a,
    rfl⟩

end Langlands.GroupScheme.SplitPinning

namespace Langlands.Geometry.Building.RootFieldCoordinatesOn

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {Z : GroupScheme (Spec (CommRingCat.of k))}
  {i i' : S.toGrp ⟶ G} {j : Z ⟶ G} {s : S.toGrp ⟶ Z} {a : characterLattice S}
  {E : Type u} [Field E] [Algebra k E]

/-- Change the split-torus inclusion of a field chart along an equality. -/
def congrInclusion (h : i = i') (R : RootFieldCoordinatesOn i j s a E) :
    RootFieldCoordinatesOn i' j s a E := h ▸ R

@[simp]
theorem coe_congrInclusion_equiv (h : i = i') (R : RootFieldCoordinatesOn i j s a E)
    (t : Multiplicative E) :
    ((R.congrInclusion h).equiv t : rationalPoints G) = R.equiv t := by
  subst i'
  rfl

end Langlands.Geometry.Building.RootFieldCoordinatesOn

namespace Langlands.Geometry.Building.AlgebraicSL2RootCoordinates

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) P.inclusion

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance
local instance : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

set_option maxHeartbeats 600000 in
/-- The positive field coordinate has the prolonged field value when the Weyl
point of the chart fixes the split Chevalley point. -/
theorem val_positive_chevalleyPoint_of_split_fixed
    {i : B.S.toGrp ⟶ G} (hi : i = B.i)
    {s : B.S.toGrp ⟶ P.torus.toGrp} (hs : s ≫ P.inclusion = i)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots i)
    (D : AlgebraicSL2RootCoordinates (Z := P.torus) i P.inclusion s a)
    (hn : D.rho SpecialLinear.BinaryUpper.weylMatrix ∈ normalizerPoints i)
    (nK : normalizerPoints (T := T_K) j_K)
    (hext : nK.val = rationalExtend k K G (D.rho SpecialLinear.BinaryUpper.weylMatrix))
    (hfix : nK • (henselianSplitChevalleyOrigin hv hH P).val =
      (henselianSplitChevalleyOrigin hv hH P).val)
    (t : D.extension) :
    (B.chevalleyPoint hv hH P hj hjc).val a (D.positive.equiv (Multiplicative.ofAdd t)) =
      henselianSeparableAddValuation v hH D.extension t := by
  subst i
  let Z := P.centralizerDatum B hj hjc s hs
  have hZ : IsTorus Z.Z := ⟨K, inferInstance, inferInstance, P.isSplitTorus_baseChange⟩
  let : IsAffineHom B.S.toGrp.X.hom := B.isMaximalSplitTorus.1.1.isAffineHom
  let : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  let : IsClosedImmersion P.inclusion.hom.hom.left := hjc
  let : IsAffine Z.Z.X.left := isAffine_of_isAffineHom P.inclusion.hom.hom.left
  have hnK := B.chevalleyPoint_smul_eq_of_splitChevalleyOrigin hv hH P hj hjc
    (D.weylNormalizer Z hZ hn) nK hext hfix
  exact D.val_positive_of_fixed Z hZ B.apartment
    (B.isOmegaCompatible.of_centralizerDatum v Z) B.isConnectedReductive B.isMaximalSplitTorus
    ha hn (IntegerValuation.isNormCalibrated_henselianSeparableAddValuation hH D.extension)
    (B.chevalleyPoint hv hH P hj hjc) hnK t

end Langlands.Geometry.Building.AlgebraicSL2RootCoordinates

namespace Langlands.GroupScheme.SimpleRootFiber

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
  (f : B.S ⟶ T) (j : T.toGrp ⟶ G)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) T
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) j
local notation "i" => CommGroupScheme.groupHom f ≫ j

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

attribute [local instance] rootsGaloisAction

variable {J : Type u} [Finite J]
  {R : RootDatum J
    (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))}
  (hR : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) R)
  (hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j))
  (hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
  [R.IsReduced]
  (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter (CommGroupScheme.groupHom f ≫ j) ν)
  [FiniteDimensional k K]
  (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
  (hi : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j))
  [IsGalois k K] (hjc : IsClosedSubgroup j) [Smooth G.X.hom]
  {a : characterLattice B.S} (ha : a ∈ simpleRelativeRoots (CommGroupScheme.groupHom f ≫ j) ν)
  [Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left]

local notation "Q" => fiberPinning k K f j hR hf hcent hT ν hν hGK hi
local notation "O" => fiberSet k K f j hR hf hcent hT ν hν hGK hi a
local notation "β" => baseRoot (S := B.S) (T := T) (G := G) k K f j hR hf hcent hT ν hν hGK hi ha

variable (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (hiEq : CommGroupScheme.groupHom f ≫ j = B.i)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- At the Chevalley point of a nonmultipliable simple fiber the extended and
ordinary levels both form the fiber field's value lattice. -/
theorem rootFieldChevalleyFiberJumps
    (hProd : SplitRelativeRootGroupProductStatement.{u})
    (aB : relativeRoots B.i) (haB : aB.val = a)
    (hNo2B : 2 • aB.val ∉ relativeRoots B.i) :
    let hj : (torusCentralizer B.i).IsRepresentedBy (Q).inclusion := by
      change (torusCentralizer B.i).IsRepresentedBy j
      rw [← hiEq]
      exact hcent
    let x := B.chevalleyPoint hv hH Q hj hjc
    let b : roots (T := T_K) (G := G_K) j_K := β
    let L : IntermediateField k K := rootOrbitField (T := T) (G := G) k K j b
    letI : Algebra.IsSeparable k L := Algebra.isSeparable_tower_bot_of_isSeparable k L K
    let c := henselianValueStep hv hH L
    ∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i aB →
      (ψ ∈ B.apartment.extendedAffineRoots ↔ ψ x ∈ valueLattice c) ∧
      (ψ ∈ B.affineRoots ↔ ψ x ∈ valueLattice c) := by
  intro hj x b L c ψ hψ
  have hRoot : HasRelativeRootSystem i :=
    ArthurRelative.hasRelativeRootSystem B.isConnectedReductive hf
  have hno2 : 2 • a ∉ relativeRoots i := by
    rw [← haB, hiEq]
    exact hNo2B
  let : Fintype O := Fintype.ofFinite _
  let D := fiberSL2Coordinates k K f j hR hf hcent hT ν hν hGK hi hjc ha hno2 hRoot hProd
  have hn := fiberSL2Coordinates_weyl k K f j hR hf hcent hT ν hν hGK hi hjc ha hno2 hRoot hProd
  let hO := fiberSet_isOrthogonal k K f j hR hf hcent hT ν hν hGK hi ha hno2
  let jQ := CategoryTheory.Functor.map (GroupScheme.baseChange bK) (Q).inclusion
  let TQ := CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) (Q).torus
  let : Mono (jQ : TQ.toGrp ⟶ G_K).hom.hom.left := (Q).isMaximalTorus_baseChange.2.1.mono
  have hext : rationalExtend k K G (D.rho SpecialLinear.BinaryUpper.weylMatrix) =
      SplitPinning.orbitSL2 k K (Q).pinning (Q).rootMaps O hO
        (fun _ => SpecialLinear.BinaryUpper.weylMatrix) := by
    unfold D fiberSL2Coordinates
    dsimp only
    rw [SplitPinning.rationalExtend_fieldSL2]
    congr 1
    funext a
    exact map_weylMatrix _
  let ω := henselianSeparableAddValuation v hH K
  let order : Kˣ → ℝ := fun t => (henselianUnitsOrder v hH K t).toAdd
  have horder := henselianUnitsOrder_coe v hH K
  have hvalues := three_le_encard_range_henselianSeparableAddValuation v hH K hv
  have hstab : SplitPinning.orbitSL2 k K (Q).pinning (Q).rootMaps O hO
      (fun _ => SpecialLinear.BinaryUpper.weylMatrix) ∈
      (Q).pinning.chevalleyOriginStabilizer (Q).pinning.chevalleyGroup ω order horder hvalues := by
    rw [SplitPinning.orbitSL2_apply, Langlands.Algebra.RankOneRelation.prodHom,
      Subgroup.noncommPiCoprod_apply]
    apply Subgroup.noncommProd_mem
    intro a _
    exact (Q).pinning.rootSL2_weylMatrix_mem_chevalleyOriginStabilizer
      (Q).pinning.chevalleyGroup ω order horder hvalues (Q).rootMaps a
  obtain ⟨n, hfix, heq⟩ := hstab
  let nK : normalizerPoints (T := TQ) jQ :=
    ⟨n.val, SplitPinning.mem_normalizerPoints_baseChange_of_pinning k K j (Q).pinning (Q).torusIso
      (Q).inclusion_eq n.property⟩
  have hfixK := (Q).chevalleyOrigin_smul_eq_of_pinning (Q).pinning.chevalleyGroup
    ω order horder hvalues n nK rfl hfix
  have haR : a ∈ relativeRoots i := by
    rw [← haB, hiEq]
    exact aB.property
  have hdepth := D.val_positive_chevalleyPoint_of_split_fixed hv hH B Q hj hjc hiEq rfl
    haR hn nK (heq.trans hext.symm) hfixK
  let C : RootFieldCoordinatesOn B.i j (CommGroupScheme.groupHom f) a D.extension :=
    D.positive.congrInclusion hiEq
  rcases aB with ⟨aB, haBR⟩
  change aB = a at haB
  subst aB
  have hstep : henselianValueStep hv hH D.extension = c := by rfl
  rw [← hstep]
  exact B.rootFieldAffineJumps hv hH ⟨a, haBR⟩ C hNo2B x
    (fun t => by simpa only [C, RootFieldCoordinatesOn.coe_congrInclusion_equiv] using hdepth t) hψ

end Langlands.GroupScheme.SimpleRootFiber

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

open SimpleRootFiber

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "bK" => algebraBaseMap k K
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) P.inclusion
local notation "f" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "F" => rootOrbitField k K P.inclusion

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

attribute [local instance] rootsGaloisAction

set_option maxHeartbeats 1800000 in
/-- The extended and ordinary levels in a nonmultipliable direction lifting to
a simple root are the root-field value lattice at the supplied Chevalley point. -/
theorem rootFieldChevalleyJumps_of_simpleRoot
    (hProd : SplitRelativeRootGroupProductStatement.{u})
    (t : P.pinning.base.support) (a : relativeRoots B.i)
    (ht : P.simpleRoot t ∈ rootRestrictionFiber k K P.inclusion f a.val)
    (ha : a.val ∈ RelativeRoot.indivisibleRoots B.i)
    (hno2 : 2 • a.val ∉ relativeRoots B.i)
    (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm B.i a) :
    let c := henselianValueStep hv hH (F (P.simpleRoot t))
    let x := B.chevalleyPoint hv hH P hj hjc
    (ψ ∈ B.apartment.extendedAffineRoots ↔ ψ x ∈ valueLattice c) ∧
    (ψ ∈ B.affineRoots ↔ ψ x ∈ valueLattice c) := by
  let j := P.inclusion
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcomp : CommGroupScheme.groupHom f ≫ j = B.i := torusCentralizerFactor_comp B.i hj
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j) :=
    hcomp.symm ▸ B.isMaximalSplitTorus
  have hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j :=
    hcomp.symm ▸ hj
  have hT := P.isSplitTorus_baseChange
  have hi := P.isMaximalTorus_baseChange
  have hGK : IsConnectedReductive G_K :=
    B.isConnectedReductive.baseChange_of_algebraicExtension (K := K)
  let : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left := hi.2.1.mono
  let : Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left := hf.isSplitSubtorus.mono
  obtain ⟨J, hJ, R, hR, hred⟩ := rootDatumExistence K G_K hGK T_K hT j_K hi
  let : Finite J := hJ
  let : R.IsReduced := hred
  have hRoot : HasRelativeRootSystem (CommGroupScheme.groupHom f ≫ j) :=
    ArthurRelative.hasRelativeRootSystem B.isConnectedReductive hf
  have haInd : a.val ∈ RelativeRoot.indivisibleRoots (CommGroupScheme.groupHom f ≫ j) :=
    hcomp.symm ▸ ha
  obtain ⟨ν, hν, haν⟩ := RelativeRoot.exists_isGenericCocharacter_mem_simpleRelativeRoots
    (CommGroupScheme.groupHom f ≫ j) hRoot hf.1.1 haInd
  let Q := fiberPinning k K f j hR hf hcent hT ν hν hGK hi
  obtain ⟨s, hs⟩ : (P.simpleRoot t).val ∈ Set.range R.root := by
    rw [hR.2.1]
    exact (P.simpleRoot t).property
  have hfs : restrictCharacter k K f hf.1.1 (R.root s) = a.val := by
    rw [restrictCharacter_eq_iff, hs]
    exact ht
  obtain ⟨q, _, hq⟩ := exists_mem_fiberSet k K f j hR hf hcent hT ν hν hGK hi haν s hfs
  have hqeq : (Q.simpleRoot q).val = (P.simpleRoot t).val := by
    change characterLattice.congr (Iso.refl _) (R.root q.val) = (P.simpleRoot t).val
    simpa only [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp, hq] using hs
  let base := baseRoot k K f j hR hf hcent hT ν hν hGK hi haν
  have htOrbit : P.simpleRoot t ∈ MulAction.orbit (K ≃ₐ[k] K) base := by
    rw [baseRoot_orbit k K f j hR hf hcent hT ν hν hGK hi hjc haν]
    exact ht
  obtain ⟨σ, hσ⟩ := htOrbit
  have hstep : henselianValueStep hv hH (F (P.simpleRoot t)) =
      henselianValueStep hv hH (F base) := hσ ▸
    henselianValueStep_rootOrbitField_smul j hH hv σ base
  obtain ⟨w, hw, n, hn⟩ := P.exists_chevalleyPoint_vadd_and_mem_valueLattice hv hH B
    Q rfl (by rfl) hj hj hjc hjc t q hqeq a.val ht
  let c := henselianValueStep hv hH (F (P.simpleRoot t))
  let x := B.chevalleyPoint hv hH P hj hjc
  change (n : ℝ) * c = eval B.S a.val w at hn
  have jumps := rootFieldChevalleyFiberJumps (B := B) k K f j hR hf hcent hT ν hν hGK hi
    hjc haν hv hH hcomp hProd a rfl hno2 ψ hψ
  change (ψ ∈ B.apartment.extendedAffineRoots ↔
      ψ (B.chevalleyPoint hv hH Q hj hjc) ∈ valueLattice (henselianValueStep hv hH (F base))) ∧
    (ψ ∈ B.affineRoots ↔
      ψ (B.chevalleyPoint hv hH Q hj hjc) ∈ valueLattice (henselianValueStep hv hH (F base))) at jumps
  have hshift : ψ (B.chevalleyPoint hv hH Q hj hjc) = ψ x + (n : ℝ) * c := by
    rw [hw, AffineMap.map_vadd, hψ]
    change eval B.S a.val w + ψ x = ψ x + (n : ℝ) * c
    rw [← hn, add_comm]
  rw [hshift, ← hstep] at jumps
  have hlat : ψ x + (n : ℝ) * c ∈ valueLattice c ↔ ψ x ∈ valueLattice c := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m - n, by push_cast; linear_combination hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + n, by push_cast; linear_combination hm⟩
  exact ⟨jumps.1.trans hlat, jumps.2.trans hlat⟩

end Langlands.Geometry.Building.IntegerValuationBuildingData
