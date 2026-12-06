import Langlands.Geometry.Building.QuasiSplitPinnedFactorization
import Langlands.Geometry.Building.SplitTowerRebasedExtension

/-! # Comparison of quasi-split scalar extension with split lifts -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

/-- In a torus representing the centralizer of the building's split maximal
torus, the canonical factor is the largest split subtorus. -/
theorem IntegerValuationBuildingData.centralizerFactor_isLargestSplitSubtorus
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ G}
    (hj : (torusCentralizer B.i).IsRepresentedBy j) (hjc : IsClosedSubgroup j) :
    IsLargestSplitSubtorus (A := B.S) (H := T) (torusCentralizerFactor B.i hj) := by
  let : IsAffineHom T.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have h : IsMaximalSplitTorus (torusCentralizerFactor B.i hj ≫ j) :=
    (torusCentralizerFactor_comp B.i hj).symm ▸ B.isMaximalSplitTorus
  exact (h.of_comp hjc).isLargestSplitSubtorus

variable {k ℓ F E : Type u} [Field k] [Field ℓ] [Field F] [Field E]
  [Algebra k ℓ] [Algebra k F] [Algebra k E] [Algebra ℓ F] [Algebra ℓ E] [Algebra F E]
  [IsScalarTower k ℓ F] [IsScalarTower k ℓ E] [IsScalarTower k F E] [IsScalarTower ℓ F E]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k F] [IsGalois k F]
  [FiniteDimensional ℓ F] [IsGalois ℓ F] [IsGalois k E] [IsGalois ℓ E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k F G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

local notation "T₀" => P.torus
local notation "j₀" => P.inclusion
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) T₀
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k F)) T₀
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T₀
local notation "TℓE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℓ E)) Tℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "G_F" => baseChanged k F G
local notation "G_E" => baseChanged k E G
local notation "GℓE" => baseChanged ℓ E Gℓ
local notation "jℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ)) j₀
local notation "j_F" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k F)) j₀ :
  CommGroupScheme.toGrp T_F ⟶ G_F)
local notation "j_E" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k E)) j₀ :
  CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "jℓF" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ F)) jℓ
local notation "jℓE" => (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ E)) jℓ :
  CommGroupScheme.toGrp TℓE ⟶ GℓE)
local notation "eF" => torusTowerIso k ℓ F T₀
local notation "pF" => Iso.symm (towerBaseChangeIso k ℓ F G)
local notation "sqF" => towerBaseChangeIso_square k ℓ F j₀
local notation "eE" => torusTowerIso k ℓ E T₀
local notation "pE" => Iso.symm (towerBaseChangeIso k ℓ E G)
local notation "sqE" => towerBaseChangeIso_square k ℓ E j₀
local notation "vℓ" => henselianExtensionValuation hv hH ℓ
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "vF" => henselianExtensionValuation hv hH F
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ T₀)
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "sℓ" => (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ Tℓ)
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "θ" => quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa

private instance affineE : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance
private instance affineℓ : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k ℓ))
  infer_instance
private instance monoF : Mono (j_F).hom.hom.left := by
  let : IsClosedImmersion (j_F).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

set_option maxHeartbeats 850000 in
/-- The finite separable scalar extension commutes with any two Galois scalar
lifts into a common split apartment at the matching normalizations. -/
theorem quasiSplitFiniteSeparableExtension_comp_splitLifts
    [hmF : Mono (jℓF).hom.hom.left] [hmE : Mono (j_E).hom.hom.left]
    [hmℓE : Mono (jℓE).hom.hom.left]
    [Finite (relativeRoots (T := T_E) j_E)] [Finite (relativeRoots (T := TℓE) jℓE)]
    [LocallyOfFiniteType (Gℓ).X.hom]
    {w : Valuation E (WithZero (Multiplicative ℤ))}
    (A : @KPApartmentData E _ T_E G_E j_E hmE affineE (IntegerValuation.order w))
    (hA : @KPApartmentData.GaloisStable k E _ _ _ T₀ G _ j₀ hmE (IntegerValuation.order w) A)
    (hTE : IsSplitTorus (T_E).toGrp) (hmaxE : IsMaximalTorus (T := T_E) j_E)
    (hTℓE : IsSplitTorus (TℓE).toGrp) (hmaxℓE : IsMaximalTorus (T := TℓE) jℓE)
    {n : ℕ} (hn : 0 < n)
    (horder : ∀ t : Fˣ,
      IntegerValuation.order w (Units.map (algebraMap F E).toMonoidHom t) =
        (n : ℝ) * IntegerValuation.order vF t)
    (hnontrivial : ∃ t : Fˣ, IntegerValuation.order vF t ≠ 0)
    (M : B.ReducedBuilding → A.ReducedBuilding)
    (N : C.ReducedBuilding → (A.transport eE pE sqE).ReducedBuilding)
    (hM : @IsGaloisScalarExtension k _ E _ _ v w G _ T₀ j₀ hmE B s A
      (n * henselianRamificationIndex hv hH F) M)
    (hN : @IsGaloisScalarExtension ℓ _ E _ _ vℓ w Gℓ affineℓ Tℓ jℓ hmℓE C sℓ
      (A.transport eE pE sqE) (n * henselianRamificationIndex hvℓ hHℓ F) N)
    (x : B.ReducedBuilding) :
    N ((θ).embedding x) = A.reducedBuildingTransportEquiv eE pE sqE (M x) := by
  let : IsAffineHom (T₀).toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType (T₀).toGrp.X.hom := hjc.locallyOfFiniteType
  let hjcℓ := baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
  let : IsAffineHom (Tℓ).toGrp.X.hom := hjcℓ.isAffineHom
  let : LocallyOfFiniteType (Tℓ).toGrp.X.hom := hjcℓ.locallyOfFiniteType
  have hGE := connectedReductiveFieldExtensionStatement k E G B.isConnectedReductive
  have hGℓE := connectedReductiveFieldExtensionStatement ℓ E Gℓ C.isConnectedReductive
  obtain ⟨H, hLift, hfac⟩ :=
    quasiSplitFiniteSeparableExtension_exists_pinned_factorization hv hH P B hj hjc C a ha hCa
  obtain ⟨α, J, hα, hJ, hJs, hdir, hinj⟩ := KPApartmentData.exists_splitTower_scalarExtension
    (j := j₀) P.pinning.isConnectedReductive P.isSplitTorus_baseChange P.isMaximalTorus_baseChange
    (Nat.cast_pos.mpr hn) horder hnontrivial (D) A
  have hSource := isGaloisScalarExtension_comp_splitTower (D) A hA P.isSplitTorus_baseChange
    n α J hα hJ hJs hdir hinj B s _ _
    (B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH P hj hjc)
  have hTarget := isGaloisScalarExtension_comp_rebased_splitTower (D) A hA
    P.isSplitTorus_baseChange (P.baseChangeTower ℓ).isSplitTorus_baseChange
    n α J hα hJ hJs hdir hinj C sℓ _ H hLift
  let Jℓ := A.reducedBuildingTransportEquiv eE pE sqE ∘ J ∘
    ((D).reducedBuildingTransportEquiv eF pF sqF).symm
  have hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    B.centralizerFactor_isLargestSplitSubtorus hj hjc
  have hsℓ : IsLargestSplitSubtorus (CommGroupScheme.groupHom sℓ) :=
    C.centralizerFactor_isLargestSplitSubtorus hjℓ hjcℓ
  have hM' := @IntegerValuationBuildingData.eq_of_isGaloisScalarExtension
    k E _ _ _ _ G _ _ T₀ _ _ v B j₀ s hmE _ hs hTE w A hGE hmaxE
    (n * henselianRamificationIndex hv hH F)
    (Nat.mul_pos hn ((henselianRamificationIndex_spec hv hH F).1))
    M (J ∘ B.pinnedGaloisBuildingExtension hv hH P hj hjc) hM hSource
  have hN' := @IntegerValuationBuildingData.eq_of_isGaloisScalarExtension
    ℓ E _ _ _ _ Gℓ affineℓ _ Tℓ _ _ vℓ C jℓ sℓ hmℓE _ hsℓ hTℓE w
    (A.transport eE pE sqE) hGℓE hmaxℓE (n * henselianRamificationIndex hvℓ hHℓ F)
    (Nat.mul_pos hn ((henselianRamificationIndex_spec hvℓ hHℓ F).1))
    N (Jℓ ∘ H) hN hTarget
  exact (congrFun hN' ((θ).embedding x)).trans
    ((congrArg Jℓ (hfac x)).trans
      ((congrArg (fun y => A.reducedBuildingTransportEquiv eE pE sqE (J y))
          (Equiv.symm_apply_apply ((D).reducedBuildingTransportEquiv eF pF sqF)
            (B.pinnedGaloisBuildingExtension hv hH P hj hjc x))).trans
        (congrArg (A.reducedBuildingTransportEquiv eE pE sqE) (congrFun hM' x).symm)))

end Langlands.Geometry.Building
