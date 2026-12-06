import Langlands.Geometry.Building.PinnedApartmentRestriction
import Langlands.Geometry.Building.TowerRestrictedApartmentFixedness
import Langlands.Geometry.Building.SplitTowerExtensionComposition
import Langlands.Geometry.Building.UnramifiedScalarExtension
import Langlands.GroupScheme.Rational.CentralizerCompatiblePinning
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # Fixedness of a pinned lift through a normal intermediate field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.GroupScheme.SU3Root
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

private def integerOrderHom {F : Type u} [Field F]
    (w : Valuation F (WithZero (Multiplicative ℤ))) : Fˣ →* Multiplicative ℝ :=
  (Int.castAddHom ℝ).toMultiplicative.comp (IntegerValuation.orderUnits w)

private theorem normalizedOrder_nontrivial_on_base {K E : Type u}
    [Field K] [Field E] [Algebra K E] [Algebra.IsSeparable K E] [FiniteDimensional K E]
    {vK : Valuation K (WithZero (Multiplicative ℤ))} (hvK : Function.Surjective vK)
    (hHK : HenselianLocalRing vK.valuationSubring) :
    ∃ t : Kˣ, (integerOrderHom (henselianExtensionValuation hvK hHK E)
      (Units.map (algebraMap K E).toMonoidHom t)).toAdd ≠ 0 := by
  obtain ⟨t, ht⟩ := hvK (WithZero.exp (-1 : ℤ))
  have ht0 : t ≠ 0 := vK.ne_zero_iff.mp (ht ▸ WithZero.exp_ne_zero)
  refine ⟨Units.mk0 t ht0, ?_⟩
  change IntegerValuation.order (henselianExtensionValuation hvK hHK E) _ ≠ 0
  rw [IntegerValuation.order, IntegerValuation.orderUnits_toAdd]
  change ((-WithZero.log (henselianExtensionValuation hvK hHK E (algebraMap K E t)) : ℤ) : ℝ) ≠ 0
  rw [henselianExtensionValuation_algebraMap, ht, ← WithZero.exp_nsmul, WithZero.log_exp]
  have hr : 0 < henselianRamificationIndex hvK hHK E :=
    (henselianRamificationIndex_spec hvK hHK E).1
  simp [hr.ne']

set_option maxHeartbeats 450000 in
/-- Choose compatible pinning data on the prescribed presentation of the
centralizer of the building's maximal split torus. -/
abbrev centralizerCompatiblePinning {K E : Type u}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom]
    {vK : Valuation K (WithZero (Multiplicative ℤ))} (BK : IntegerValuationBuildingData vK H)
    {A : CommGroupScheme (Spec (CommRingCat.of K))} {a : A.toGrp ⟶ H}
    (hA : IsTorus A.toGrp) (hrep : (torusCentralizer BK.i).IsRepresentedBy a)
    (hjc : IsClosedSubgroup a)
    (hAE : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap K E)).obj A).toGrp) :
    GaloisCompatiblePinningData K E H :=
  let C : TorusCentralizerTorusData BK.i := ⟨A, a, hA, hjc, hrep⟩
  C.galoisCompatiblePinningData BK.isMaximalSplitTorus.isSplitSubtorus.1
    BK.isConnectedReductive rootDatumExistence hAE

section PinnedChart

variable {F M : Type u} [Field F] [Field M] [Algebra F M] [IsGalois F M]
  [FiniteDimensional F M] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [Smooth H.X.hom] [LocallyOfFiniteType H.X.hom]
  {v : Valuation F (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (B : IntegerValuationBuildingData v H) (Q : GaloisCompatiblePinningData F M H)
  (hrep : (torusCentralizer B.i).IsRepresentedBy Q.inclusion)
  (hclosed : IsClosedSubgroup Q.inclusion)

omit [Smooth H.X.hom] in
private theorem pinnedChart_fixed (y : B.Apartment) (τ : M ≃ₐ[F] M) :
    let z := B.pinnedApartmentExtension hv hH Q hrep hclosed y
    RootFunctionFamily.galoisAction F M Q.torus H τ z.val = z.val := by
  have hy : B.pinnedApartmentExtension hv hH Q hrep hclosed y ∈
      Set.range (B.pinnedApartmentExtension hv hH Q hrep hclosed) := Set.mem_range_self y
  rw [B.range_pinnedApartmentExtension hv hH Q hrep hclosed] at hy
  exact hy τ

end PinnedChart

section CentralizerChart

variable {F M : Type u} [Field F] [Field M] [Algebra F M] [IsGalois F M]
  [FiniteDimensional F M] {H : GroupScheme (Spec (CommRingCat.of F))}
  [hAffine : IsAffineHom H.X.hom] [hSmooth : Smooth H.X.hom] [hFinite : LocallyOfFiniteType H.X.hom]
  {v : Valuation F (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (B : IntegerValuationBuildingData v H)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ H}
  (hA : IsTorus A.toGrp) (hrep : (torusCentralizer B.i).IsRepresentedBy a)
  (hclosed : IsClosedSubgroup a)

local notation "f" => algebraBaseMap F M
local notation "A_M" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange f) A
local notation "H_M" => baseChanged F M H
local notation "a_M" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange f) a : CommGroupScheme.toGrp A_M ⟶ H_M)

private instance chartAffine : IsAffineHom (H_M).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom f)
  infer_instance

private instance chartSmooth : Smooth (H_M).X.hom := by
  change Smooth (Limits.pullback.snd H.X.hom f)
  infer_instance

set_option maxHeartbeats 450000 in
private def centralizerSplitApartment (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v H)
    (hA : IsTorus A.toGrp) (hrep : (torusCentralizer B.i).IsRepresentedBy a)
    (hclosed : IsClosedSubgroup a) (hAM : IsSplitTorus (A_M).toGrp)
    [hMono : Mono (a_M).hom.hom.left] :
    @KPApartmentData M _ A_M H_M a_M hMono chartAffine
      (fun t => (integerOrderHom (henselianExtensionValuation hv hH M) t).toAdd) :=
  normalizedSplitChevalleyApartment hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM)

set_option maxHeartbeats 450000 in
private def centralizerSplitChart (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v H)
    (hA : IsTorus A.toGrp) (hrep : (torusCentralizer B.i).IsRepresentedBy a)
    (hclosed : IsClosedSubgroup a) (hAM : IsSplitTorus (A_M).toGrp)
    [Mono (a_M).hom.hom.left] :
    B.Apartment → (centralizerSplitApartment (M := M) hv hH B hA hrep hclosed hAM).Apartment :=
  B.pinnedApartmentExtension hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed

set_option maxHeartbeats 450000 in
omit [Smooth H.X.hom] in
private theorem centralizerSplitChart_fixed (hAM : IsSplitTorus (A_M).toGrp)
    [hMono : Mono (a_M).hom.hom.left]
    (y : B.Apartment) (τ : M ≃ₐ[F] M) :
    let z := @centralizerSplitChart F M _ _ _ _ _ H hAffine hFinite v A a
      hv hH B hA hrep hclosed hAM hMono y
    RootFunctionFamily.galoisAction F M A H τ z.val = z.val :=
  @pinnedChart_fixed F M _ _ _ _ _ H hAffine hFinite v hv hH B
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed y τ

set_option maxHeartbeats 450000 in
private theorem centralizerSplitChart_restrict (hAM : IsSplitTorus (A_M).toGrp)
    [hMono : Mono (a_M).hom.hom.left]
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := A_M) a_M)
    (y : B.Apartment) (χ : characterLattice B.S) (g : rationalPoints H) :
    let z := @centralizerSplitChart F M _ _ _ _ _ H hAffine hFinite v A a
      hv hH B hA hrep hclosed hAM hMono y
    @torusRestrictedRootFunctionFamily M _ ((CommGroupScheme.baseChange f).obj B.S)
      A_M H_M a_M chartAffine hMono z.val chartSmooth
      (B.isMaximalSplitTorus.isSplitSubtorus.1.baseChange f) hAM hOpp z.isValuation
      ((CommGroupScheme.baseChange f).map (Additive.ofMul (torusCentralizerFactor B.i hrep)))
      (characterLattice.baseChange f B.S χ) (rationalExtend F M H g) =
    scaleTop (henselianRamificationIndex hv hH M : ℝ) (y.val χ g) :=
  @pinnedApartmentExtension_restrict_value F M _ _ _ _ _ H hAffine hSmooth hFinite v
    hv hH (B.centralizerCompatiblePinning hA hrep hclosed hAM) B hrep hclosed hOpp y χ g

/-- A normalized pinned lift, with its chart, point action, and restriction law. -/
structure CentralizerPinnedChart (hAM : IsSplitTorus (A_M).toGrp)
    [hMono : Mono (a_M).hom.hom.left] where
  apartment : @KPApartmentData M _ A_M H_M a_M hMono chartAffine
    (fun t => (integerOrderHom (henselianExtensionValuation hv hH M) t).toAdd)
  chart : B.Apartment → apartment.Apartment
  embedding : B.ReducedBuilding ↪ apartment.ReducedBuilding
  embedding_chart (y : B.Apartment) :
    embedding (B.apartmentMap y) = apartment.apartmentMap (chart y)
  equivariant (g : rationalPoints H) (y : B.ReducedBuilding) :
    embedding (g • y) = rationalExtend F M H g • embedding y
  chart_vadd (y : B.Apartment) (z : V B.S) :
    chart ((rootAnnihilator B.i).mkQ z +ᵥ y) =
      (rootAnnihilator a_M).mkQ ((henselianRamificationIndex hv hH M : ℝ) •
        scalarExtensionDirection M (Additive.ofMul (torusCentralizerFactor B.i hrep)) z) +ᵥ chart y
  fixed (y : B.Apartment) (τ : M ≃ₐ[F] M) :
    RootFunctionFamily.galoisAction F M A H τ (chart y).val = (chart y).val
  restrict_value (hOpp : RelativeRoot.HasOppositeFactorPairs (T := A_M) a_M)
    (y : B.Apartment) (χ : characterLattice B.S) (g : rationalPoints H) :
    @torusRestrictedRootFunctionFamily M _ ((CommGroupScheme.baseChange f).obj B.S)
      A_M H_M a_M chartAffine hMono (chart y).val chartSmooth
      (B.isMaximalSplitTorus.isSplitSubtorus.1.baseChange f) hAM hOpp (chart y).isValuation
      ((CommGroupScheme.baseChange f).map (Additive.ofMul (torusCentralizerFactor B.i hrep)))
      (characterLattice.baseChange f B.S χ) (rationalExtend F M H g) =
    scaleTop (henselianRamificationIndex hv hH M : ℝ) (y.val χ g)

set_option maxHeartbeats 450000 in
/-- The pinned lift on a prescribed torus representing the centralizer. -/
def normalizedCentralizerChart (hAM : IsSplitTorus (A_M).toGrp)
    [hMono : Mono (a_M).hom.hom.left] :
    CentralizerPinnedChart (M := M) hv hH B hrep hAM where
  apartment := @centralizerSplitApartment F M _ _ _ _ _ H hAffine hFinite v A a
    hv hH B hA hrep hclosed hAM hMono
  chart := @centralizerSplitChart F M _ _ _ _ _ H hAffine hFinite v A a
    hv hH B hA hrep hclosed hAM hMono
  embedding := B.pinnedGaloisBuildingExtension hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed
  embedding_chart := B.pinnedGaloisBuildingExtension_apartment hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed
  equivariant := B.pinnedGaloisBuildingExtension_smul hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed
  chart_vadd := B.pinnedApartmentExtension_mk_vadd hv hH
    (B.centralizerCompatiblePinning hA hrep hclosed hAM) hrep hclosed
  fixed := @centralizerSplitChart_fixed F M _ _ _ _ _ H hAffine hFinite v
    hv hH B A a hA hrep hclosed hAM hMono
  restrict_value := @centralizerSplitChart_restrict F M _ _ _ _ _ H hAffine hSmooth hFinite v
    hv hH B A a hA hrep hclosed hAM hMono

omit [LocallyOfFiniteType H.X.hom] in
/-- The normalized lift has the defining properties of Galois scalar extension. -/
theorem CentralizerPinnedChart.isGaloisScalarExtension
    {hAM : IsSplitTorus (A_M).toGrp} [hMono : Mono (a_M).hom.hom.left]
    (P : CentralizerPinnedChart (M := M) hv hH B hrep hAM) :
    @IsGaloisScalarExtension F _ M _ _ v (henselianExtensionValuation hv hH M)
      H hAffine A a hMono B (Additive.ofMul (torusCentralizerFactor B.i hrep))
      P.apartment (henselianRamificationIndex hv hH M) P.embedding :=
  ⟨torusCentralizerFactor_comp B.i hrep, P.equivariant,
    P.chart, P.embedding_chart, P.chart_vadd, P.fixed⟩

end CentralizerChart

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {j : T.toGrp ⟶ G}

local notation "b" => algebraBaseMap k K
local notation "c" => algebraBaseMap K E
local notation "d" => algebraBaseMap k E
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "T_KE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange c) T_K
local notation "G_K" => baseChanged k K G
local notation "G_E" => baseChanged k E G
local notation "G_KE" => baseChanged K E G_K
local notation "j_K" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange b) j : CommGroupScheme.toGrp T_K ⟶ G_K)
local notation "j_E" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange d) j : CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "j_KE" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange c) j_K : CommGroupScheme.toGrp T_KE ⟶ G_KE)

private instance affineIntermediate : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance smoothIntermediate : Smooth (G_K).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance affineDirect : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance

local notation "e" => torusTowerIso k K E T
local notation "p" => towerBaseChangeIso k K E G

set_option maxHeartbeats 500000 in
/-- A normalized pinned lift is fixed over the ground field whenever the point
over the normal intermediate field satisfies invariance on restricted characters. -/
theorem pinnedApartmentExtension_tower_galoisFixed
    [hfiniteType : LocallyOfFiniteType (G_K).X.hom] [FiniteDimensional K E]
    [IsGalois K E] [Normal k K]
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    [hm : Mono (j_E).hom.hom.left] [hm' : Mono (j_KE).hom.hom.left]
    [Finite (relativeRoots (T := T_KE) j_KE)]
    {vK : Valuation K (WithZero (Multiplicative ℤ))}
    (hvK : Function.Surjective vK) (hHK : HenselianLocalRing vK.valuationSubring)
    (BK : @IntegerValuationBuildingData K _ vK G_K affineIntermediate)
    (hT : IsTorus (T_K).toGrp)
    (hrep : (torusCentralizer BK.i).IsRepresentedBy j_K) (hjc : IsClosedSubgroup j_K)
    (hTKE : IsSplitTorus (T_KE).toGrp)
    (hs : IsLargestSplitSubtorus (A := BK.S) (H := T_K) (torusCentralizerFactor BK.i hrep))
    (hTE : IsSplitTorus (T_E).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (hstable : let ω := integerOrderHom (henselianExtensionValuation hvK hHK E)
      ∀ A : @KPApartmentData E _ T_E G_E j_E hm affineDirect (fun t => (ω t).toAdd),
        @KPApartmentData.GaloisStable k E _ _ _ T G _ j hm (fun t => (ω t).toAdd) A)
    (y : BK.Apartment) (hy : y.val.IsFixedOnRestrictedCharacters (T := T)
      (Additive.ofMul (torusCentralizerFactor BK.i hrep)))
    (σ : E ≃ₐ[k] E) :
    let chart := @normalizedCentralizerChart K E _ _ _ _ _ G_K affineIntermediate smoothIntermediate
      hfiniteType vK hvK hHK BK T_K j_K hT hrep hjc hTKE hm'
    let ξ := @RootFunctionFamily.transportEquiv E _ T_KE T_E G_KE G_E
      (Iso.symm e) (Iso.symm (Iso.symm p)) (chart.chart y).val
    RootFunctionFamily.galoisAction k E T G σ ξ = ξ := by
  intro chart
  clear_value chart
  intro ξ
  let r : ℝ := henselianRamificationIndex hvK hHK E
  let w := henselianExtensionValuation hvK hHK E
  let ω := integerOrderHom w
  let s : BK.S ⟶ T_K := Additive.ofMul (torusCentralizerFactor BK.i hrep)
  let φ : RootFunctionFamily BK.S G_K := ⟨fun a g => scaleTop r (y.val a g)⟩
  have hφ : φ.IsFixedOnRestrictedCharacters (T := T) s := by
    intro τ χ n a a' hn ha ha' g
    exact congrArg (scaleTop r) (hy τ χ n a a' hn ha ha' g)
  exact @KPApartmentData.galoisFixed_transport_of_intermediate_restriction
    k K E _ _ _ _ _ _ _ _ _ _ G _ _ T _ _ BK.S j hm hm' _ BK.i s
    hs (torusCentralizerFactor_comp BK.i hrep) hT
    hTE hTKE hOpp hOppTower ω (normalizedOrder_nontrivial_on_base (E := E) hvK hHK)
    chart.apartment hstable (chart.chart y) (chart.fixed y) φ hφ
    (chart.restrict_value hOppTower y) σ

end Langlands.Geometry.Building.IntegerValuationBuildingData
