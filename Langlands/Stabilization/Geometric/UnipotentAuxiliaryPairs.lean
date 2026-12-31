import Langlands.Stabilization.Geometric.UnipotentBaseCorrection
import Langlands.Stabilization.Geometric.Descent.IntegralLevels

/-! # Projection of adelic matching pairs and support of the auxiliary multiplier -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Function
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.RealizedLevels
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

namespace Realization.Auxiliary.Map

variable {C A : R.Auxiliary} (m : C.Map A)

theorem localPoints_atPlace (v : Place F) (x : AdelicGroupPoints F C.group.G) :
    m.localPoints v (((C.H.localization v).component C.index).atPlace x) =
      ((A.H.localization v).component A.index).atPlace
        (AdelicGroupPoints.map F C.group.G A.group.G m.map x) := by
  apply toPlacePoints_injective ((A.H.localization v).component A.index)
  rw [toPlacePoints_atPlace,AdelicGroupPoints.atPlace_map,← toPlacePoints_atPlace
    ((C.H.localization v).component C.index)]
  let y := ((C.H.localization v).component C.index).atPlace x
  have he : rationalPoints.map (A.localIso v).inv (m.localPoints v y) =
      rationalPoints.map ((GroupScheme.baseChange
        (GaloisPointComparison.baseMap F (AtPlace F v))).map m.map)
        (rationalPoints.map (C.localIso v).inv y) := by
    unfold localPoints
    rw [QuasiSplitAuxiliary.rationalPoints_map_map,QuasiSplitAuxiliary.rationalPoints_map_map]
    simp only [localMap,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  change A.group.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)
      (GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) A.group.G
        (rationalPoints.map (A.localIso v).inv (m.localPoints v y))) = _
  rw [he,GaloisPointComparison.baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (affinePointsTarget_naturality C.group.G m.map
    (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)) _

end Realization.Auxiliary.Map

namespace TransferSetup

variable {T T' : TransferSetup R ζ}
    (hs : Realization.Auxiliary.StronglyRegularStatement (F := F)) (m : T'.aux.Map T.aux)

local notation "U" => T'.withSource T.sourceLevels

def projectPair (v : Place F) (x : (U).Pair v) : T.Pair v where
  q := rowMap hs m v x.q
  p := x.p
  image := (image_rowMap_iff hs m v x.q x.p).mpr x.image

def projectAdelic (x : (U).AdelicPair) : T.AdelicPair where
  i := x.i
  «γ» := x.γ
  «δ» := AdelicGroupPoints.map F T'.aux.group.G T.aux.group.G m.map x.δ
  atPlace v := projectPair hs m v (x.atPlace v)
  source := x.source
  target v := by
    change m.localPoints v (x.atPlace v).q.val.2.val = _
    rw [x.target v]
    exact m.localPoints_atPlace v x.δ

def projectBase (x : (U).BasePoint) : T.BasePoint where
  toAdelicPair := projectAdelic hs m x.toAdelicPair
  rational := by
    obtain ⟨z,hz⟩ := x.rational
    refine ⟨T'.aux.group.G.affinePointsTarget m.map (CommAlgCat.of F F) z,?_⟩
    change AdelicGroupPoints.map F T'.aux.group.G T.aux.group.G m.map x.δ = _
    rw [hz]
    exact (DFunLike.congr_fun (AdelicGroupPoints.rational_naturality F T'.aux.group.G m.map) z).symm

namespace WeightedPullback

variable {m} (L : WeightedPullback m)

def multiplier (v : Place F) (x : (U).Pair v) : ℂˣ :=
  L.χ v x.q.val.2.val

theorem eventually_integral (Y : TransferData (U)) (x : (U).AdelicPair) :
    ∀ᶠ v in cofinite, (x.atPlace v).q.val.2.val ∈ (T'.target v).K () := by
  apply AdelicGroupPoints.eventually_place_of_finite F
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually Y.exceptional.eventually_cofinite_notMem,
    Sum.inr_injective.tendsto_cofinite.eventually
      (T'.aux.H.eventually_mem_integralLevels T'.aux.index x.δ)] with v hv hx
  rw [x.target]
  change ((T'.aux.H.localization (.inr v)).component T'.aux.index).atPlace x.δ ∈
    (U).targetLevels.K (.inr v) _
  rw [Y.good.targetIntegral v hv]
  have he := (T'.aux.H.mem_integralLevels T'.aux.index v _).mp hx
  rw [← toPlacePoints_atPlace ((T'.aux.H.localization (.inr v)).component T'.aux.index),
    ComponentLocalization.fromPlacePoints_toPlacePoints] at he
  exact he

theorem finite_multiplier (Y : TransferData (U)) (x : (U).AdelicPair) :
    HasFiniteMulSupport (fun v => L.multiplier v (x.atPlace v)) := by
  obtain ⟨E,hE⟩ := L.integral
  have ht : ∀ᶠ v in cofinite, L.multiplier v (x.atPlace v) = 1 := by
    filter_upwards [E.eventually_cofinite_notMem,eventually_integral Y x] with v hv hx
    exact ((hE v hv).1 _ hx).2
  exact eventually_cofinite.mp ht

end WeightedPullback
end TransferSetup

namespace Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter

variable {pair : GlobalTorusPairingFamily F S.W} {C A : R.QuasiSplitAuxiliary}
    {P : Attached pair C} {Q : Attached pair A} {h : Hom P Q}
    {e : Z.Z.toGrp ⟶ S.twist.star.G}
    {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {U : Side P ζ J} {U' : Side Q ζ J} (L : h.Cocenter) (s : TransferLevels S.G)
    (k : h.CentralMap U.central U'.central U.projection U'.projection)
    {M : S.WeilModel} (hn : M.Normalized pair) (H : L.Analytic s U U')

include hn H k in
theorem finprod_baseWeight (Y : TransferData (U.setup s)) (b : (U.setup s).BasePoint) :
    (∏ᶠ v, L.baseWeight b v) = 1 := by
  have hf : HasFiniteMulSupport (L.baseWeight b) :=
    (L.weighted s k hn H).finite_multiplier Y b.toAdelicPair
  have he : (fun V : Finset (Place F) => ∏ v ∈ V, L.baseWeight b v) =ᶠ[atTop]
      (fun _ => ∏ᶠ v, L.baseWeight b v) := by
    filter_upwards [eventually_ge_atTop hf.toFinset] with V hV
    exact (finprod_eq_prod_of_mulSupport_toFinset_subset _ hf hV).symm
  exact tendsto_nhds_unique tendsto_const_nhds ((L.baseWeight_tendsto hn b).congr' he)

end Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter
end Langlands.Endoscopy.Global
