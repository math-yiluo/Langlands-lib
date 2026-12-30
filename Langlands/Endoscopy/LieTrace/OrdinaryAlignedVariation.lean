import Langlands.Endoscopy.LieTrace.OrdinaryRowVariation
import Langlands.Endoscopy.LieTrace.OrdinaryToralImage
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization

/-! # Variation from a prescribed toral chart -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open Multiplicative
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y : Space H} {x z : Space G}
  {Y : ToralPoint (pinningDatum C.pinH) K}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

namespace OrdinaryContext

/-- A rational isomorphism of centralizers inducing a specified comparison of pinned tori. -/
structure ToralAlignment (P : OrdinaryToralChart C.pinH Y y)
    (Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z)
    (f : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus) where
  a : P.R.T ≅ Q.R.T
  comm : P.e.hom ≫ (CBC).map a.hom = f.hom ≫ Q.e.hom
  point : targetMap (CommGroupScheme.groupHom a.hom) F P.R.t = Q.R.t

namespace ToralAlignment

variable {P : OrdinaryToralChart C.pinH Y y}
  {Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z}
  {R : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) x}
  {f : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus}
  (hf : ∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ f.hom = C.ell t)

open private chart_split from Langlands.Endoscopy.LieTrace.OrdinaryToralImage

include hf in
theorem nonempty [CharZero F] [IsAlgClosed K] [IsGalois F K]
    (hp : C.HasPinnedDualGroups) (hr : ToralRegular (C.ambientCoordinates Y))
    (P : OrdinaryToralChart C.pinH Y y)
    (Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z) : Nonempty (ToralAlignment P Q f) := by
  have : IsAffineHom P.R.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus P.R.maximal
  have : IsAffineHom Q.R.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus Q.R.maximal
  obtain ⟨a, ha⟩ := (chartEquivariant P Q f hf hp hr).descend (chart_split Q)
  refine ⟨⟨a, by rw [ha, throughCharts_comp], ?_⟩⟩
  apply P.R.point_of_geometricPoint (K := K) Q.R
  rw [ha]
  exact chart_geometricPoint P Q f hf

variable (A : ToralAlignment P Q f) (B : ToralAlignment P R f)

/-- The two given charts are witnesses for admissibility. -/
def image (hf : ∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ f.hom = C.ell t) :
    C.ImageAt y z where
  Y := P.R
  Z := Q.R
  a := A.a
  admissible := by
    refine ⟨Q.g, Q.e, P.g, P.e, Q.conj, P.conj, fun t => ?_⟩
    rw [A.comm, ← Category.assoc, hf]
    rfl
  point := A.point

theorem realizesDual [IsAlgClosed K] [IsSepClosure F K]
    (hC : C.CarriesRoots) {kpt : PinnedDualTorus C.pinS} (hk : C.IsAdjustedPoint kpt)
    (r : fixedDual (torusAction F K Q.R.T))
    (hr : ∀ ν : cocharacterLattice C.pinS.toSplitPinning.torus,
      r.val (ofAdd (ν ≫ Q.e.hom)) = kpt (ofAdd ν)) :
    (A.image hf).RealizesDual kpt r := by
  obtain ⟨s, hs, -⟩ := hk.existsUnique_realizesDual hC (A.image hf)
  suffices r = s by rw [this]; exact hs
  apply Subtype.ext
  refine MonoidHom.ext fun b => ?_
  obtain ⟨ν, hν⟩ := C.ell.surjective (b.toAdd ≫ Q.e.inv)
  have he : cocharacterTransport C.pinH P.e A.a.hom ν = b.toAdd := by
    change ν ≫ P.e.hom ≫ (CBC).map A.a.hom = _
    rw [A.comm, ← Category.assoc, hf, hν, Category.assoc, Q.e.inv_hom_id, Category.comp_id]
  have hv : s.val (ofAdd (cocharacterTransport C.pinH P.e A.a.hom ν)) = kpt (ofAdd (C.ell ν)) :=
    hs P.g P.e P.conj ν
  rw [he, hν, ← hr, Category.assoc, Q.e.inv_hom_id, Category.comp_id] at hv
  exact hv.symm

/-- Comparison of the ambient tori through the endoscopic chart. -/
def comparison : R.R.T ≅ Q.R.T := B.a.symm ≪≫ A.a

theorem comparison_comm : R.e.hom ≫ (CBC).map (A.comparison B).hom = Q.e.hom := by
  rw [← cancel_epi f.hom, ← Category.assoc, ← B.comm, ← A.comm, Category.assoc,
    ← Functor.map_comp, show B.a.hom ≫ (A.comparison B).hom = A.a.hom by simp [comparison]]

theorem comparison_point : targetMap (CommGroupScheme.groupHom (A.comparison B).hom) F R.R.t =
    Q.R.t := by
  rw [← B.point, ← targetMap_comp_apply, ← groupHom_comp_groupHom,
    show B.a.hom ≫ (A.comparison B).hom = A.a.hom by simp [comparison], A.point]

theorem conjugation (t : affinePoints R.R.T.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget _ Q.R.i (CommAlgCat.of F K)
        (affinePointsTarget _ (CommGroupScheme.groupHom (A.comparison B).hom) (CommAlgCat.of F K) t) =
      Q.g * R.g⁻¹ * affinePointsTarget _ R.R.i (CommAlgCat.of F K) t * (Q.g * R.g⁻¹)⁻¹ := by
  let u := (basePoints F K R.R.T.toGrp).symm t ≫ (CommGroupScheme.groupHom R.e.inv).hom.hom
  have hu : u ≫ (CommGroupScheme.groupHom R.e.hom).hom.hom = (basePoints F K R.R.T.toGrp).symm t := by
    unfold u
    rw [Category.assoc, ← Grp.comp_hom_hom, ← groupHom_comp_groupHom,
      R.e.inv_hom_id]
    exact (congrArg ((basePoints F K R.R.T.toGrp).symm t ≫ ·) (Grp.id_hom_hom _)).trans
      (Category.comp_id _)
  have hv : basePoints F K Q.R.T.toGrp (u ≫ (CommGroupScheme.groupHom Q.e.hom).hom.hom) =
      affinePointsTarget _ (CommGroupScheme.groupHom (A.comparison B).hom) (CommAlgCat.of F K) t := by
    rw [← A.comparison_comm B]
    change basePoints F K Q.R.T.toGrp (u ≫ (CommGroupScheme.groupHom R.e.hom ≫
      (BC).map (CommGroupScheme.groupHom (A.comparison B).hom)).hom.hom) = _
    rw [Grp.comp_hom_hom, ← Category.assoc, hu, basePoints_comp_baseChange, MulEquiv.apply_symm_apply]
  have hx := R.conj u
  have hz := Q.conj u
  rw [basePoints_groupHom_comp, hu, MulEquiv.apply_symm_apply] at hx
  rw [basePoints_groupHom_comp, hv] at hz
  rw [hz, hx]
  group

theorem exists_inner [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [IsSepClosure F K] (ht : ∀ g, C.twist g = g) :
    ∃ l, C.InnerAt R.R Q.R (A.comparison B) l := by
  let a := choiceWithTorus C.sc R.R.i R.R.maximal
  obtain ⟨l, s, h⟩ := exists_coverPoints_mul_torusPoints a (Q.g * R.g⁻¹)
  refine ⟨l, fun t => ?_⟩
  rw [ht, A.conjugation B, h]
  have hc : torusPoints F K a s * torusPoints F K a t = torusPoints F K a t * torusPoints F K a s := by
    rw [← map_mul, ← map_mul, mul_comm]
  change coverPoints F K a l * torusPoints F K a s * torusPoints F K a t *
      (coverPoints F K a l * torusPoints F K a s)⁻¹ =
    coverPoints F K a l * torusPoints F K a t * (coverPoints F K a l)⁻¹
  rw [mul_assoc _ (torusPoints F K a s), hc]
  group

end ToralAlignment
end OrdinaryContext

open OrdinaryContext

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAlgClosure F K] {D : OrdinaryData G H} {kpt : PinnedDualTorus C.pinS}

/-- Variation at any prescribed ambient chart in the stable fibre of the row. -/
theorem OrdinaryGeometry.variation_at_chart (h : OrdinaryGeometry C D)
    (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1) (hp : C.HasPinnedDualGroups)
    (hk : C.IsAdjustedPoint kpt) (hy : y ∈ stableToralClass C.pinH Y)
    (hY : ToralRegular (C.ambientCoordinates Y))
    (hx : x ∈ stableToralClass C.pinS (C.ambientCoordinates Y))
    (Q : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) z)
    (r : fixedDual (torusAction F K Q.R.T))
    (hr : ∀ ν : cocharacterLattice C.pinS.toSplitPinning.torus,
      r.val (ofAdd (ν ≫ Q.e.hom)) = kpt (ofAdd ν))
    (L : LieClassPoints (Points K G) (extend K G z))
    (q : TorusH1 F K Q.R.T ≃* TorusClasses F K Q.R.T)
    (hq : IsTorusClassMap F K Q.R.T q)
    (i : RationalClasses (Points K G) (extend K G z))
    (hi : endpoint K G z (L.repr i) ∈ MulAction.orbit (rationalPoints G) x) :
    D.Δ y x = classWeight K G z Q.R.i Q.R.represents L q r⁻¹ i * D.Δ y z := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsGalois F K := IsSepClosure.isGalois
  obtain ⟨P⟩ := OrdinaryToralChart.nonempty (regular_of_ambient hp.carriesRoots hY) hy
  obtain ⟨R⟩ := OrdinaryToralChart.nonempty hY hx
  obtain ⟨f, hf⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    C.pinH.toSplitPinning.isSplitTorus C.pinS.toSplitPinning.isSplitTorus C.ell.toIntLinearEquiv
  obtain ⟨A⟩ := ToralAlignment.nonempty hf hp hY P Q
  obtain ⟨B⟩ := ToralAlignment.nonempty hf hp hY P R
  obtain ⟨l, hl⟩ := A.exists_inner B ht
  let d : C.Diagram y x := ⟨R.R, z, A.image hf, A.comparison B, l, hl, A.comparison_point B⟩
  exact h.variation ht hu hp.carriesRoots hk d r (A.realizesDual hf hp.carriesRoots hk r hr)
    L q hq i hi

end Langlands.Endoscopy.LieTrace
