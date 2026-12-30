import Langlands.Endoscopy.TorusLLC.FiniteOrdinary
import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.GroupScheme.Torus.GaloisNormSmoothnessProof
import Langlands.GroupScheme.Torus.GaloisNormRational
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.AlgebraicGeometry.PointTopology.SmoothOpenMapProof

/-! # The open norm on torus points and continuity of characters -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover TorusPointsTensorGalois
open Langlands.AlgebraicGeometry.PointTopology
open GaloisPointComparison (rationalCoeffEquiv)
open scoped CategoryTheory.MonObj _root_.Topology

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "TK" => baseChanged F K T
local notation "B" => GaloisPointComparison.baseChanged F K T.toGrp

lemma unitPoint_eq [TopologicalSpace K] (ν : cocharacterLattice TK) (x : Kˣ) :
    unitPoint F K T ν x = Lie.affineBaseChangeEquiv F K T.toGrp K (cocharacterPoint TK ν x) :=
  (Weighted.ScalarPoints.atUnit_tensor ν x).symm

variable [FiniteDimensional F K] [IsGalois F K] [IsAffine T.X.left]

/-- The norm in the affine point groups over the two fields. -/
def torusNorm : TorusPoints K TK →* TorusPoints F T :=
  (GaloisPoint.norm F K T).comp (Lie.affineBaseChangeEquiv F K T.toGrp K).toMonoidHom

section Norm

variable [LocallyOfFiniteType T.X.hom]

local instance : IsAffine (B).X.left := by
  change IsAffine (Limits.pullback T.X.hom (GaloisPointComparison.baseMap F K))
  infer_instance

local instance : LocallyOfFiniteType (B).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd T.X.hom (GaloisPointComparison.baseMap F K))
  infer_instance

local notation "ResT" => AffineWeil.groupScheme F K B

lemma torusNorm_apply (x : TorusPoints K TK) :
    torusNorm F K T x = (ResT).affinePointsTarget (GaloisNorm.norm F K T) (CommAlgCat.of F F)
      ((AffineWeil.basePointsEquiv F K B).symm x) := by
  obtain ⟨y, rfl⟩ := (rationalCoeffEquiv K B).surjective x
  change GaloisPoint.norm F K T (Lie.affineBaseChangeEquiv F K T.toGrp K
    (rationalCoeffEquiv K B y)) = _
  rw [GaloisNorm.baseChange_rationalCoeff, ← GaloisPointComparison.rationalCoeffEquiv_rationalNorm,
    ← GaloisNorm.norm_rationalPoints, GaloisPointComparison.rationalCoeffEquiv_map,
    GaloisNorm.rationalPointsEquiv_coeff]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace K] [IsTopologicalRing K] [IsModuleTopology F K]

local instance coefficientTopology {k : Type} [Field k] [TopologicalSpace k]
    (G : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of k k)) := G.affinePointsTopologicalSpace _

omit [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] in
private lemma smooth_open (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine H.X.left] (g : G ⟶ H) (hg : Smooth g.hom.hom.left) :
    IsOpenMap (G.affinePointsTarget g (CommAlgCat.of F F)) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X
  let e := rationalPointsAffineHomeomorph (R := F) G
  let f := rationalPointsAffineHomeomorph (R := F) H
  have ho : IsOpenMap (rationalPoints.map g) := smoothRationalPointOpenMap F G.X H.X g.hom.hom
  have he : ⇑(G.affinePointsTarget g (CommAlgCat.of F F)) =
      f ∘ (rationalPoints.map g) ∘ e.symm := by
    funext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    have h := GaloisPointComparison.rationalCoeffEquiv_map F g y
    rw [GaloisPointComparison.rationalCoeffEquiv_eq, GaloisPointComparison.rationalCoeffEquiv_eq] at h
    exact h.symm
  rw [he]
  exact f.isOpenMap.comp (ho.comp e.symm.isOpenMap)

theorem torusNorm_continuous_open (hs : IsSplitTorus (TK).toGrp) :
    Continuous (torusNorm F K T) ∧ IsOpenMap (torusNorm F K T) := by
  have hsm : Smooth (GaloisNorm.norm F K T).hom.hom.left :=
    GaloisNormSmoothnessProof.galoisNormSmoothness F K T hs
  let e := AffineWeil.basePointsContinuousEquiv F K B
  have h : ⇑(torusNorm F K T) =
      (ResT).affinePointsTarget (GaloisNorm.norm F K T) (CommAlgCat.of F F) ∘ e.symm :=
    funext (torusNorm_apply F K T)
  rw [h]
  exact ⟨((ResT).continuous_affinePointsTarget (CommAlgCat.of F F) (GaloisNorm.norm F K T)).comp
    e.symm.continuous,
    (smooth_open F ResT T.toGrp (GaloisNorm.norm F K T) hsm).comp e.symm.toHomeomorph.isOpenMap⟩

end Norm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace K] [IsTopologicalRing K] [IsModuleTopology F K] [LocallyOfFiniteType T.X.hom]

theorem continuous_iff_normProbe (hs : IsSplitTorus (TK).toGrp)
    {W : Type} [Group W] [TopologicalSpace W] {q : W →* Gal(K/F)}
    (r : q.ker →* Kˣ) (hr : _root_.Topology.IsQuotientMap r) (χ : TorusPoints F T →* ℂˣ) :
    Continuous χ ↔ ∀ ν, Continuous (fun n => χ (normProbe F K T r ν n)) := by
  let ψ := χ.comp (torusNorm F K T)
  have e (ν : cocharacterLattice TK) : (fun n => χ (normProbe F K T r ν n)) =
      (fun a => ψ (cocharacterPoint TK ν a)) ∘ r := by
    funext n
    exact congrArg (fun x => χ (GaloisPoint.norm F K T x)) (unitPoint_eq F K T ν (r n))
  obtain ⟨hc, ho⟩ := torusNorm_continuous_open F K T hs
  simp only [e, ← hr.continuous_iff]
  constructor
  · intro h ν
    exact (h.comp hc).comp (continuous_cocharacterPoint TK ν)
  · intro h
    have hp : Continuous ψ := by
      obtain ⟨I, _, ν, p, hp⟩ := split_points_prod TK hs
      have hψ : ⇑ψ = fun x => ∏ i, ψ (cocharacterPoint TK (ν i) (p i x)) := by
        funext x
        conv => lhs; rw [hp x, map_prod]
      rw [hψ]
      exact continuous_finsetProd _ fun i _ => (h (ν i)).comp (p i).continuous
    let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
    let : IsTopologicalGroup (TorusPoints F T) :=
      GroupScheme.affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of F F)
    apply continuous_of_continuousAt_one χ
    have he := ho.map_nhds_eq (hc.continuousAt (x := 1))
    rw [map_one] at he
    rw [ContinuousAt, Filter.Tendsto, ← he, Filter.map_map, map_one]
    have hp1 : Filter.map ψ (𝓝 1) ≤ 𝓝 (ψ 1) := hp.continuousAt
    rw [map_one] at hp1
    exact hp1

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
