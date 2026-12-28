import Langlands.Endoscopy.Weighted.DiagramCompactTorusProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyExpProof
import Langlands.Endoscopy.Weighted.DiagramRemovalProof
import Langlands.Endoscopy.Weighted.DiagramSupport

/-! # Rational logarithms in a compact matching frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace DiagramNormInverse
variable {S U W : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom] [IsAffineHom W.toGrp.X.hom]
  {β : Aut S.toGrp} {n : ℕ} {w : W.toGrp ⟶ S.toGrp} {π : S.toGrp ⟶ U.toGrp}
  (N : DiagramNormInverse β n w π)

/-- Exponentiate after lifting by the inverse differential. The bound
on the quotient torus suffices, since the inverse is a divided norm. -/
theorem lift_exponential (hu : IsTorus U.toGrp) (hb : WaldspurgerGroupBound F U.toGrp)
    (hn : 0 < n) (hc : (residueChar F).Coprime n)
    {Y : Additive (lieKernel U.toGrp F)} {u : rationalPoints U.toGrp}
    (hy : IsTopNilpotent U.toGrp Y) (he : IsLieExponential U.toGrp Y u) :
    IsTopNilpotent W.toGrp (N.j Y) ∧
      ∃ a : rationalPoints W.toGrp, IsLieExponential W.toGrp (N.j Y) a ∧
        rationalPoints.map (w ≫ π) a = u := by
  let h := localExponential F U.toGrp hu.isConnectedReductive_of_fieldSplitting hb
  have ht := DiagramIsogenyExp.isTopNilpotent_inv_smul hy hc
  obtain ⟨b, hbe⟩ := ((h.1 _ ht).1).exists
  have hj : N.j Y = Lie.targetMapLinear N.r F ((n : F)⁻¹ • Y) := by
    rw [map_smul, ← N.inverse, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hnatur := (exponentialNaturality F W.toGrp).1 U.toGrp N.r
  have ha : IsLieExponential W.toGrp (N.j Y) (rationalPoints.map N.r b) := by
    rw [hj]
    exact hnatur.2.1 _ _ hbe
  refine ⟨hj.symm ▸ hnatur.1 _ ht, _, ha, ?_⟩
  apply (h.1 Y hy).1.unique _ he
  have hq := ((exponentialNaturality F U.toGrp).1 W.toGrp (w ≫ π)).2.1 _ _ ha
  rw [← N.forward] at hq
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hq

end DiagramNormInverse

namespace DiagramFrame
open Langlands.Endoscopy.Weighted.Unramified
attribute [local instance] diagramTopology
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
variable {D : DiagramReference F} (P : DiagramFrame D)
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} (I : DiagramJordan D gamma)

local instance affineS : IsAffineHom P.S.toGrp.X.hom :=
  P.maxS.1.isConnectedReductive_of_fieldSplitting.isAffineHom
local instance affineU : IsAffineHom P.U.toGrp.X.hom :=
  P.maxU.1.isConnectedReductive_of_fieldSplitting.isAffineHom
local instance affineW : IsAffineHom P.W.toGrp.X.hom :=
  P.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
local instance affineH : IsAffineHom D.H.X.hom := D.redH.isAffineHom

/-- Rational exponential coordinates on the endoscopic torus and its
connected fixed cover, for a frame with no integral model condition. -/
structure Logarithm where
  period : ℕ
  positive : 0 < period
  tame : (residueChar F).Coprime period
  power : P.β ^ period = 1
  norm : DiagramNormInverse P.β period P.w P.π
  u : rationalPoints P.U.toGrp
  image : twistRationalMap F D.H (rationalPoints.map P.b u) = I.unipotent
  Y : Additive (lieKernel P.U.toGrp F)
  nilpotent : IsTopNilpotent P.U.toGrp Y
  exponential : IsLieExponential P.U.toGrp Y u
  a : rationalPoints P.W.toGrp
  lift_nilpotent : IsTopNilpotent P.W.toGrp (norm.j Y)
  lift_exp : IsLieExponential P.W.toGrp (norm.j Y) a
  projects : rationalPoints.map (P.w ≫ P.π) a = u

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}

/-- Every compact match admits these coordinates in its own frame,
including in the absence of an unramified diagram. -/
theorem exists_logarithm (hb : WaldspurgerGroupBound F D.H) (h : P.Joins O gamma δ) :
    Nonempty (P.Logarithm I) := by
  have : Smooth D.H.X.hom := D.redH.smooth
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : IsAffine P.U.toGrp.X.left := isAffine_of_isAffineHom P.U.toGrp.X.hom
  have hU : WaldspurgerGroupBound F P.U.toGrp := hb.of_closedSubgroup P.maxU.2.1
  obtain ⟨x, -, hx, -⟩ := ((diagramRemoval O _).2 _ _ I.product I.commute I.compact
    I.centralizer I.rational I.top I.torsion).1 P δ h
  have him : I.unipotent ∈ (affinePointsTarget P.U.toGrp P.b 𝔸).range := by
    rw [← Category.assoc, DiagramGeometricClassProof.affinePointsTarget_comp] at hx
    exact ⟨_, hx⟩
  obtain ⟨u, hu, hi⟩ := DiagramCompactTorusProof.exists_rational_unipotent
    P.maxU.2.1 him I.rational I.top
  obtain ⟨Y, ⟨hY, he⟩, -⟩ := (localExponential F P.U.toGrp
    P.maxU.1.isConnectedReductive_of_fieldSplitting hU).2 u hu
  obtain ⟨n, hn, hpn, hθ⟩ := O.tame
  have hβ := DiagramRemovalProof.pow_eq_one_of_restrict P.f P.s₀ P.maxS₀.2.1 D.θ P.β P.restrict hθ
  obtain ⟨N⟩ := diagramFixedIsogeny P.maxS.1 P.maxU.1 P.torus P.β n hn hβ P.w P.π
    P.fixed P.quotient
  obtain ⟨hnil, a, ha, hq⟩ := N.lift_exponential P.maxU.1 hU hn hpn hY he
  exact ⟨n, hn, hpn, hβ, N, u, hi, Y, hY, he, a, hnil, ha, hq⟩

variable {P I}

/-- The two Lie coordinates are independent of all choices in this
frame, including the common period used for the norm. -/
theorem Logarithm.unique (M N : P.Logarithm I) (hb : WaldspurgerGroupBound F D.H) :
    M.Y = N.Y ∧ M.norm.j M.Y = N.norm.j N.Y := by
  have : Smooth D.H.X.hom := D.redH.smooth
  have : IsAffine P.U.toGrp.X.left := isAffine_of_isAffineHom P.U.toGrp.X.hom
  have hu : M.u = N.u := by
    apply (DiagramCompactTorusProof.isEmbedding_twistRationalMap (F := F)
      (G := P.U.toGrp)).injective
    apply DiagramGeometricClassProof.affinePointsTarget_injective (K := SeparableClosure F)
      P.b P.maxU.2.1
    rw [← DiagramIsogenyExp.twistRationalMap_map, ← DiagramIsogenyExp.twistRationalMap_map,
      M.image, N.image]
  have h := localExponential F P.U.toGrp P.maxU.1.isConnectedReductive_of_fieldSplitting
    (hb.of_closedSubgroup P.maxU.2.1)
  have he := M.exponential
  rw [hu] at he
  have hY := (h.2 N.u ((h.1 N.Y N.nilpotent).2 _ N.exponential)).unique
    ⟨M.nilpotent, he⟩ ⟨N.nilpotent, N.exponential⟩
  refine ⟨hY, M.norm.j.symm.injective ?_⟩
  rw [LinearEquiv.symm_apply_apply, hY]
  have hq := M.norm.forward.trans N.norm.forward.symm
  exact ((LinearMap.congr_fun hq _).trans (N.norm.j.symm_apply_apply N.Y)).symm

end DiagramFrame
end Langlands.Endoscopy.Weighted
