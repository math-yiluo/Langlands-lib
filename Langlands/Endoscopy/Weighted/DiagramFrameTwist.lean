import Langlands.Endoscopy.Weighted.DiagramFrameFactor
import Langlands.Endoscopy.Weighted.DiagramFixedSubtorusProof
import Langlands.Endoscopy.Weighted.DescentConnectedCentralizerProof
import Langlands.Endoscopy.Weighted.DiagramTwistedPointProof

/-! # The neutral centralizer of the torsion point of an arbitrary matching frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame
open GroupScheme CharZeroLocalField GaloisPointComparison
open Langlands.Endoscopy.Weighted.Unramified
open DiagramGeometricClassProof DiagramRemovalProof DiagramTwistedPointProof

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] diagramTopology affineS affineU affineW affineH Logarithm.affineG

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "s₁" => affinePointsTarget P.S.toGrp P.s 𝔸
local notation "k₀" => affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom ≫ P.s₀) 𝔸

/-- The action of a diagram point on the rational torus, after undoing
both the torus translation and the geometric conjugation. -/
theorem Joins.ad_torus (h : P.Joins O gamma δ) (x : affinePoints P.S.toGrp 𝔸) :
    B.ad δ ((s₁) x) = (s₁) (affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸 x) := by
  obtain ⟨-, -, a, rfl, -⟩ := h
  let g := P.Gsc.affinePointsTarget (P.l ≫ P.j) 𝔸 P.g₁
  let β := affinePointsTarget P.S.toGrp P.β.asIso.hom 𝔸
  have ht (t : affinePoints P.S.toGrp 𝔸) : (k₀) t = g * (s₁) t * g⁻¹ := by
    have hf := DiagramTorsionCoordinate.conjugatesTori_apply P.first t
    rw [first_points] at hf
    rw [affinePointsTarget_comp, hf]
  have hβ : B.ad O.δ ((k₀) x) = (k₀) (β x) := by
    rw [show B.ad O.δ ((k₀) x) = _ from DFunLike.congr_fun O.action ((k₀) x)]
    unfold β
    rw [← affinePointsTarget_comp, ← affinePointsTarget_comp, P.restrict]
  have hc : (k₀) a * (k₀) (β x) = (k₀) (β x) * (k₀) a := by
    rw [← map_mul, ← map_mul, points_mul_comm P.S a]
  rw [DescentConnectedCentralizer.ad_conj_apply, ← ht x, B.ad_left,
    MulEquiv.trans_apply, MulAut.conj_apply, hβ, hc, mul_inv_cancel_right, ht,
    mul_assoc g, inv_mul_cancel_left, inv_mul_cancel_right]

/-- The rational torsion point and the fixed torus inside its neutral
centralizer. Only the origin is required to act on the integral model. -/
structure ResidualTwist (P : DiagramFrame D) (O : DiagramOrigin Z B) (eta : X) where
  twist : HyperspecialTwistData D.M B
  origin : twist.origin = B.left O.x O.δ
  base : twist.base = eta
  red : IsConnectedReductive twist.D
  restrict : P.s ≫ twist.α.asIso.hom = P.β.asIso.hom ≫ P.s
  a : P.W.toGrp ⟶ twist.D
  square : a ≫ twist.i = P.w ≫ P.s
  maximal : IsMaximalTorus a

/-- Realize the rational action, then take connected fixed points in the
Levi and the torus and compare the two using the frame centralizer. -/
theorem Joins.exists_twist (h : P.Joins O gamma δ) (hb : WaldspurgerGroupBound F D.G)
    (ht : DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ δ)) :
    Nonempty (P.ResidualTwist O δ) := by
  have hr := (LeviRealization.rational_iff_mem_coset O δ).mp h.2.1
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hr
  let α : Aut D.G := Aut.of (O.originAut.asIso ≪≫ D.G.innerIso y)
  have hα : (B.ad δ).toMonoidHom = D.G.affinePointsTarget α.asIso.hom 𝔸 := by
    rw [← hy]
    exact action_coordinate O.originAction y
  have had : adjointHom (diagramTwistedCoordinate B O.δ δ) = B.ad δ := by
    rw [diagramTwistedCoordinate, adjointHom_inl_mul_inr]
    have hh : B.left ((B.chart O.δ).symm δ) O.δ = δ := (B.chart O.δ).apply_symm_apply δ
    exact (B.ad_left O.δ _).symm.trans (congrArg B.ad hh)
  obtain ⟨m, hm, hp, hmδ⟩ := ht
  have : Smooth D.G.X.hom := D.redG.smooth
  have hαm : α ^ m = 1 := DiagramTwistedPointProof.aut_pow_eq_one _ α hα (by
    rw [← had, ← map_pow, hmδ, map_one])
  obtain ⟨⟨E, inc, hinc⟩, hfix⟩ := primeToFixed F D.G D.redG hb α m hm hp hαm
  obtain ⟨hic, hE, -⟩ := hfix E inc hinc
  have hS := P.maxS.1.isConnectedReductive_of_fieldSplitting
  have : Smooth P.S.toGrp.X.hom := hS.smooth
  have : Mono P.s.hom.hom := P.maxS.2.1.mono_overHom
  have hs : P.s ≫ α.asIso.hom = P.β.asIso.hom ≫ P.s := by
    apply hom_ext_sepClosure
    intro x
    rw [points_comp, points_comp, ← hα]
    exact h.ad_torus x
  have hβm := DiagramFixedSubtorusProof.aut_pow_eq_one P.s hs hαm
  have hWS := CentralizerModelReduction.waldspurgerGroupBound_of_isClosedSubgroup P.s P.maxS.2.1 hb
  have hw := ((primeToFixed F P.S.toGrp hS hWS P.β m hm hp hβm).2 _ _ P.fixed).1
  have : ConnectedSpace P.W.toGrp.X.left := P.fixed.1
  obtain ⟨a, ha⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed hinc (P.w ≫ P.s)
    (by rw [Category.assoc, hs, ← Category.assoc, P.fixed.comp_eq])
  have hmax := DiagramFixedSubtorusProof.isMaximalTorus_lift hinc hic P.maxS.2.1 hs
    P.fixed hw P.torus ha P.centralizer
  exact ⟨{
    twist := {
      origin := B.left O.x O.δ
      base := δ
      rational := ⟨_, ⟨y, rfl⟩, hy⟩
      β := O.originAut
      originAction := O.originAction
      extendsOrigin := O.integral
      α := α
      action := hα
      m := m
      pos := hm
      tame := hp
      power := hαm
      D := E
      i := inc
      neutral := hinc }
    origin := rfl
    base := rfl
    red := hE
    restrict := hs
    a := a
    square := ha
    maximal := hmax }⟩

theorem Logarithm.exists_twist (L : P.Logarithm I) (hb : WaldspurgerGroupBound F D.G)
    (h : P.Joins O gamma δ) : Nonempty (P.ResidualTwist O (L.residual B δ)) :=
  (L.joins h).exists_twist hb (L.torsion h)

end Langlands.Endoscopy.Weighted.DiagramFrame
