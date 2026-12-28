import Langlands.Endoscopy.Weighted.DiagramFrameAverage
import Langlands.Endoscopy.Weighted.DiagramCommonClasses

/-! # Intersected hyperspecial models based at any surviving twist -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {y z : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω

namespace HyperspecialTwistData

/-- Change the base of the parametrization to a transported point.
The integral origin and the unit stay fixed. -/
structure Rebase (T : HyperspecialTwistData M B) (y : G.affinePoints 𝔸) where
  mem : y ∈ twistLocus Γ ⊤ T.I
  twist : HyperspecialTwistData M B
  origin : twist.origin = T.origin
  base : twist.base = B.conj y⁻¹ T.base
  neutral : twist.N = T.N.map (MulAut.conj y).toMonoidHom
  large : twist.I = T.I.map (MulAut.conj y).toMonoidHom
  closed : IsClosedSubgroup twist.i
  red : IsConnectedReductive twist.D
  extendsBase : twist.base ∈ twist.unit → ∃ f : M.Hom M twist.α.asIso.hom, IsIso f.hom

variable (hG : IsConnectedReductive G) (hM : IsReductive M.group)
  (hb : letI : IsAffineHom G.X.hom := hG.isAffineHom
        WaldspurgerGroupBound F G) {T : HyperspecialTwistData M B}

include hG hM hb in
theorem exists_rebase (hy : y ∈ twistLocus Γ ⊤ T.I) : Nonempty (T.Rebase y) := by
  obtain ⟨hr, α, hα, ha, he, ⟨D, i, hi⟩, h⟩ := transportedTwist F G hG M hM hb T y hy
  obtain ⟨hc, hd, hn, hI⟩ := h D i hi
  exact ⟨⟨hy, {
    origin := T.origin
    base := B.conj y⁻¹ T.base
    rational := hr
    β := T.β
    originAction := T.originAction
    extendsOrigin := T.extendsOrigin
    α := α
    action := ha
    m := T.m
    pos := T.pos
    tame := T.tame
    power := hα
    D := D
    i := i
    neutral := hi }, rfl, rfl, hn, hI, hc, hd, he⟩⟩

namespace Rebase
variable (R : T.Rebase y)

omit [CharZero F] in
theorem unit_eq : R.twist.unit = T.unit := by rw [unit, R.origin]; rfl

omit [CharZero F] in
theorem relative (hz : z ∈ twistLocus Γ ⊤ T.I) : z * y⁻¹ ∈ twistLocus Γ ⊤ R.twist.I := by
  refine ⟨Subgroup.mem_top _, fun σ => ?_⟩
  rw [R.large]
  exact ⟨_, T.I.mul_mem (T.I.inv_mem (R.mem.2 σ)) (hz.2 σ), by
    rw [smul_mul', smul_inv']
    change y * (((σ • y)⁻¹ * y)⁻¹ * ((σ • z)⁻¹ * z)) * y⁻¹ = _
    group⟩

omit [CharZero F] in
theorem point (z : G.affinePoints 𝔸) : B.conj (z * y⁻¹)⁻¹ R.twist.base = B.conj z⁻¹ T.base := by
  rw [R.base, ← B.conj_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]

include hG hM hb in
/-- Comparison between two integral transported points, allowing the
original base of the parametrization to lie outside the unit. -/
theorem compare (hy : B.conj y⁻¹ T.base ∈ T.unit) (hz : z ∈ twistLocus Γ ⊤ T.I)
    (hu : B.conj z⁻¹ T.base ∈ T.unit) : Nonempty (DiagramIntegralTwist R.twist (z * y⁻¹)) :=
  diagramIntegralTwist_exists hG hM hb R.twist (by rw [R.unit_eq, R.base]; exact hy)
    _ (R.relative hz) (by rw [R.unit_eq, R.point]; exact hu)

include hG hM hb in
/-- The target of the comparison has exactly the neutral geometric points
of the original twist at `z`. -/
theorem target_range (hz : z ∈ twistLocus Γ ⊤ T.I)
    (W : DiagramIntegralTwist R.twist (z * y⁻¹)) :
    (W.H.affinePointsTarget W.j 𝔸).range = T.N.map (MulAut.conj z).toMonoidHom := by
  obtain ⟨α, -, ha, -, -, ht⟩ := (transportedTwist F G hG M hM hb T z hz).2
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hw := W.action
  rw [R.point] at hw
  have he : α = W.δ := Aut.ext (Iso.ext (DiagramTwistedPointProof.hom_ext_sepClosure
    (fun x => DFunLike.congr_fun (ha.symm.trans hw) x)))
  subst α
  exact (ht W.H W.j W.fixed).2.2.1

end Rebase
end HyperspecialTwistData

namespace DiagramFrame.Logarithm.Parameter.Family
attribute [local instance] diagramTopology affineG
variable {D : DiagramReference F} {Q : DiagramFrame D} {Z : DiagramCentralCocycle D}
  {B₁ : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B₁} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : Q.Logarithm I} {A : L.Parameter O δ} (V : A.Family)

/-- Every surviving index gives a common integral base for all the other
surviving twists, including those whose rational Lie fibre is empty. -/
theorem comparisons (hb : WaldspurgerGroupBound F D.G) (i : {i // V.survives i}) :
    ∃ R : A.residual.twist.Rebase (V.t i.val), R.twist.base ∈ R.twist.unit ∧
      ∀ k : {k // V.survives k},
        Nonempty (DiagramIntegralTwist R.twist (V.t k.val * (V.t i.val)⁻¹)) := by
  obtain ⟨R⟩ := HyperspecialTwistData.exists_rebase D.redG D.redM hb (T := A.residual.twist)
    (V.reps.mem i.val)
  have hi := V.integral _ i.property
  refine ⟨R, by rw [R.unit_eq, R.base]; exact hi, fun k => ?_⟩
  exact R.compare D.redG D.redM hb hi (V.reps.mem k.val) (V.integral _ k.property)

end DiagramFrame.Logarithm.Parameter.Family
end Langlands.Endoscopy.Weighted
