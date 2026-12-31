import Langlands.Endoscopy.Weighted.DiagramFrameRational

/-! # Rational changes of the neutral centralizer coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedToriProof DescentLeviTransportProof HyperspecialMatching
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

namespace HyperspecialTwistData.Rebase
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {T : HyperspecialTwistData M B} {y : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  (R : T.Rebase y) (g : rationalPoints R.twist.D)

/-- Change the embedding of the connected fixed group without moving
its base point, its image or the hyperspecial unit of the original group. -/
def reposition : T.Rebase y := by
  let e := R.twist.D.innerIso g
  have hf : IsConnectedFixed R.twist.α (e.hom ≫ R.twist.i) := by
    have aux {i : R.twist.D ⟶ G} (hi : IsConnectedFixed R.twist.α i) :
        IsConnectedFixed R.twist.α (e.hom ≫ i) := by
      obtain ⟨hc, P, f, j, hp, hj, rfl⟩ := hi
      refine ⟨hc, P, f, e.hom ≫ j, hp, ?_, Category.assoc _ _ _⟩
      have : IsIso e.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso e.hom
      change IsOpenImmersion (e.hom.hom.hom.left ≫ j.hom.hom.left)
      infer_instance
    exact aux R.twist.neutral
  let W : HyperspecialTwistData M B := { R.twist with i := e.hom ≫ R.twist.i, neutral := hf }
  have hn : W.N = R.twist.N := by
    ext u
    change u ∈ (SubgroupFunctor.range (e.hom ≫ R.twist.i)).carrier _ ↔
      u ∈ (SubgroupFunctor.range R.twist.i).carrier _
    rw [SubgroupFunctor.range_iso_comp]
  refine ⟨R.mem, W, R.origin, R.base, hn.trans R.neutral, ?_,
    IsClosedSubgroup.iso_comp e R.closed, R.red, R.extendsBase⟩
  rw [HyperspecialTwistData.I, hn]
  exact R.large

end HyperspecialTwistData.Rebase

namespace DiagramFrame.Logarithm.Parameter
attribute [local instance] diagramTopology affineG affineW affineS affineU
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} (A : L.Parameter O δ)
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω

variable (R : A.residual.twist.Rebase y) (g : rationalPoints R.twist.D)

/-- The transported geometric vectors differ by the rational inner action. -/
theorem reposition_vector : letI := R.red.isAffineHom
    adjoint R.twist.D Ω (R.twist.D.constantPoint g _) (A.vectorAt (R.reposition g)) =
      A.vectorAt R := by
  have := R.red.isAffineHom
  apply (A.exists_vector R).unique _ (A.image R)
  have he := A.image (R.reposition g)
  change Lie.targetMapLinear ((R.twist.D.innerIso g).hom ≫ R.twist.i) Ω
    (A.vectorAt (R.reposition g)) = _ at he
  rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso] at he
  exact he

theorem reposition_orbit : A.orbitAt (R.reposition g) = A.orbitAt R := by
  have := R.red.isAffineHom
  let g₁ : Lie.AffinePoints R.twist.D Ω := R.twist.D.constantPoint g _
  let v : Additive (lieKernel R.twist.D Ω) := A.vectorAt (R.reposition g)
  have hg : g₁ • v = A.vectorAt R := A.reposition_vector R g
  ext x
  change (∃ h : Lie.AffinePoints R.twist.D Ω,
    h • lieKernelMapLinear R.twist.D (Algebra.ofId F Ω) x = v) ↔
    ∃ h : Lie.AffinePoints R.twist.D Ω,
    h • lieKernelMapLinear R.twist.D (Algebra.ofId F Ω) x = A.vectorAt R
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨g₁ * h, by rw [mul_smul, hh, hg]⟩
  · rintro ⟨h, hh⟩
    exact ⟨g₁⁻¹ * h, by rw [mul_smul, hh, ← hg, inv_smul_smul]⟩

namespace TorusAt
variable {A R} {x : A.orbitAt R} (U : A.TorusAt R x)
  {x' : A.orbitAt (R.reposition g)}

/-- Keep the map into the abstract neutral group and move the geometric
conjugator of both the vector and torus by the same element. -/
def reposition (he : x'.val = x.val) : A.TorusAt (R.reposition g) x' := by
  have := R.red.isAffineHom
  let u : R.twist.D.affinePoints 𝔸 := R.twist.D.constantPoint g _
  let d := R.twist.D.affinePointsTarget R.twist.i 𝔸 u
  have hd : d ∈ R.twist.N := ⟨u, rfl⟩
  refine ⟨U.j, U.maximal, ?_, d * U.v, ?_, ?_, ?_⟩
  · rw [he]; exact U.full
  · rw [(R.reposition g).neutral, ← R.neutral, mul_assoc]
    exact R.twist.N.mul_mem hd U.relative
  · change leviLieTransport Ω ((R.twist.D.innerIso g).hom ≫ R.twist.i) x'.val = _
    rw [he, transport_eq, Lie.targetMapLinear_comp, LinearMap.comp_apply,
      Lie.targetMapLinear_innerIso, mul_smul, ← U.image, transport_eq]
    exact target_adjoint R.twist.i u _
  · intro a
    change affinePointsTarget P.W.toGrp (U.j ≫ (R.twist.D.innerIso g).hom ≫ R.twist.i) 𝔸 a = _
    rw [← Category.assoc, DiagramGeometricClassProof.affinePointsTarget_comp,
      DiagramGeometricClassProof.affinePointsTarget_comp]
    rw [affinePointsTarget_apply (f := (R.twist.D.innerIso g).hom), comp_innerIso_hom]
    have ht := U.torus a
    rw [DiagramGeometricClassProof.affinePointsTarget_comp] at ht
    rw [map_mul, map_mul, map_inv, ht]
    change d * _ * d⁻¹ = _
    group

end TorusAt
end DiagramFrame.Logarithm.Parameter

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
namespace DiagramFrame.Logarithm.Parameter.Family.Common
attribute [local instance] diagramTopology affineG
variable {D : DiagramReference F} {Q : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {M : DiagramLeviModel C} {j : P.L.rows.regular}
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} {V : A.Family} {U : V.Row M j}
  {i : V.Good} (S : Common U i)
  (hb : WaldspurgerGroupBound F D.G) (g : rationalPoints S.source.twist.D)

/-- Rebuild the integral comparisons for the new source embedding. -/
def reposition : Common U i where
  source := S.source.reposition g
  unit := S.unit
  model k := Classical.choice ((S.source.reposition g).compare D.redG D.redM hb
    (V.integral _ i.property) (V.reps.mem k.val) (V.integral _ k.property))
  z := S.z
  enumeration := S.enumeration

private theorem choice_val {α : Type} {s t : Set α} (h : s = t) (a : Nonempty s) (b : Nonempty t) :
    (Classical.choice a).val = (Classical.choice b).val := by subst t; rfl

theorem reposition_member : (S.reposition hb g).member.val = S.member.val :=
  choice_val (A.reposition_orbit S.source g) _ _

end DiagramFrame.Logarithm.Parameter.Family.Common
end Langlands.Endoscopy.Weighted
