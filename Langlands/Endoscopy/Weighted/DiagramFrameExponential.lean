import Langlands.Endoscopy.Weighted.DiagramFrameLowerRows
import Langlands.Endoscopy.Weighted.ShiftedExponentialRow

/-! # Exponential rows from a smaller Levi in a rational frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified StableToralClassProof GeometricLie
open scoped RationalLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {F : Type} [Field F]
local notation "Ω" => SeparableClosure F

namespace ShiftedClass
variable {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem send_conjugate (f : G ⟶ H) {u v : Space G} (h : LieConjugateOver Ω u v) :
    LieConjugateOver Ω (Lie.targetMapLinear f F u) (Lie.targetMapLinear f F v) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g ≫ f.hom.hom, ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, adjoint_comp_targetMapLinear, hg,
    lieKernelMapLinear_targetMapLinear]

variable {p : DiagramPinned F (SeparableClosure F)} {x : Space p.group}
  (c : ShiftedClass p x)

/-- A single equality of base vectors along an isomorphism identifies all
ordinary representatives in the shifted locus. -/
theorem iso_representatives [CharZero F] (e : G ≅ c.n.group) {u : Space G}
    (hu : Lie.targetMapLinear e.hom F u = c.basePoint) {I : Type} {v : I → Space G}
    (h : LieOrbitRepresentatives (rationalPoints G) {a | LieConjugateOver Ω u a} v) :
    LieOrbitRepresentatives (rationalPoints c.n.group) c.locus
      (fun q => Lie.targetMapLinear e.hom F (v q)) := by
  have he : c.locus = {a | LieConjugateOver Ω c.basePoint a} :=
    Set.ext (mem_iff_conjugate c.n.pin _ c.base_mem)
  rw [he, ← hu]
  refine ⟨fun q => send_conjugate e.hom (h.mem q), ?_, ?_⟩
  · intro a ha
    have ha' := send_conjugate e.inv ha
    rw [Lie.targetMapLinear_hom_inv] at ha'
    obtain ⟨q, g, hg⟩ := h.covers _ ha'
    refine ⟨q, rationalPoints.map e.hom g, ?_⟩
    dsimp only at hg ⊢
    rw [← GeometricLie.target_smul, hg, Lie.targetMapLinear_inv_hom]
  · rintro q r ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := (rationalPoints.mapEquiv e).surjective g
    apply h.separates
    refine ⟨t, ?_⟩
    apply Function.LeftInverse.injective (Lie.targetMapLinear_hom_inv e F)
    rw [GeometricLie.target_smul]
    exact hg

end ShiftedClass

namespace DiagramFrame.Logarithm.Parameter.Family.Common
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
attribute [local instance] diagramTopology affineG
universe a b d l m v
variable {D : DiagramReference F} {Q : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,l,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {M : DiagramLeviModel C} {j : P.L.rows.regular}
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} {V : A.Family} {U : V.Row M j} {i : V.Good}
  (S : Common U i) (J : V.Restriction i.val S.source) (b : Fin (Nat.card V.Good))
  {p : DiagramPinned F (SeparableClosure F)} {x : Space p.group}
  (c : ShiftedClass p x) (f : c.n.group ⟶ D.G)

/-- Match the shifted lower group to the geometric Levi at one twist.
The extra exponential domain is on the covering group. -/
structure ShiftChart where
  e : J.H ≅ c.n.group
  base : Lie.targetMapLinear e.hom F J.x = c.basePoint
  square : e.hom ≫ f = S.lowerMap J (S.z b)
  upper : DiagramExponential p.group
  domain : -(extend Ω p.group x).val ∈ upper.domain

namespace ShiftChart
variable {S J b c f} (Z₁ : S.ShiftChart J b c f)

include Z₁ in
theorem injective : Function.Injective (rationalPoints.map f) := by
  intro u v h
  obtain ⟨a, rfl⟩ := (rationalPoints.mapEquiv Z₁.e).surjective u
  obtain ⟨a', rfl⟩ := (rationalPoints.mapEquiv Z₁.e).surjective v
  apply congrArg
  apply S.lowerMap_injective J (S.z b)
  rw [← Z₁.square, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply]
  exact h

/-- The row keeps the matching-pair labels and rational unipotent factors. -/
def row : c.ExponentialRow (S.lowerFamily J).classes b f where
  projection := Classical.choice c.exists_projection
  equiv := M.f
  injective := Z₁.injective
  x q := Lie.targetMapLinear Z₁.e.hom F (J.point q)
  reps := c.iso_representatives Z₁.e Z₁.base J.small
  η₀ := (S.torsionLift b).val
  u := S.lowerExp J b
  lift := S.lower_lift J b
  finite := by
    have := D.redG.smooth
    infer_instance
  E := A.E
  image q := by
    have h := S.lower_image J b q
    rw [← Z₁.square, leviLieTransport, Lie.targetMapLinear_comp] at h
    exact h
  upper := Z₁.upper
  domain := Z₁.domain

end ShiftChart
end DiagramFrame.Logarithm.Parameter.Family.Common
end Langlands.Endoscopy.Weighted
