import Langlands.Endoscopy.Weighted.AmbientTorusCharacter
import Langlands.Endoscopy.Weighted.ShiftedTorusInclusion
import Langlands.Endoscopy.Weighted.DescendedTorusPairing

/-! # Restriction of the ambient character on a pinned shifted class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open CentralProjection LocalDuality TwistedConjugacy Multiplicative TorusAbelianization
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G C H : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} (P : B.TorusPlacement i) {δ : H ⟶ G} {π : C ⟶ H}
  (h : IsSimplyConnectedDerivedCover δ π) (f : M.group ⟶ C)
  (hsq : f ≫ π ≫ δ = B.D.f ≫ i)

/-- The dual complexes and the two projections of the endoscopic relation.
    The ambient dual points are written in the coordinates of the diagram. -/
structure DualRestriction where
  W : Type
  [weil : Group W]
  [top : TopologicalSpace W]
  U : Type
  V : Type
  U' : Type
  V' : Type
  N : Type
  R : Type
  [u : CommGroup U]
  [v : CommGroup V]
  [u' : CommGroup U']
  [v' : CommGroup V']
  [n : CommGroup N]
  [r₀ : CommGroup R]
  K : TorusComplex (SeparableClosure F ≃ₐ[F] SeparableClosure F) U V
  D : TorusComplex W U' V'
  Dₐ : TorusComplex W (Multiplicative L.target.D.Y →* ℂˣ) N
  Dᵣ : TorusComplex W R (geometricDual F (SeparableClosure F) T₀)
  Q : TorusComplex.Pairing (B.stabilizerComplex L.target.orbit) Dᵣ
  Pₐ : TorusComplex.Pairing (ambientComplex (SeparableClosure F) (P.choice h)) Dₐ
  Pₜ : TorusComplex.Pairing K D
  q : Dₐ.Map Dᵣ
  ambient : TorusComplex.Natural (P.inclusion L.target.orbit h f hsq).val.p q Q Pₐ
  j : KernelTorusMap (Points (SeparableClosure F) T₀.toGrp) K
  r : V' →* geometricDual F (SeparableClosure F) T₀
  eqv : ∀ w v, r (D.act₁ w v) = Dᵣ.act₁ w (r v)
  killed : ∀ u, r (D.d u) = 1
  regular : Dᵣ.regular 1
  twisted : TorusComplex.Natural ((B.abelianLift L.target.orbit).toTwisted j (fun _ hz => hz))
    (AbelianLift.fromTwisted D Dᵣ r eqv killed regular) Q Pₜ
  fixed : ∀ b, (∀ w, Dᵣ.act₁ w b = b) → b ∈ fixedDual (torusAction F (SeparableClosure F) T₀)
  lie : TorusComplex.Natural j.classMap (TorusComplex.projection D Dᵣ.act₁ r eqv killed)
    (tateClassPairing F (SeparableClosure F) T₀ L.target.Z.torus Dᵣ.act₁ fixed) Pₜ
  α : W → (Multiplicative L.target.D.Y →* ℂˣ)
  parameter : Dₐ.IsCycle (α, 1)
  θ : MulAut (Multiplicative L.target.D.Y →* ℂˣ)
  invariant : ∀ b, q.f₀ (θ b) = q.f₀ b
  t : W → (Multiplicative L.target.D.Y →* ℂˣ)
  twist : W → (Multiplicative L.target.D.Y →* ℂˣ)
  relation : ∀ w, L.target.q.s.toMultiplicative = α w * (t w * (θ (t w))⁻¹) * twist w
  weyl : ∀ w, q.f₀ (twist w) = Dᵣ.act₀ w (q.f₀ L.target.q.s.toMultiplicative)
  y : (W → U') × V'
  cycle : D.IsCycle y
  adjoint : Dᵣ.d (q.f₀ L.target.q.s.toMultiplicative) = r y.2
  restriction : ∀ b x, Dᵣ.d (q.f₀ b) (ofAdd
    (extendIdentification T₀ L.target.Z.coord.split L.target.Z.coord.ident (SeparableClosure F) x)) =
      b (ofAdd (L.target.T.f x))

namespace DualRestriction
attribute [instance] weil top u v u' v' n r₀
variable {L P h f hsq} (E : L.DualRestriction P h f hsq)

/-- Evaluation on the pinned cocharacters identifies the two adjoint points. -/
theorem projected : L.target.dual.val = E.r E.y.2 := by
  apply MonoidHom.ext
  intro a
  obtain ⟨x, hx⟩ := (extendIdentification T₀ L.target.Z.coord.split L.target.Z.coord.ident
    (SeparableClosure F)).surjective a.toAdd
  change L.target.dual.val (ofAdd a.toAdd) = E.r E.y.2 (ofAdd a.toAdd)
  rw [← hx, L.target.dual_apply, ← E.adjoint]
  exact (E.restriction L.target.q.s.toMultiplicative x).symm

theorem lie_character : E.j.character E.Pₜ E.cycle = L.target.orbit.χ :=
  (descendedTate_restrict F (SeparableClosure F) T₀ L.target.Z.torus E.j E.Pₜ E.Dᵣ.act₁
    E.fixed E.r E.eqv E.killed E.lie E.cycle L.target.dual E.projected).trans L.target.character.symm

/-- The ambient character evaluated using the same torus as the covering square. -/
def omega : rationalPoints G →* ℂˣ :=
  character (SeparableClosure F) (P.choice h) E.Pₐ E.parameter

theorem weight_eq : L.weight = E.omega.comp (rationalPoints.map i) := by
  have hp := (hasParameter_iff (SeparableClosure F) (P.choice h) E.Pₐ E.parameter E.omega).mpr rfl
  exact (P.inclusion L.target.orbit h f hsq).val.weight_eq_restrict hp E.q E.ambient E.Pₜ E.j
    (fun _ hz => hz) E.r E.eqv E.killed E.regular E.twisted E.cycle E.lie_character E.θ
    E.invariant _ E.t E.twist E.adjoint E.relation E.weyl

/-- Use the transporter selected by the refinement, including the inverse in its action. -/
theorem factor_point (A : B.Projection) (x : B.n.lie) (c : Projection.Indices B x) :
    L.target.orbit.rationalFactor (A.point x c) =
      (E.omega (rationalPoints.map i (scOrbitTransporter B.π
        (lieClassPoint (SeparableClosure F) B.n.group x c.1) c.2)) : ℂ) *
        L.target.orbit.rationalFactor (A.pr (lieClassPoint (SeparableClosure F) B.n.group x c.1)) := by
  rw [L.factor_point, E.weight_eq, MonoidHom.comp_apply]

end DualRestriction
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
