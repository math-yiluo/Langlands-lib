import Langlands.Endoscopy.Weighted.LeviMatchedTransfer

/-! # The factor on the twisted Levi before choosing any weighted row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality TwistedConjugacy Multiplicative SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open Langlands.Endoscopy.Weighted.Unramified
universe u v w e l s z a b i j k

variable {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {S : SurvivingClasses P r J}

namespace Unramified.SurvivingClasses

variable (S : SurvivingClasses P r J)

/-- Remove the common scale and the reciprocal component index at the moved
    point of the original twisted space. -/
def sourceFactor (v : Σ y, J y) : ℂ :=
  P.L.U.value (P.L.q r.val) (S.source v) *
    ((P.L.U.neutral (P.L.P.ad (S.source v))).relIndex (P.L.P.centralizer (S.source v)) : ℂ) /
    (P.L.U.scale : ℂ)

theorem sourceFactor_eq (v : Σ y, J y) (k : P.L.Diagram)
    (hk : P.L.U.diagram k (P.L.q r.val) (S.source v)) :
    S.sourceFactor v = (P.L.U.adjointFactor k (P.L.P.ad (S.source v)) : ℂ) *
      (P.L.U.source.lift (S.source v) : ℂ) / (P.L.U.target.lift (P.L.q r.val) : ℂ) := by
  have hi : ((P.L.U.neutral (P.L.P.ad (S.source v))).relIndex
    (P.L.P.centralizer (S.source v)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.L.U.index_spec _ _ _ hk).2
  rw [sourceFactor, P.L.U.formula k _ _ hk, mul_assoc _ _ (_ : ℂ), inv_mul_cancel₀ hi, mul_one,
    mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (Units.ne_zero P.L.U.scale)]

theorem moved_sourceFactor {Λ : Type z} {W : Λ → LieDescentRow.{0,a,b,i,j,k} F} (C : ClassDescent S W)
    (hω : C.ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy) (v : Σ y, J y) :
    C.factor v = S.sourceFactor v := by
  obtain ⟨d, hd⟩ := S.diagram_source v
  rw [C.moved_factor hω (S.neutral_source v hn) d hd, S.sourceFactor_eq v d hd]

end Unramified.SurvivingClasses

namespace CoveringLevi.MatchedExpansion
variable [CharZero F] {y : Fin n} {A : SCRefinement.{u,0,s} P.R.G (J y)} {h : A.incl.range ≤ P.M}
  (B : MatchedExpansion S y A h)

/-- The transporter in the actual Levi with the same orientation as the
    character in the group coefficient. -/
def leviTransporter (x : J y) (a : A.orbit x) : P.M :=
  ⟨A.transporter x a, h ⟨scOrbitTransporter A.π (A.X x) a, rfl⟩⟩

private theorem coefficient (x : J y) :
    S.sourceFactor ⟨y,x⟩ = B.E.i.coefficient B.E.ct B.E.Q B.E.Z B.R.q.factor
      (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
      (P.L.U.target.extension B.o') (P.L.U.source.extension B.o) (P.L.q r.val)
      (P.L.P.left (B.e x) B.η₀) (B.f (A.pr (A.X x))) := by
  obtain ⟨k, hk⟩ := S.diagram_source ⟨y,x⟩
  obtain ⟨g, hg, hpg⟩ := B.m.pinning B.E.ct B.ad B.proj B.p B.left B.η₀ B.central B.base x
  have hx : P.L.P.left (B.e x) B.η₀ = S.source ⟨y,x⟩ :=
    P.L.injective ((B.lift x).trans (S.incl_source _).symm)
  rw [hx] at hpg
  rw [S.sourceFactor_eq _ k hk, B.pin k _ hk g hpg, hx, hg,
    B.E.i.coefficient_smul B.E.ct B.E.Q B.E.Z B.R.q.factor (B.R.R.value (B.R.m.ε * B.R.m.g))
      (B.R.q.regular B.R.m.regular) (P.L.U.target.extension B.o') (P.L.U.source.extension B.o)
      (P.L.q r.val) B.characters.restriction (S.source ⟨y,x⟩) g,
    P.L.U.source.lift_eq B.ho, P.L.U.target.lift_eq B.ho', mwAbsoluteAt, mwAbsolute]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

variable {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {D : PinnedLieTarget M X T₀}

/-- The comparison uses the Levi character directly. It is independent of
    choices of cells, measures and extensions of the Levi character. -/
theorem compare_source (τ : Transport B.E.orbit D.orbit) (U : D.CharacterTransport B.E τ)
    (x : J y) (a : A.orbit x) (Y : Space M.group)
    (hY : (extend (SeparableClosure F) M.group Y).val =
      τ.point (B.f (scOrbitPoint A.π A.pr A.X ⟨x,a⟩))) :
    S.sourceFactor ⟨y,x⟩ * (P.L.ω (leviTransporter (h := h) x a) : ℂ) =
      (B.scalar D : ℂ) * D.orbit.rationalFactor Y := by
  let z := B.E.multiplier (P.L.U.target.extension B.o') (P.L.U.source.extension B.o)
    (P.L.q r.val) (P.L.P.left B.e₀ B.η₀)
  let d := B.E.orbit.factor (B.f (scOrbitPoint A.π A.pr A.X ⟨x,a⟩))
  have hg : S.sourceFactor ⟨y,x⟩ * (P.L.ω (leviTransporter (h := h) x a) : ℂ) = (z : ℂ) * d := by
    rw [B.coefficient x]
    exact OrbitExpansion.refinement B.E.ct B.characters B.R.q.factor (B.R.R.value (B.R.m.ε * B.R.m.g))
      (B.R.q.regular B.R.m.regular) (P.L.U.target.extension B.o') (P.L.U.source.extension B.o)
      (P.L.q r.val) B.η₀ B.regular B.param B.f B.action A.π A.pr A.X B.m ⟨x,a⟩
  obtain ⟨g, he⟩ := B.transporter ⟨x,a⟩
  have eh : D.orbit.rationalFactor Y * (B.E.orbit.base : ℂ) = d * (D.orbit.base : ℂ) := by
    unfold d rationalFactor
    rw [hY, he]
    exact τ.factor_mul (U.pulls B.characters.restriction) g
  rw [hg]
  apply mul_right_cancel₀ (Units.ne_zero D.orbit.base)
  have hz : B.scalar D * D.orbit.base = z * B.E.orbit.base := div_mul_cancel _ _
  rw [mul_assoc, ← eh, mul_right_comm _ (D.orbit.rationalFactor Y), ← Units.val_mul, hz,
    Units.val_mul, mul_assoc, mul_comm (B.E.orbit.base : ℂ)]

end CoveringLevi.MatchedExpansion
end Langlands.Endoscopy.Weighted
