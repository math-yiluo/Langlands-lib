import Langlands.Endoscopy.Weighted.CoveringLevi.MatchedExpansion
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedCommonMatch

/-! # Transport of the absolute comparison to a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality TwistedConjugacy Multiplicative SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {D : PinnedLieTarget M X T₀}

namespace PinnedLieTarget.CharacterTransport

variable {R : MatchedRoots F} {E : MatchedPinning R} {τ : Transport E.orbit D.orbit}
  (B : D.CharacterTransport E τ)

/-- Projection kills the coboundary of the parameter and gives a
    Galois-fixed point on the source torus. -/
def projected : fixedDual (torusAction F (SeparableClosure F) B.T) :=
  ⟨B.proj E.Z.s, B.fixed _ fun w => by
    have h := congrArg B.proj (E.Z.coboundary w)
    rw [B.killed, map_mul, map_inv, B.eqv] at h
    exact (inv_mul_eq_one.mp h.symm).symm⟩

theorem pullback : IsDualPullback F (SeparableClosure F) B.f B.projected D.dual := by
  intro x
  change B.proj E.Z.s (ofAdd x) = _
  rw [B.parameter, ← D.dual_apply, image, AddEquiv.apply_symm_apply]

include B in
theorem pulls (hχ : E.i.j.character E.Q E.Z.cycle = E.orbit.χ) : τ.PullsCharacter :=
  B.source.pulls_of_projection τ B.f D.Z.torus B.projected D.dual B.realizes B.pullback
    D.character E.i.j E.Q B.act B.fixed B.proj B.eqv B.killed B.natural E.Z.cycle hχ rfl

end PinnedLieTarget.CharacterTransport

open Langlands.Endoscopy.Weighted.Unramified
universe u v w e l s z a b i j k

variable {n : ℕ} {J : Fin n → Type s} {P : InducedRegular.{u,v,w,0,e,l} F}
  {r : P.L.rows.regular} {S : SurvivingClasses P r J}
  {y : Fin n} {A : SCRefinement.{u,0,s} P.R.G (J y)} {h : A.incl.range ≤ P.M}

namespace MatchedExpansion

variable (B : MatchedExpansion S y A h)

/-- The two group lifts are evaluated at the base of the matched orbit.
    The ratio changes its Lie normalization to the common pinned one. -/
def scalar (D : PinnedLieTarget M X T₀) : ℂˣ :=
  B.E.multiplier (P.L.U.target.extension B.o') (P.L.U.source.extension B.o)
    (P.L.q r.val) (P.L.P.left B.e₀ B.η₀) * B.E.orbit.base / D.orbit.base

/-- The transporter of the refined representative uses the inverse of
    exactly the transporter appearing in the group weight. -/
theorem transporter (c : Σ x, A.orbit x) :
    ∃ g : Transporter B.E.S B.E.x,
      B.f (scOrbitPoint A.π A.pr A.X c) = g.val • B.E.x.val := by
  obtain ⟨g, hg, _⟩ := B.m.point c.1
  let t := (scOrbitTransporter A.π (A.X c.1) c.2)⁻¹
  refine ⟨translate B.N.center (B.l.lift t) g, ?_⟩
  change B.f (t • A.pr (A.X c.1)) = ((B.l.lift t).val * g.val) • B.E.x.val
  rw [B.action, hg, mul_smul]

theorem scalar_relative (τ : Transport B.E.orbit D.orbit) (U : D.CharacterTransport B.E τ)
    (roots : D.CommonMatch B.R) (pin : LieSplitting.PinningChange B.E.p D.Z.splitting τ)
    (hδ : P.L.q r.val ∈ (P.L.U.target.extension B.o').coset)
    (hγ : P.L.P.left B.e₀ B.η₀ ∈ (P.L.U.source.extension B.o).coset) :
    (B.scalar D : ℂ) = B.E.relative := by
  rw [scalar, roots.base_eq B.E τ (U.pulls B.characters.restriction) pin, mul_div_cancel_right]
  exact B.E.multiplier_of_mem _ _ _ _ B.characters.restriction hδ hγ

theorem scalar_one (τ : Transport B.E.orbit D.orbit) (U : D.CharacterTransport B.E τ)
    (roots : D.CommonMatch B.R) (pin : LieSplitting.PinningChange B.E.p D.Z.splitting τ)
    (hδ : P.L.q r.val ∈ (P.L.U.target.extension B.o').coset)
    (hγ : P.L.P.left B.e₀ B.η₀ ∈ (P.L.U.source.extension B.o).coset)
    (hF : B.E.FrobeniusTest) : B.scalar D = 1 :=
  Units.ext ((B.scalar_relative τ U roots pin hδ hγ).trans (B.E.relative_one hF))

variable {Λ : Type z} {W : Λ → LieDescentRow.{0,a,b,i,j,k} F}
  (C : ClassDescent S W) (y : Fin n) (B : MatchedExpansion S y (C.A y) (C.levi y))

/-- The group coefficient at one twist, with its refining character, in
    the pinned coordinates of the Lie integral. The scalar is independent
    of the class, the representative and the face. -/
theorem compare (L : Λ) (τ : Transport B.E.orbit D.orbit) (U : D.CharacterTransport B.E τ)
    (hω : C.ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : J y) (t : (C.A y).orbit x) (Y : Space M.group)
    (hY : (extend (SeparableClosure F) M.group Y).val =
      τ.point (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X ⟨x,t⟩))) :
    C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) =
      (B.scalar D : ℂ) * D.orbit.rationalFactor Y := by
  let z := B.E.multiplier (P.L.U.target.extension B.o') (P.L.U.source.extension B.o)
    (P.L.q r.val) (P.L.P.left B.e₀ B.η₀)
  let d := fun c => B.E.orbit.factor (B.f (scOrbitPoint (C.A y).π (C.A y).pr (C.A y).X c))
  let C' := C.evaluate y d z
  have hrow (l : Λ) (c : Σ x, (C.A y).orbit x) :
      d ((C.classes y l).symm (C.classes y l c)) = d c :=
    congrArg d ((C.classes y l).symm_apply_apply c)
  have hg : C.factor ⟨y,x⟩ * (C.ω ((C.A y).transporter x t) : ℂ) = (z : ℂ) * d ⟨x,t⟩ := by
    refine Eq.trans ?_ (congrArg ((z : ℂ) * ·) (hrow L ⟨x,t⟩))
    exact C'.factors_at y B.E.orbit B.E.t B.E.i B.Ab B.N B.Pₐ B.Q B.E.Q B.E.Z B.E.ct B.characters
      B.R.q.factor (B.R.R.value (B.R.m.ε * B.R.m.g)) (B.R.q.regular B.R.m.regular)
      hω hn B.o B.o' B.ho B.ho' B.regular B.z₀ B.param B.f B.action hrow B.η₀ B.e B.e₀ B.lift
      B.m B.ad B.proj B.p B.left B.central B.base B.pin rfl x t L
  obtain ⟨g, he⟩ := B.transporter ⟨x,t⟩
  have eh : D.orbit.rationalFactor Y * (B.E.orbit.base : ℂ) = d ⟨x,t⟩ * (D.orbit.base : ℂ) := by
    unfold d rationalFactor
    rw [hY, he]
    exact τ.factor_mul (U.pulls B.characters.restriction) g
  rw [hg]
  apply mul_right_cancel₀ (Units.ne_zero D.orbit.base)
  have hz : B.scalar D * D.orbit.base = z * B.E.orbit.base := div_mul_cancel _ _
  rw [mul_assoc, ← eh, mul_right_comm _ (D.orbit.rationalFactor Y), ← Units.val_mul, hz,
    Units.val_mul, mul_assoc, mul_comm (B.E.orbit.base : ℂ)]

end MatchedExpansion
end Langlands.Endoscopy.Weighted.CoveringLevi
