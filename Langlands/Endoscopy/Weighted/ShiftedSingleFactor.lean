import Langlands.Endoscopy.Weighted.LeviSourceFactor
import Langlands.Endoscopy.Weighted.ShiftedMatchedPinning

/-! # Relative transfer on a single shifted class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart

open GroupScheme RationalLie GeometricLie SimultaneousTransfer
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie RationalLie

universe a b d e l s t

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,e,l} F} {q : Q.L.rows.regular}

/-- One shifted diagram with its geometric comparison of Lie spaces. The
    other twists may have different pinned groups, charts and orbit factors. -/
structure SingleFactor (S : SurvivingClasses Q q J) (y : Fin n)
    (A : SCRefinement.{a,0,s} Q.R.G (J y)) (h : A.incl.range ≤ Q.M)
    (read : A.W → Space M.group) where
  matched : CoveringLevi.MatchedExpansion S y A h
  transport : LieOrbitFactor.Transport matched.E.orbit L.target.orbit
  character : L.target.CharacterTransport matched.E transport
  compatible : ∀ v, (extend (SeparableClosure F) M.group (read v)).val =
    transport.point (matched.f v)

namespace SingleFactor
variable {L} {S : SurvivingClasses Q q J} {y : Fin n}
  {A : SCRefinement.{a,0,s} Q.R.G (J y)} {h : A.incl.range ≤ Q.M}
  {read : A.W → Space M.group} (D : L.SingleFactor S y A h read)

/-- The group multiplier at the base point, corrected by the ratio of Lie bases. -/
def κ : ℂˣ := D.matched.scalar L.target

theorem source (x : J y) (c : A.orbit x) :
    S.sourceFactor ⟨y,x⟩ *
      (Q.L.ω (CoveringLevi.MatchedExpansion.leviTransporter (P := Q) (J := J)
        (y := y) (A := A) (h := h) x c) : ℂ) =
    (D.κ : ℂ) * L.target.orbit.rationalFactor (read (scOrbitPoint A.π A.pr A.X ⟨x,c⟩)) := by
  exact D.matched.compare_source D.transport D.character x c _ (D.compatible _)

variable {R : ∀ i, SCRefinement.{a,0,s} Q.R.G (J i)} {levi : ∀ i, (R i).incl.range ≤ Q.M}
  {vector : (R y).W → Space M.group} (E : L.SingleFactor S y (R y) (levi y) vector)

/-- Compare the coefficient of the original representative with the Lie
    factor at the very point used in the integral. Only one twist needs
    a matched expansion. -/
theorem compare (ω : Q.R.G →* ℂˣ) (hω : ω.comp Q.M.subtype = Q.L.ω)
    (hn : Q.L.NeutralConjugacy) {I : Type t} (point : I → Space M.group)
    (index : (Σ x, (R y).orbit x) → I)
    (hp : ∀ z, point (index z) = vector (scOrbitPoint (R y).π (R y).pr (R y).X z))
    (x : J y) (c : (R y).orbit x) :
    ((ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (ω ((R y).transporter x c) : ℂ) =
    (E.κ : ℂ) * L.target.orbit.rationalFactor (point (index ⟨x,c⟩)) := by
  let W : Empty → LieDescentRow.{0,0,0,0,0,0} F := Empty.elim
  let V : ClassDescent S W :=
    { ω := ω, A := R, levi := levi, κ := fun _ => 1
      classes := fun _ t => t.elim
      embed := fun _ t => t.elim
      points := fun _ t => t.elim }
  have hm := S.moved_sourceFactor V hω hn ⟨y,x⟩
  have ht := DFunLike.congr_fun hω (CoveringLevi.MatchedExpansion.leviTransporter
    (P := Q) (J := J) (y := y) (A := R y) (h := levi y) x c)
  rw [hp]
  exact (congrArg₂ (· * ·) hm (congrArg Units.val ht)).trans (E.source x c)

end SingleFactor
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
