import Langlands.Endoscopy.Weighted.LieKostantSplitting
import Langlands.Endoscopy.Weighted.PinnedOrdinaryWeight

/-! # A Kostant origin with denominators from the Lie point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
open GroupScheme GeometricLie RationalLie Nonstandard StableOrbit LieOrbitFactor LocalDuality
open TwistedConjugacy MulAction
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

local notation "Ω" => SeparableClosure F
local notation "G₀" => Points Ω M.group
local notation "x₀" => extend Ω M.group X

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CentralProjection

theorem rootValue_ne_zero (j : D.q.LieIndex) : D.targetRoot j ≠ 0 := by
  intro h
  have hz : diagramToralPoint D.G D.L (D.C.lieImage D.m.barred) (D.G.datum.root j.val) = 0 :=
    congrArg Subtype.val h
  obtain ⟨k, hk⟩ := D.c.symmetric j.val j.property.2.1
  rw [← hk, DiagramAmbient.lieImage, ← D.c.root_value] at hz
  exact D.m.cover_regular_of_levi D.c k hz

omit [CharZero F] in
theorem lieValue (j : D.q.LieIndex) :
    D.R.lieValue D.m.ε D.m.X (D.q.index j) = D.targetRoot j := by
  apply Subtype.ext
  change _ = diagramToralPoint D.G D.L (D.C.lieImage D.m.barred) (D.G.datum.root j.val)
  rw [DiagramTorusMatch.barred, DiagramAmbient.lieImage, DiagramRootCover.barred_coordinates]
  exact D.q.lieValue_index D.m.ε D.h D.m.roots D.m.X D.m.splitting D.m.x D.m.y D.m.coord 0 j

/-- The choice of Lie denominators on all symmetric indices in the Lie product. -/
def RootDenominators : Prop := ∀ j : D.q.LieIndex, (D.q.b (D.q.index j)).val = D.targetRoot j

/-- Use the scaled toral differential wherever nonzero. -/
def differentialUnit (i : D.R.Index) : (D.R.rootField i)ˣ := by
  classical
  exact if h : D.R.lieValue D.m.ε D.m.X i ≠ 0 then Units.mk0 _ h else D.q.b i

def atRootValues : PinnedLieTarget M X T₀ :=
  { D with q := { D.q with b := D.differentialUnit } }

theorem atRootValues_roots : D.atRootValues.RootDenominators := by
  change ∀ j : D.q.LieIndex, (D.differentialUnit (D.q.index j)).val = D.targetRoot j
  intro j
  have h : D.R.lieValue D.m.ε D.m.X (D.q.index j) ≠ 0 := by
    rw [D.lieValue j]; exact D.rootValue_ne_zero j
  rw [differentialUnit, dite_eq_left h, Units.val_mk0, D.lieValue]

theorem lie_product (h : D.RootDenominators) :
    D.q.lieDeltaII (D.C.lieImage D.m.barred) (D.m.fields D.q D.h) = 1 := by
  unfold DiagramTransferRoots.lieDeltaII
  apply Finset.prod_eq_one
  intro j _
  change D.q.χ (D.q.index j) (D.targetRoot j / (D.q.b (D.q.index j)).val) = 1
  rw [h j, div_self (D.rootValue_ne_zero j), map_one]

variable {D} {a : Transporter (Points (SeparableClosure F) M.group) (extend (SeparableClosure F) M.group X)}

/-- Cancellation of the inverse splitting term leaves exactly the Lie root product. -/
theorem kostant_value (P : D.Z.splitting.KostantData a) :
    (D.orbit.value a : ℂ) = D.q.lieDeltaII (D.C.lieImage D.m.barred) (D.m.fields D.q D.h) := by
  unfold orbit DiagramTorusMatch.leviPinnedOrbit DiagramTorusMatch.leviOrbit
    DiagramTransferRoots.leviLieOrbit
  rw [P.value D.Z.torus, Units.val_mk0]

theorem kostant_one (P : D.Z.splitting.KostantData a) (h : D.RootDenominators) :
    D.orbit.value a = 1 :=
  Units.ext ((kostant_value P).trans (D.lie_product h))

theorem atRootValues_one (P : D.Z.splitting.KostantData a) :
    D.atRootValues.orbit.value a = 1 :=
  kostant_one (D := D.atRootValues) P D.atRootValues_roots

/-- Every ordinary transporter is read with the same inverse parameter. -/
theorem kostant_factor (P : D.Z.splitting.KostantData a) (h : D.RootDenominators)
    (d : TorusH1 F Ω T₀ ≃* TorusClasses F Ω T₀) (hd : IsTorusClassMap F Ω T₀ d)
    (g : Transporter G₀ (newBase a)) :
    D.orbit.factor (g.val • (newBase a).val) = D.ordinaryWeight a d g := by
  rw [D.factor_at_transporter a d hd g, kostant_one P h, Units.val_one, one_mul]

end Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
