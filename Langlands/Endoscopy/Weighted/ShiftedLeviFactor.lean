import Langlands.Endoscopy.Weighted.ShiftedLeviReading
import Langlands.Endoscopy.Weighted.DiagramErrata

/-! # Absolute comparison on a shifted row with a full ambient cover -/


noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
open Nonstandard CentralProjection RationalLie GroupScheme GaloisPointComparison TwistedConjugacy
open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open GeometricLie StableOrbit LeviCoverIndexProof SimultaneousTransfer CoveringLevi
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie

universe a b d e l s
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeviReading
open RootCharacter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  {L : B.PinnedChart T₀} {G G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : B.n.group ⟶ G} {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,e,l} F}
  {k : Q.L.rows.regular} {S : SurvivingClasses Q k J} {y : Fin n} {D : B.ExponentialRow S y i}
  {m : G ⟶ G₀} {r : L.RootConditions} (V : LeviReading L D m r)

local notation "Ω" => SeparableClosure F
local notation "R₀" => L.matchedRoots r

/-- The scalar uses the initial product of the row, with no dependence
on the class or on a representative in a refined orbit. -/
def κ : ℂˣ := V.pinning.multiplier (Q.L.U.target.extension V.o')
  (Q.L.U.source.extension V.o) (Q.L.q k.val) (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀)

theorem scalar : (V.κ : ℂ) = V.pinning.relative *
    (((Q.L.U.target.lift (Q.L.q k.val))⁻¹ *
      Q.L.U.source.lift (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀) : ℂˣ) : ℂ) := by
  rw [κ, Q.L.U.source.lift_eq V.ho, Q.L.U.target.lift_eq V.ho']
  exact V.pinning.multiplier_eq _ _ _ _ V.restriction

/-- The absolute product with the class pinning obtained by transport. -/
def product (x : J y) : ℂˣ :=
  mwAbsoluteAt V.pinning.Q (V.pinning.i.pinAt V.pinning.ct (V.pinning_point x).choose)
    V.pinning.Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
    ((R₀).q.regular (R₀).m.regular) (Q.L.U.target.extension V.o') (Q.L.U.source.extension V.o)
    (Q.L.q k.val) (S.source ⟨y,x⟩)

theorem source_product (x : J y) : S.sourceFactor ⟨y,x⟩ = (V.product x : ℂ) := by
  obtain ⟨j, hj⟩ := S.diagram_source ⟨y,x⟩
  rw [S.sourceFactor_eq _ j hj, V.pin j _ hj _ (V.pinning_point x).choose_spec.2,
    Q.L.U.source.lift_eq V.ho, Q.L.U.target.lift_eq V.ho', product, mwAbsoluteAt, mwAbsolute]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

/-- Correct the explicit root product while keeping the original lift values. -/
def correctedProduct (x : J y) : ℂˣ :=
  correctedAbsolute V.pinning.Q (V.pinning.i.pinAt V.pinning.ct (V.pinning_point x).choose)
    V.pinning.Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
    ((R₀).q.regular (R₀).m.regular) (Q.L.U.target.lift (Q.L.q k.val))
    (Q.L.U.source.lift (S.source ⟨y,x⟩))

theorem corrected (x : J y) : S.sourceFactor ⟨y,x⟩ =
    (V.correctedProduct x : ℂ) * typeThreeCorrection (R₀).q.factor := by
  have he : V.product x = V.correctedProduct x * typeThreeUnit (R₀).q.factor := by
    rw [correctedProduct, Q.L.U.source.lift_eq V.ho, Q.L.U.target.lift_eq V.ho']
    exact (div_mul_cancel (V.product x) (typeThreeUnit (R₀).q.factor)).symm
  exact (V.source_product x).trans (congrArg Units.val he)

/-- Compare with the Lie factor at the inverse translate selected by the
same transporter as in the group character. -/
theorem compare_source (x : J y) (a : D.refinement.orbit x) :
    S.sourceFactor ⟨y,x⟩ * (Q.L.ω (MatchedExpansion.leviTransporter (P := Q) (J := J)
      (y := y) (A := D.refinement) (h := D.levi) x a) : ℂ) =
    (V.κ : ℂ) * L.target.orbit.rationalFactor
      (scOrbitPoint (W := D.refinement.W) D.refinement.π D.refinement.pr D.refinement.X ⟨x,a⟩) := by
  let g := (V.pinning_point x).choose
  have hc := V.pinning.i.compare_refinement (R := D.refinement.R) (Y₀ := D.refinement.W)
    V.pinning.Q V.pinning.Z (R₀).q.factor ((R₀).R.value ((R₀).m.ε * (R₀).m.g))
    ((R₀).q.regular (R₀).m.regular) (Q.L.U.target.extension V.o') (Q.L.U.source.extension V.o)
    V.restriction (Q.L.q k.val) (Q.L.P.left (D.equiv D.initialPoint.val) D.η₀)
    B.decomposition.lifts (B.abelianLift L.target.orbit).center
    (fun v => (extend Ω M.group v).val) (D.projection.extend_act B.decomposition)
    D.refinement.π D.refinement.pr D.refinement.X ⟨x,a⟩ g (V.pinning_point x).choose_spec.1
    (V.pinning.i.pinAt_transport V.pinning.ct g) _ (V.source.multiplier L x)
  rw [← Q.L.P.mul_left, inv_mul_cancel_right, D.source_eq] at hc
  have hω := DFunLike.congr_fun V.weight
    (scOrbitTransporter D.refinement.π (D.refinement.X x) a)
  exact (congrArg₂ (· * ·) (V.source_product x) (congrArg Units.val hω.symm)).trans hc

omit [CharZero F] in
/-- Moving a single label uses no compatible system of refinements for the
other twists. The component index and the scale cancel against the definition
of the source factor. -/
theorem move (ω : Q.R.G →* ℂˣ) (hω : ω.comp Q.M.subtype = Q.L.ω)
    (hn : Q.L.NeutralConjugacy) (v : Σ y, J y) :
    (ω (S.g v) : ℂ) * (Q.sums k).factor (S.label v) = S.sourceFactor v := by
  let j := S.label v
  have hle := (componentIndex Q.A Q.R _ Q.M Q.split ((Q.sums k).connected j)
    (Q.abelian k j) (Q.contains k j) Q.levi.ge).1
  obtain ⟨hδ, hS, z, hz, hΔ⟩ := (Q.diagrams k).2 j
  have hidx : S.index v = (Q.L.U.neutral (Q.L.P.ad (Q.L.p (Q.index k j)))).relIndex
      (Q.L.P.centralizer (Q.L.p (Q.index k j))) := by
    rw [S.index_eq]
    change ((Q.sums k).connected j).relIndex (Q.R.space.centralizer ((Q.sums k).δ j)) = _
    rw [← Q.L.relIndex_map_neutral, ← hδ, inf_eq_right.mpr hle, hS]
  have hi : (S.index v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (S.index_ne v)
  rw [SurvivingClasses.sourceFactor, S.relIndex_source (S.neutral_source v hn)]
  unfold SurvivingClasses.source
  rw [Q.L.U.conjugate, ← DFunLike.congr_fun hω ⟨S.g v, S.mem v⟩,
    Q.L.U.formula z _ _ hz, ← hidx, show (Q.sums k).factor (S.label v) = _ from hΔ]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
  have hs := Units.ne_zero Q.L.U.scale
  field_simp

theorem compare (ω : Q.R.G →* ℂˣ) (hω : ω.comp Q.M.subtype = Q.L.ω)
    (hn : Q.L.NeutralConjugacy) (x : J y) (a : D.refinement.orbit x) :
    ((ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums k).factor (S.label ⟨y,x⟩)) *
      (ω (D.refinement.transporter x a) : ℂ) = (V.κ : ℂ) * L.target.orbit.rationalFactor
        (scOrbitPoint (W := D.refinement.W) D.refinement.π D.refinement.pr D.refinement.X ⟨x,a⟩) := by
  have he := move (S := S) ω hω hn ⟨y,x⟩
  have ht := DFunLike.congr_fun hω (MatchedExpansion.leviTransporter (P := Q) (J := J)
    (y := y) (A := D.refinement) (h := D.levi) x a)
  exact (congrArg₂ (· * ·) he (congrArg Units.val ht)).trans (V.compare_source x a)

end LeviReading
end Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
