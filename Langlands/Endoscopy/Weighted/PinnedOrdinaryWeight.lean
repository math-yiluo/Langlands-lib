import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.OrbitBase
import Langlands.Endoscopy.Weighted.LieIntegral

/-! # Ordinary class weights of a pinned covering Levi -/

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

/-- Positive cocharacter evaluation for the inverse ordinary parameter.
The class map is defined by the local Tate cup product. -/
def ordinaryWeight (u : Transporter G₀ x₀)
    (d : TorusH1 F Ω T₀ ≃* TorusClasses F Ω T₀) (g : Transporter G₀ (newBase u)) : ℂ :=
  transporterWeight D.orbit.h (D.orbit.rebase u).e (D.orbit.rebase u).he d (D.dual⁻¹)⁻¹ g

theorem character_eq (d : TorusH1 F Ω T₀ ≃* TorusClasses F Ω T₀)
    (hd : IsTorusClassMap F Ω T₀ d) :
    D.orbit.χ = (torsionRestriction (torusAction F Ω T₀) (D.dual⁻¹)⁻¹).comp d.toMonoidHom := by
  rw [inv_inv, D.character]
  apply MonoidHom.ext
  intro y
  exact (descendedTate_eq_iff F Ω T₀ D.Z.torus D.dual y _).mpr ((hd D.dual y _).mp rfl)

/-- Keep the value at the new origin visible until its normalization
has been established. -/
theorem factor_at_transporter (u : Transporter G₀ x₀)
    (d : TorusH1 F Ω T₀ ≃* TorusClasses F Ω T₀) (hd : IsTorusClassMap F Ω T₀ d)
    (g : Transporter G₀ (newBase u)) :
    D.orbit.factor (g.val • (newBase u).val) =
      (D.orbit.value u : ℂ) * D.ordinaryWeight u d g := by
  rw [← D.orbit.factor_rebase u, factor_smul, value]
  change ((D.orbit.value u * D.orbit.χ ((D.orbit.rebase u).classOf g) : ℂˣ) : ℂ) = _
  rw [D.character_eq d hd]
  rfl

variable {I : Type*} {p : I → Space M.group}
  (u : Transporter (Points (SeparableClosure F) M.group) (extend (SeparableClosure F) M.group X))
  (hp : LieOrbitRepresentatives (rationalPoints M.group)
    (rationalStableOrbit (extend (SeparableClosure F) M.group X)) p)

include hp in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem representatives_at :
    LieOrbitRepresentatives (rationalPoints M.group) (rationalStableOrbit (newBase u)) p := by
  have he : MulAction.orbit G₀ (newBase u).val = MulAction.orbit G₀ (x₀).val := orbit_smul _ _
  unfold rationalStableOrbit
  rw [he]
  exact hp

variable [IsAffine M.group.X.left] [LocallyOfFiniteType M.group.X.hom]

/-- Refinement labels are exactly the rational classes at the new
origin. The class of each rational representative is unchanged. -/
def classEquiv : I ≃ RationalClasses G₀ (newBase u) := by
  have h := extend_representatives (representatives_at u hp)
  refine Equiv.ofBijective (fun c => Quotient.mk _ ⟨_, h.mem c⟩) ⟨?_, ?_⟩
  · exact fun i j hij => h.separates i j (Quotient.exact hij.symm)
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      obtain ⟨c, hc⟩ := h.covers a.val a.property
      exact ⟨c, (Quotient.sound hc).symm⟩

/-- The ordinary weight may be computed with any set of geometric
transporters for the classes at the new origin. -/
theorem rationalFactor_eq_weight (d : TorusH1 F Ω T₀ ≃* TorusClasses F Ω T₀)
    (hd : IsTorusClassMap F Ω T₀ d) (B : LieClassPoints G₀ (newBase u)) (i : I) :
    D.orbit.rationalFactor (p i) = (D.orbit.value u : ℂ) *
      D.ordinaryWeight u d (B.repr (classEquiv u hp i)) := by
  let g := B.repr (classEquiv u hp i)
  have h := extend_representatives (representatives_at u hp)
  have hz : g.val • (newBase u).val ∈ MulAction.orbit G₀ (newBase u).val ∩
      fixedPoints (Ω ≃ₐ[F] Ω) (Additive (lieKernel M.group Ω)) := ⟨⟨_, rfl⟩, g.property⟩
  have he : (extend Ω M.group (p i)).val ∈
      MulAction.orbit (fixedGroup (Ω ≃ₐ[F] Ω) G₀) (g.val • (newBase u).val) :=
    Quotient.exact (B.class_repr (classEquiv u hp i)).symm
  change D.orbit.factor _ = _
  rw [← D.orbit.factor_rebase u, (D.orbit.rebase u).factor_of_orbit (h.mem i) hz he,
    D.orbit.factor_rebase u]
  exact D.factor_at_transporter u d hd g

end Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
