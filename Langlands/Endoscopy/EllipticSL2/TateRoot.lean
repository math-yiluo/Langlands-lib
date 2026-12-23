import Langlands.Endoscopy.EllipticSL2.LiftClass
import Langlands.Endoscopy.EllipticSL2.OrbitalInvariant
import Langlands.Endoscopy.LocalDuality.RealBoundary
import Langlands.Endoscopy.EllipticSL2.Auxiliary

/-! # The quadratic Tate character on the pinned class and the auxiliary pullback -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus LocalClassField
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

section General
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K) (hl : LocalClasses d)

local notation "H" => schemeTorus d
local notation "Y" => NormOneH1 F (Extension d) K
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

/-- The sign character on the cohomology of the norm-one torus. -/
def tateCharacter (hl : LocalClasses d) :
    letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
    NormOneH1 F (Extension d) K →* ℂˣ := by
  letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
  exact (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    (((scalarBoundaryEquiv (K := K) d).symm.trans (Classical.choose hl.1)).toMonoidHom)

theorem tateCharacter_boundary {a : Fˣ} {c : Y} (hc : IsNormBoundary F (Extension d) K a c) :
    (tateCharacter hl c : ℂ) = normSign (Extension d) a := by
  let := (H).comm
  rw [← (scalarBoundaryEquiv_spec _ _).mpr hc]
  change ((Classical.choose hl.1 ((scalarBoundaryEquiv (K := K) d).symm
    (scalarBoundaryEquiv d (QuotientGroup.mk a))) : ℤ) : ℂ) = _
  rw [MulEquiv.symm_apply_apply]
  exact Classical.choose_spec hl.1 a

theorem tateCharacter_div (x y : Y) :
    letI := (H).comm
    tateCharacter hl (x / y) = Data.SL2EllipticTorus.classSign F (Extension d) K x y := by
  let := (H).comm
  obtain ⟨a, rfl⟩ := (scalarBoundaryEquiv (K := K) d).surjective x
  obtain ⟨b, rfl⟩ := (scalarBoundaryEquiv (K := K) d).surjective y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
  apply Units.ext
  rw [classSign_boundary F (Extension d) K ((scalarBoundaryEquiv_spec u _).mp rfl)
    ((scalarBoundaryEquiv_spec v _).mp rfl), ← map_div]
  exact tateCharacter_boundary hl ((scalarBoundaryEquiv_spec (u / v) _).mp rfl)

theorem tateCharacter_liftClass (p : rootCover d) :
    tateCharacter (K := K) hl (liftClass p) = liftSign hl p := by
  let := (H).comm
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  apply Units.ext
  rw [liftSign_section_mul, normWeight_unit]
  exact tateCharacter_boundary hl ((scalarBoundaryEquiv_spec _ _).mp (liftClass_eq z u).symm)

variable (t : Fˣ) {p : rootCover d} {δ : SL(2, F)}

/-- The two occurrences of the lift in the auxiliary comparison cancel in cohomology. -/
theorem pinnedClass_mul_liftClass (h : Matches (rootProjection d p) δ) :
    letI := (H).comm
    pinnedClass (K := K) hl t h * liftClass p =
      scalarBoundaryEquiv d (QuotientGroup.mk (signedEntry hl t h)) := by
  let := (H).comm
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  have hu : (QuotientGroup.mk (u * u) : Fˣ ⧸ normSubgroup d) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨scalarUnits d u, Units.ext ?_⟩
    change Algebra.norm F (algebraMap F (Extension d) u.val) = u.val * u.val
    rw [norm_eq]
    simp [QuadraticAlgebra.norm_def]
  rw [pinnedClass, mul_assoc, liftClass_eq, ← map_mul, ← QuotientGroup.mk_mul, hu, map_one, mul_one]

include τ in
theorem tateCharacter_pinnedClass (h : Matches (rootProjection d p) δ) :
    (tateCharacter (K := K) hl (pinnedClass hl t h) : ℂ) = pinnedRoot t p δ := by
  let := (H).comm
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective p.val.2
  rw [← rootBoundary_eq_pinnedClass τ hl t hx h, rootBoundary, tateCharacter_div]
  exact classSign_lift τ hl t hx h (quadraticBoundaryClass_spec _ _ _ (deg) τ _)

/-- Evaluate the pinned class on the regular matched locus and extend by zero. -/
def tateRoot (K : Type) [Field K] [Algebra F K] [IsSepClosure F K]
    (hl : LocalClasses d) (t : Fˣ) (p : rootCover d) (δ : SL(2, F)) : ℂ :=
  if h : Matches (rootProjection d p) δ then
    (tateCharacter (K := K) hl (pinnedClass hl t h) : ℂ) else 0

include τ in
theorem tateRoot_eq (p : rootCover d) (δ : SL(2, F)) :
    tateRoot K hl t p δ = pinnedRoot t p δ := by
  by_cases h : Matches (rootProjection d p) δ
  · rw [tateRoot, dite_eq_left h, tateCharacter_pinnedClass τ hl t h]
  · simp [tateRoot, pinnedRoot, h]

/-- The genuine function defined by pairing with the nontrivial fixed point. -/
def tateRootFunction (τ : Extension d →ₐ[F] K) (hl : LocalClasses d) (t : Fˣ) (δ : SL(2, F)) :
    genuineSpace d :=
  ⟨fun p => tateRoot K hl t p δ, by
    simp only [tateRoot_eq τ hl]
    exact pinnedRoot_genuine hl t δ⟩

theorem tateRoot_auxiliary (ρ : (Extension d)ˣ →* ℂˣ) (r : auxiliaryPullback d) (δ : SL(2, F)) :
    (auxiliaryComparison ρ hl (tateRootFunction τ hl t δ)).val r.val.1 =
      tateRoot K hl t r.val.2 δ * (↑(tateCharacter (K := K) hl (liftClass r.val.2) * ρ r.val.1) : ℂ) := by
  rw [tateCharacter_liftClass, auxiliaryComparison_apply]
  rfl

theorem tateRoot_auxiliary_entry (ρ : (Extension d)ˣ →* ℂˣ) (r : auxiliaryPullback d)
    (h : Matches (rootProjection d r.val.2) δ) :
    (auxiliaryComparison ρ hl (tateRootFunction τ hl t δ)).val r.val.1 =
      normWeight d (-δ.val 0 1 * (t : F)) * (ρ r.val.1 : ℂ) := by
  let := (H).comm
  rw [tateRoot_auxiliary, tateRoot, dite_eq_left h, Units.val_mul, ← mul_assoc,
    ← Units.val_mul, ← map_mul, pinnedClass_mul_liftClass,
    tateCharacter_boundary hl ((scalarBoundaryEquiv_spec (signedEntry hl t h) _).mp rfl),
    ← normWeight_unit]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem tateCharacter_pairing (c : Y) (v : ℂˣ) :
    HasTorusValue F K H (quadraticKappa F (Extension d) K (deg) τ) c v ↔ tateCharacter hl c = v := by
  let := (H).comm
  have hp := quadraticKappa_pairing_div F (Extension d) K (deg) τ c 1 v
  rwa [← tateCharacter_div hl, div_one] at hp

end General

section Real
private local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
variable {d : ℝ} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[ℝ] ℂ)
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two ℝ (Extension d)
local notation "κ" => quadraticKappa ℝ (Extension d) ℂ (deg) τ
local notation "hl" => And.left ((And.left (And.right localStatement)) d)

theorem tateCharacter_real_pairing (c : NormOneH1 ℝ (Extension d) ℂ) (v : ℂˣ) :
    HasRealNormValue (Extension d) κ c v ↔ tateCharacter hl c = v := by
  let := (schemeTorus d).comm
  obtain ⟨a, rfl⟩ := (scalarBoundaryEquiv (K := ℂ) d).surjective c
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  have hu := (scalarBoundaryEquiv_spec (K := ℂ) (d := d) u _).mp rfl
  rw [hasRealNormValue_iff_sign _ (deg) τ hu, eq_comm, Units.ext_iff, Units.ext_iff,
    tateCharacter_boundary hl hu, (localStatement.2.1 d).2 u]
  split <;> simp

theorem pinnedClass_real_pairing (t : ℝˣ) {p : rootCover d} {δ : SL(2, ℝ)}
    (h : Matches (rootProjection d p) δ) (v : ℂˣ) :
    HasRealNormValue (Extension d) κ (pinnedClass hl t h) v ↔ (v : ℂ) = pinnedRoot t p δ := by
  rw [tateCharacter_real_pairing, Units.ext_iff, tateCharacter_pinnedClass τ hl t h, eq_comm]

end Real
end Langlands.Endoscopy.EllipticSL2
