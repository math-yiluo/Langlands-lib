import Langlands.AbelianScheme.RationalHodgeMorphismLifting
import Langlands.AbelianScheme.RationalActionBasisLift
import Langlands.AlgebraicGeometry.Picard.PolarizationInfinitesimalReflection

/-! # The rational action criterion for a marked Hodge step -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "q" => quotientBaseMap I
local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B

variable (e : Rationalization.of (quotientBaseChange I B) ≅ Rationalization.of (quotientBaseChange I A))
  {a : Hom0 (quotientBaseChange I A) (quotientBaseChange I A)}
  {b : Hom0 (quotientBaseChange I B) (quotientBaseChange I B)}

local notation "pullA" => deRhamRationalPullback (A := A) (B := A) hI U U
local notation "pullB" => deRhamRationalPullback (A := B) (B := B) hI V V
local notation "pullMark" => deRhamRationalPullback (A := B) (B := A) hI V U e.hom
local notation "step" => markedHodgeF1 (A := B) (B := A) hI V U e

/-- Invariance of a transported step under a single reduced rational endomorphism. -/
def markedHodgeF1Stable (a : Hom0 A₀ A₀) : Prop :=
  ∀ z ∈ step, pullA a z ∈ step

private theorem deRham_mark_intertwine
    (he : comp0 B₀ B₀ A₀ b e.hom = comp0 B₀ A₀ A₀ e.hom a) (z : H1 A.X.hom U) :
    pullMark (pullA a z) = pullB b (pullMark z) := by
  have h := congrArg (deRhamRationalPullback (A := B) (B := A) hI V U) he
  rw [deRhamRationalPullback_comp (A := B) (B := B) (C := A) hI V V U,
    deRhamRationalPullback_comp (A := B) (B := A) (C := A) hI V U U] at h
  exact LinearMap.congr_fun h.symm z

/-- After intertwining by the marking, preservation on the lift is equivalent
to preservation of its transported Hodge step on the reference. -/
theorem markedHodgeF1Stable_iff
    (he : comp0 B₀ B₀ A₀ b e.hom = comp0 B₀ A₀ A₀ e.hom a) :
    markedHodgeF1Stable (A := A) (B := B) hI U V e a ↔
      ∀ z ∈ hodgeF1 B.X.hom V, pullB b z ∈ hodgeF1 B.X.hom V := by
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := (deRhamRationalPullbackEquiv (A := B) (B := A) hI V U e).surjective z
    change pullMark w ∈ hodgeF1 B.X.hom V at hz
    change pullB b (pullMark w) ∈ _
    rw [← deRham_mark_intertwine (A := A) (B := B) hI U V e he]
    exact h w hz
  · intro h z hz
    change pullMark (pullA a z) ∈ hodgeF1 B.X.hom V
    rw [deRham_mark_intertwine (A := A) (B := B) hI U V e he]
    exact h _ hz

/-- A lifted rational endomorphism that intertwines the mark makes the
transported Hodge step invariant. -/
theorem markedHodgeF1Stable_of_liftedEndomorphism (f : Hom0 B B)
    (he : comp0 B₀ B₀ A₀ (rationalBaseChangeHom q f) e.hom = comp0 B₀ A₀ A₀ e.hom a) :
    markedHodgeF1Stable (A := A) (B := B) hI U V e a :=
  (markedHodgeF1Stable_iff (A := A) (B := B) hI U V e he).mpr
    (deRhamRationalPullback_maps_hodgeF1_of_map (A := B) (B := B) hI V V f)

variable {D : Type v} [Ring D] [Algebra ℚ D]

/-- If the reduced actions intertwine and preserve the transported step,
the source action lifts on the fixed abelian scheme. -/
theorem exists_rationalAction_of_markedHodgeStable
    (ρ : D →ₐ[ℚ] End0 A₀) (σ : D →ₐ[ℚ] End0 B₀)
    (he : ∀ a, comp0 B₀ B₀ A₀ (σ a).asHom e.hom = comp0 B₀ A₀ A₀ e.hom (ρ a).asHom)
    (h : ∀ a, markedHodgeF1Stable (A := A) (B := B) hI U V e (ρ a).asHom) :
    ∃ τ : D →ₐ[ℚ] End0 B, (rationalBaseChangeEnd q B).comp τ = σ := by
  let j := rationalBaseChangeEnd q B
  have hsq : RingHom.ker (Ideal.Quotient.mk I) * RingHom.ker (Ideal.Quotient.mk I) = ⊥ := by
    simpa only [Ideal.mk_ker] using hI
  let : Surjective q := PolarizedFiniteLevel.specMap_surjective_of_squareZero_ker
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hsq
  have hmem (a : D) : σ a ∈ j.range := by
    have ha := (markedHodgeF1Stable_iff (A := A) (B := B) hI U V e (he a)).mp (h a)
    obtain ⟨f, hf⟩ := exists_rationalLift_of_deRhamPreservation (A := B) (B := B) hI V V (σ a).asHom ha
    exact ⟨CategoryTheory.End.of f, CategoryTheory.End.ext hf⟩
  let E := rationalBaseChangeEndRangeEquiv q B
  refine ⟨E.symm.toAlgHom.comp (σ.codRestrict j.range hmem), ?_⟩
  apply AlgHom.ext
  intro a
  exact congrArg Subtype.val (E.apply_symm_apply ⟨σ a, hmem a⟩)

end Langlands.AbelianScheme
