import Langlands.Endoscopy.TwistedTransferFactor.ChiOrbit
import Langlands.Endoscopy.TransferFactor.MWRoot

/-! # The twisted second term over the root fields -/

noncomputable section

namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor hiding rootArgument
open SimultaneousTransfer

universe u

/-- Data on the indivisible restricted roots. `z` and `s` stand for the
root norm and dual norm values. -/
structure RestrictedRoots (F : Type u) [Field F] where
  K : Type u
  [field : Field K]
  [algebra : Algebra F K]
  [galois : IsGalois F K]
  X : Type u
  [lattice : AddCommGroup X]
  ρ : Representation ℤ (K ≃ₐ[F] K) X
  R : Finset X
  stable : IsGaloisRootSet ρ R
  a : X → Kˣ
  adata : IsADatum ρ R a
  b : X → Bool
  s : X → ℂˣ
  z : X → Kˣ
  flag_fixed : ∀ σ, ∀ α ∈ R, b (ρ σ α) = b α
  dual_fixed : ∀ σ, ∀ α ∈ R, s (ρ σ α) = s α
  norm_galois : ∀ σ, ∀ α ∈ R, (z (ρ σ α) : K) = σ (z α : K)
  flag_neg : ∀ α ∈ R, b (-α) = b α
  dual_neg : ∀ α ∈ R, s (-α) = (s α)⁻¹
  norm_neg : ∀ α ∈ R, z (-α) = (z α)⁻¹
  regular : ∀ α ∈ R, rootArgument (b α) (s α) (z α) (a α) ≠ 0

attribute [instance] RestrictedRoots.field RestrictedRoots.algebra RestrictedRoots.galois
  RestrictedRoots.lattice

namespace RestrictedRoots

variable {F : Type u} [Field F] (D : RestrictedRoots F)

abbrev Orbit := ↥(orbits D.ρ D.R)

/-- A representative of a Galois orbit. -/
def rep (O : D.Orbit) : D.X := O.val.out

theorem rep_mem (O : D.Orbit) : D.rep O ∈ D.R := out_mem_of_mem_orbits D.stable O.property

/-- Negation on the set of Galois orbits. -/
def opp (O : D.Orbit) : D.Orbit := by
  classical
  exact ⟨Quotient.mk (orbitSetoid D.ρ) (-D.rep O),
    Finset.mem_image.mpr ⟨_, D.stable.neg_mem _ (D.rep_mem O), rfl⟩⟩

/-- Select one orbit in each pair of opposites, including the fixed points. -/
def Selects (P : D.Orbit → Prop) : Prop :=
  ∀ O, (P O ∨ P (D.opp O)) ∧ (P O → P (D.opp O) → D.opp O = O)

def Lifts (t : D.Orbit → D.Kˣ) : Prop :=
  ∀ O, IsOrbitLift D.ρ (D.rep O) (D.z (D.rep O)) (t O)

theorem norm_mem (α : D.X) (hα : α ∈ D.R) : D.z α ∈ rootFieldUnits D.ρ α := by
  intro σ hσ
  rw [← D.norm_galois σ α hα, hσ]

/-- The KS argument computed in the finite root field maps to the same expression
in the splitting field. -/
theorem argument_val (α : D.X) (hα : α ∈ D.R) :
    ((rootArgument (D.b α) (D.s α) (rootUnit _ (D.norm_mem α hα))
      (rootUnit _ (rootDatum_mem D.adata hα)) : rootField D.ρ α) : D.K) =
    rootArgument (D.b α) (D.s α) (D.z α) (D.a α) := by
  unfold rootArgument
  split_ifs <;> simp [rootUnit]

variable {D} {χ : D.X → D.Kˣ → ℂˣ}

/-- The contribution from `α` with the actual character on the finite root field. -/
def term (hχ : IsChiDatum D.ρ D.R χ) {α : D.X} (hα : α ∈ D.R) : RootTerm F where
  K := rootField D.ρ α
  finite := rootField_finite D.stable hα
  typeTwo := D.b α
  dualNorm := D.s α
  norm := rootUnit _ (D.norm_mem α hα)
  a := rootUnit _ (rootDatum_mem D.adata hα)
  χ := rootCharacter hχ hα
  nonzero := by
    intro h
    apply D.regular α hα
    rw [← D.argument_val α hα, h]
    rfl

/-- One factor for each actual Galois orbit. -/
def product (hχ : IsChiDatum D.ρ D.R χ) : RootProduct F where
  Orbit := D.Orbit
  term O := term (D := D) hχ (D.rep_mem O)

variable (D)

open Classical in
/-- The product of the changes of characters evaluated on the lifts. -/
def multiplier (P : D.Orbit → Prop) (t : D.Orbit → D.Kˣ) (χ χ' : D.X → D.Kˣ → ℂˣ) : ℂˣ :=
  ∏ O : {O // P O}, (χ' (D.rep O) (t O) / χ (D.rep O) (t O)) ^
    normExponent (D.b (D.rep O)) (D.s (D.rep O))

end RestrictedRoots

/-- Independence of orbit representatives and the exact multiplier for changing
χ-data in the second term. -/
def RestrictedRootsStatement : Prop :=
  ∀ {F : Type u} [Field F] (D : RestrictedRoots F),
    Function.Involutive D.opp ∧ (∃ P, D.Selects P) ∧ (∃ t, D.Lifts t) ∧
    ∀ {χ : D.X → D.Kˣ → ℂˣ} (hχ : IsChiDatum D.ρ D.R χ),
      (∀ (r : D.Orbit → D.X) (hr : ∀ O, r O ∈ D.R),
        (∀ O, Quotient.mk (orbitSetoid D.ρ) (r O) = O.val) →
        (RestrictedRoots.product (D := D) hχ).deltaII =
          ∏ O, (RestrictedRoots.term (D := D) hχ (hr O)).value) ∧
      ∀ {χ' : D.X → D.Kˣ → ℂˣ} (hχ' : IsChiDatum D.ρ D.R χ')
        {P : D.Orbit → Prop} {t : D.Orbit → D.Kˣ}, D.Selects P → D.Lifts t →
        (RestrictedRoots.product (D := D) hχ').deltaII /
          (RestrictedRoots.product (D := D) hχ).deltaII = D.multiplier P t χ χ'

end Langlands.Endoscopy.TwistedTransferFactor
