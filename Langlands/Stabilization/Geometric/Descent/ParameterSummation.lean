import Langlands.Stabilization.Geometric.Descent.ParameterComparison

/-! # Summation over matched parameters and the adelic fibre -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G D : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
  {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (hG : IsConnectedReductive G)
local notation "f" => dualCentreMap hI hG i
local notation "Y" => WeylData.Fibre (base h) f (WeylData.cocycle (base h))
local notation "τG" => (tamagawaFactor (chosenChoice F G hG) : ℂ)
local notation "τI" => (tamagawaFactor (chosenChoice F I hI) : ℂ)
private abbrev descendantTau (B : GaloisEllipticTriple F R) : ℂ :=
  tamagawaFactor (chosenChoice F B.H B.quasiSplit.isConnectedReductive)
private abbrev outerOrder (B : GaloisEllipticTriple F R) : ℂ := Nat.card B.D.Out
local notation "τB" => descendantTau B
local notation "oB" => outerOrder B

include hG in
/-- Local triviality also holds for a descendant parameter with empty fibre. -/
theorem cocycle_local (h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum) :
    (base h).cocycle ∈ localKernel (dualCentreRep hI) := by
  obtain ⟨z, hz, he⟩ := (realizes_iff hI (E.centralizerChoice hi hI) N
    (E.centralizer_elliptic hi hI hG) s).mp ⟨_, h⟩
  have heq := (base h).cocycle_unique z (fun σ => (he σ).symm)
  exact heq ▸ hz

/-- One representative per element of the parameter fibre. -/
abbrev Selection (M : DualModel F G L)
    (h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum) :=
  (y : (base h).Fibre f (base h).cocycle) → {c : MatchedPair M h // c.parameter hG = y}

variable {U : Type*}

/-- The inner summation of (6.4), using the Weyl component quotient and
 the ambient outer classes with a fixed descendant coset. -/
def row (c : Selection hG M h) (b : U → ℂ) (Δ : MatchedPair M h → U → ℂ) : ℂ :=
  τG * τB⁻¹ * ∑ᶠ y : Y, (Nat.card (c y).val.pairClasses : ℂ)⁻¹ *
    (Nat.card (c y).val.weyl.components : ℂ)⁻¹ * ∑ᶠ u, b u * Δ (c y).val u

/-- Descent of transfer factors is needed only for unipotent labels with
 nonzero coefficient. -/
theorem factor (c : Selection hG M h) (b : U → ℂ) (Δ : MatchedPair M h → U → ℂ)
    (δ : U → ℂ) (θ : Y → ℂ) (hΔ : ∀ y u, b u ≠ 0 → Δ (c y).val u = θ y * δ u) :
    row hG c b Δ = τG * τB⁻¹ * (oB⁻¹ *
      (∑ᶠ y, (Nat.card ((base h).shifts f) : ℂ) * θ y) * ∑ᶠ u, b u * δ u) := by
  unfold row
  congr 1
  conv_rhs => lhs; rw [mul_finsum]
  rw [finsum_mul]
  apply finsum_congr
  intro y
  have he : (∑ᶠ u, b u * Δ (c y).val u) = θ y * ∑ᶠ u, b u * δ u := by
    rw [mul_finsum]
    apply finsum_congr
    intro u
    by_cases hu : b u = 0
    · simp [hu]
    rw [hΔ y u hu, mul_left_comm]
  rw [he, (c y).val.weight hG]
  ring

/-- Passage to (6.5) and orthogonality for a nonempty fibre. -/
theorem average (c : Selection hG M h) (b : U → ℂ) (Δ : MatchedPair M h → U → ℂ)
    (δ : U → ℂ) (θ : Y → ℂ) (hΔ : ∀ y u, b u ≠ 0 → Δ (c y).val u = θ y * δ u)
    (y₀ : Y) (χ : AddChar (twists f) ℂ)
    (hθ : ∀ k, θ (WeylData.translate k y₀) = θ y₀ * χ k) :
    row hG c b Δ = if χ = 0 then τG * τB⁻¹ *
      (oB⁻¹ * (θ y₀ * Nat.card (twists f)) * ∑ᶠ u, b u * δ u) else 0 := by
  have : Finite (twists f) := (E.order hi hI hG).1
  rw [factor hG c b Δ δ θ hΔ, WeylData.sum_character y₀ θ χ hθ, mul_ite, ite_mul,
    mul_ite, mul_zero, zero_mul, mul_zero]

variable [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]
local notation "C" => AdelicallyConjugateClasses (F := F) x

/-- For a rational adelic base point the phase is constant on the twist
 fibre. The relative phase law recovers the unrestricted sum over rational
 classes, also when this parameter has no ambient lift. -/
theorem rational (H : HasseData (D := D) hI hG i)
    (c : Selection hG M h) (b : U → ℂ) (Δ : MatchedPair M h → U → ℂ)
    (δ : U → ℂ) (θ : ℂ) (hΔ : ∀ y u, b u ≠ 0 → Δ (c y).val u = θ * δ u)
    (v : C → ℂ) (hv : ∀ z, v z = H.phase hi ⟨(base h).cocycle, cocycle_local hG h⟩ z *
      (τI * τB⁻¹ * (oB⁻¹ * θ * ∑ᶠ u, b u * δ u))) :
    row hG c b Δ = ∑ᶠ z, v z := by
  rw [H.sum_of_phase hi _ _ v hv, ← (base h).fibre_nonempty]
  split
  next hy =>
      obtain ⟨y₀⟩ := hy
      rw [average hG c b Δ δ (fun _ => θ) hΔ y₀ 0 (fun _ => by simp), ite_eq_left rfl]
      have hm := H.multiplicity hi E
      have hn : τI ≠ 0 := by
        intro hz
        have : Finite C := H.finite_classes hi
        have : Nonempty C := ⟨(H.pairing hi).symm 0⟩
        have hp : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        apply hp
        rw [← hm, hz, inv_zero, mul_zero, zero_mul]
      rw [← hm]
      field_simp
  next hy =>
      have : IsEmpty Y := not_nonempty_iff.mp hy
      rw [row, finsum_of_isEmpty, mul_zero]

end Langlands.Stabilization.Geometric.Descent.Parameter.MatchedPair
