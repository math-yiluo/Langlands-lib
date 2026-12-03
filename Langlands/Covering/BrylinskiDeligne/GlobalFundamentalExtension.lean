import Langlands.Covering.BrylinskiDeligne.FundamentalExtension
import Langlands.Covering.Dual.GlobalFundamentalExtension

/-! # The global fundamental extension and L-group extension of a lattice datum

For a lattice datum `(Q, 𝓔, f)` of a split pinning over a field `F` and a positive integer `n`,
take a skew bimultiplicative pairing `h` with `n`-torsion values in `ℂˣ` on a commutative group
`A`, trivial on `R × R` for a subgroup `R`, and a homomorphism `Fˣ/Fˣⁿ → A` with image in `R`.
This file forms the global fundamental extension of `A ⧸ R` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}` and its L-group extension. In Gan–Gao §13.2, for a number field `F`, the
group `A` is `𝔸ˣ/𝔸ˣⁿ` for the ideles `𝔸ˣ` of `F`, `R` is the image of `Fˣ`, `A ⧸ R` is
`𝔸ˣ/Fˣ𝔸ˣⁿ`, and `h` is the global Hilbert symbol composed with an embedding of roots of unity
into `ℂˣ`. -/

noncomputable section

universe u v w x y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology

namespace Langlands.Covering.BrylinskiDeligne

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G}

section FirstTwist

variable (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n] {A : Type w} [CommGroup A]
  (h : A →* A →* ℂˣ) (hpow : ∀ a b, h a b ^ n = 1)

/-- The first-twist data of `(Q, n)` and a bimultiplicative pairing with `n`-torsion values on a
commutative group `A`: the form `Q` on `Y_{Q,n}` and the sublattice `Y^sc_{Q,n}`. -/
def firstTwistDataOn :
    Dual.FirstTwistData A (congruenceLattice (polarization Q.form) n) where
  n := n
  n_pos := Nat.pos_of_neZero n
  Q := congruenceQuadraticForm Q n
  M := modifiedCorootLattice Q n
  polar_dvd := degree_dvd_polarBilin_congruenceQuadraticForm Q n
  value_dvd _ := degree_dvd_congruenceQuadraticForm Q n
  pairing := h
  pairing_pow := hpow

@[simp] theorem firstTwistDataOn_pairing (a b : A) :
    (firstTwistDataOn Q n h hpow).pairing a b = h a b :=
  rfl

/-- On `A = Fˣ/Fˣⁿ` these are the first-twist data of the local construction. -/
theorem firstTwistDataOn_unitsModPow (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)
    (hpow : ∀ a b, h a b ^ n = 1) : firstTwistDataOn Q n h hpow = firstTwistData Q n h :=
  rfl

/-- Pulling the first-twist data back along `φ : A' → A` gives the first-twist data of the same
`(Q, n)` on `A'` with the pairing `(a, b) ↦ h(φ a, φ b)`. -/
theorem firstTwistDataOn_comap {A' : Type*} [CommGroup A'] (φ : A' →* A) :
    (firstTwistDataOn Q n h hpow).comap φ =
      firstTwistDataOn Q n ((h.compl₂ φ).comp φ) (fun a b => hpow (φ a) (φ b)) :=
  rfl

end FirstTwist

section Global

variable {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (n : ℕ) [NeZero n] {A : Type w} [CommGroup A]
  (h : A →* A →* ℂˣ) (hpow : ∀ a b, h a b ^ n = 1)
  (R : Subgroup A) (trivial : ∀ r s : R, h (r : A) (s : A) = 1)
  (skew : ∀ a b : A, h b a = (h a b)⁻¹)
  (j : UnitsModPow F n →* A) (hj : ∀ b, j b ∈ R)

/-- The lattice extension of Gan–Gao (5.1), typed as an extension of the quotient of `Y_{Q,n}` by
the sublattice of the first-twist data of `(Q, n, h)`, which is `Y^sc_{Q,n}`. -/
abbrev latticeExtensionOn :
    GroupExtension (UnitsModPow F n) (SecondTwistLattice 𝔈 n)
      (Multiplicative
        (congruenceLattice (polarization Q.form) n ⧸ (firstTwistDataOn Q n h hpow).M)) :=
  secondTwistLatticeExtension 𝔈 n

/-- The group of the global fundamental extension of a lattice datum. -/
abbrev GlobalFundamental : Type _ :=
  (firstTwistDataOn Q n h hpow).GlobalFundamental (K := UnitsModPow F n)
    (E := SecondTwistLattice 𝔈 n) R trivial skew j hj (latticeExtensionOn 𝔈 n h hpow)

/-- The global fundamental extension `E₁ + E₂` of `A ⧸ R` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}`: the Baer sum of the first twist with cocycle
`c₁(a, b)(y) = h(a, b) ^ Q(y)` divided by the lifted copy of `R`, and of the character dual of
the lattice extension of Gan–Gao (5.1) pulled back along `[a] ↦ h(j ·, a)`. -/
def globalFundamentalExtension :
    GroupExtension (LatticeQuotientCharacter Q n) (GlobalFundamental 𝔈 n h hpow R trivial skew j hj)
      (A ⧸ R) :=
  ((firstTwistDataOn Q n h hpow).globalFundamentalExtension (K := UnitsModPow F n)
    (E := SecondTwistLattice 𝔈 n) R trivial skew j hj (latticeExtensionOn 𝔈 n h hpow) :)

theorem globalFundamentalExtension_central :
    (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj).inl.range ≤
      Subgroup.center (GlobalFundamental 𝔈 n h hpow R trivial skew j hj) :=
  ((firstTwistDataOn Q n h hpow).globalFundamentalExtension_central (K := UnitsModPow F n)
    (E := SecondTwistLattice 𝔈 n) R trivial skew j hj (latticeExtensionOn 𝔈 n h hpow) :)

/-- The global fundamental extension is commutative. -/
theorem globalFundamental_commute (z z' : GlobalFundamental 𝔈 n h hpow R trivial skew j hj) :
    Commute z z' :=
  ((firstTwistDataOn Q n h hpow).globalFundamental_commute (K := UnitsModPow F n)
    (E := SecondTwistLattice 𝔈 n) R trivial skew j hj (latticeExtensionOn 𝔈 n h hpow) :) z z'

section LGroup

variable {H : Type x} [Group H] {W : Type y} [Group W]
  (ζ : LatticeQuotientCharacter Q n →* Subgroup.center H) (ρ : W →* A ⧸ R)

/-- The group of the global L-group extension of a lattice datum. -/
abbrev GlobalLGroup : Type _ :=
  Dual.PushoutPullback (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj)
    (globalFundamentalExtension_central 𝔈 n h hpow R trivial skew j hj) ζ ρ

/-- The global L-group extension of `W` by `H`: the global fundamental extension pushed out along
a homomorphism `ζ` from the character group of `Y_{Q,n}/Y^sc_{Q,n}` to the centre of `H` and
pulled back along `ρ : W → A ⧸ R`. -/
def globalLGroupExtension :
    GroupExtension H (GlobalLGroup 𝔈 n h hpow R trivial skew j hj ζ ρ) W :=
  Dual.pushoutPullbackExtension (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj)
    (globalFundamentalExtension_central 𝔈 n h hpow R trivial skew j hj) ζ ρ

/-- The canonical splitting of the global L-group extension over the kernel of `ρ`. -/
def globalLGroupKerSplitting : ρ.ker →* GlobalLGroup 𝔈 n h hpow R trivial skew j hj ζ ρ :=
  Dual.pushoutPullbackKerSplitting (globalFundamentalExtension 𝔈 n h hpow R trivial skew j hj)
    (globalFundamentalExtension_central 𝔈 n h hpow R trivial skew j hj) ζ ρ

@[simp] theorem globalLGroupExtension_rightHom_kerSplitting (w : ρ.ker) :
    (globalLGroupExtension 𝔈 n h hpow R trivial skew j hj ζ ρ).rightHom
      (globalLGroupKerSplitting 𝔈 n h hpow R trivial skew j hj ζ ρ w) = w :=
  rfl

end LGroup

end Global

end Langlands.Covering.BrylinskiDeligne
