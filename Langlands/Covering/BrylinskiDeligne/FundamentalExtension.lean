import Langlands.Covering.BrylinskiDeligne.SecondTwistLattice
import Langlands.Covering.Dual.FundamentalExtension

/-! # The fundamental extension and the L-group extension of a lattice datum

For a lattice datum `(Q, 𝓔, f)` of a split pinning over a field `F`, a positive integer `n` and a
bimultiplicative pairing `h` on `Fˣ/Fˣⁿ` with values in `ℂˣ`, the restriction of `Q` to the
congruence lattice `Y_{Q,n}` and the sublattice `Y^sc_{Q,n}` are first-twist data. The Baer sum of
its quadratic first twist and of the character-dual second twist of the lattice extension of
Gan–Gao (5.1) is the fundamental extension of `Fˣ/Fˣⁿ` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}`; pushing out and pulling back gives the L-group extension. -/

noncomputable section

universe u v x y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology

namespace Langlands.Covering.BrylinskiDeligne

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G}

section FirstTwist

variable (Q : WeylInvariantQuadraticForm p) (n : ℕ) [NeZero n]

/-- The restriction of `Q` to the congruence lattice `Y_{Q,n}`. -/
def congruenceQuadraticForm : QuadraticForm ℤ (congruenceLattice (polarization Q.form) n) :=
  Q.form.comp (congruenceLatticeInclusion (polarization Q.form) n)

omit [NeZero n] in
@[simp] theorem congruenceQuadraticForm_apply (y : congruenceLattice (polarization Q.form) n) :
    congruenceQuadraticForm Q n y = Q.form (y : cocharacterLattice p.torus) :=
  rfl

omit [NeZero n] in
/-- On `Y_{Q,n}` the polarization of `Q` takes values in `nℤ`. -/
theorem degree_dvd_polarBilin_congruenceQuadraticForm
    (x y : congruenceLattice (polarization Q.form) n) :
    (n : ℤ) ∣ (congruenceQuadraticForm Q n).polarBilin x y :=
  x.property (y : cocharacterLattice p.torus)

/-- On `Y^sc_{Q,n}` the form `Q` takes values in `nℤ`. -/
theorem degree_dvd_congruenceQuadraticForm {y : congruenceLattice (polarization Q.form) n}
    (hy : y ∈ modifiedCorootLattice Q n) : (n : ℤ) ∣ congruenceQuadraticForm Q n y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    change (n : ℤ) ∣ Q.form (Dual.corootScale p.rootDatum Q.form n i • p.rootDatum.coroot i)
    rw [QuadraticMap.map_smul, smul_eq_mul, mul_assoc]
    exact Dvd.dvd.mul_left ((Dual.degree_dvd_mul_coroot_value_iff p.rootDatum Q.form n
      (Int.natCast_pos.mpr (Nat.pos_of_neZero n)) i _).mpr dvd_rfl) _
  | zero => rw [map_zero]; exact dvd_zero _
  | add x y _ _ hx hy =>
    have h := degree_dvd_polarBilin_congruenceQuadraticForm Q n x y
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at h
    have e : congruenceQuadraticForm Q n (x + y) =
        congruenceQuadraticForm Q n (x + y) - congruenceQuadraticForm Q n x -
          congruenceQuadraticForm Q n y + congruenceQuadraticForm Q n x +
          congruenceQuadraticForm Q n y := by ring
    rw [e]
    exact dvd_add (dvd_add h hx) hy
  | smul a x _ hx =>
    rw [QuadraticMap.map_smul]
    exact Dvd.dvd.mul_left hx _

/-- The first-twist data of `(Q, n)` and a bimultiplicative pairing on `Fˣ/Fˣⁿ`: the form `Q` on
`Y_{Q,n}` and the sublattice `Y^sc_{Q,n}`. -/
def firstTwistData (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ) :
    Dual.FirstTwistData (UnitsModPow F n) (congruenceLattice (polarization Q.form) n) where
  n := n
  n_pos := Nat.pos_of_neZero n
  Q := congruenceQuadraticForm Q n
  M := modifiedCorootLattice Q n
  polar_dvd := degree_dvd_polarBilin_congruenceQuadraticForm Q n
  value_dvd _ := degree_dvd_congruenceQuadraticForm Q n
  pairing := h
  pairing_pow a b := by
    rw [← MonoidHom.pow_apply, ← map_pow, UnitsModPow.pow_eq_one, map_one, MonoidHom.one_apply]

/-- The first-twist cocycle of `(Q, n, h)`: `c₁(a, b)(y) = h(a, b) ^ Q(y)` for `y` in `Y_{Q,n}`. -/
@[simp] theorem firstTwistData_c₁_apply_mk (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)
    (a b : UnitsModPow F n) (y : congruenceLattice (polarization Q.form) n) :
    (firstTwistData Q n h).c₁ a b (Multiplicative.ofAdd (Submodule.Quotient.mk y)) =
      h a b ^ Q.form (y : cocharacterLattice p.torus) :=
  rfl

/-- The character group of `Y_{Q,n}/Y^sc_{Q,n}`. -/
abbrev LatticeQuotientCharacter : Type _ :=
  Dual.Character
    (Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n))

end FirstTwist

section Fundamental

variable {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (n : ℕ) [NeZero n] (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)

/-- The group of the fundamental extension of a lattice datum. -/
abbrev Fundamental : Type _ :=
  (firstTwistData Q n h).Fundamental (secondTwistLatticeExtension 𝔈 n)

/-- The fundamental extension `E₁ + E₂` of `Fˣ/Fˣⁿ` by the character group of
`Y_{Q,n}/Y^sc_{Q,n}`: the Baer sum of the first twist, with cocycle
`c₁(a, b)(y) = h(a, b) ^ Q(y)`, and of the second twist, the character dual of the lattice
extension of Gan–Gao (5.1) pulled back along `a ↦ h(·, a)`. -/
def fundamentalExtension :
    GroupExtension (LatticeQuotientCharacter Q n) (Fundamental 𝔈 n h) (UnitsModPow F n) :=
  (firstTwistData Q n h).fundamentalExtension (secondTwistLatticeExtension 𝔈 n)

theorem fundamentalExtension_central :
    (fundamentalExtension 𝔈 n h).inl.range ≤ Subgroup.center (Fundamental 𝔈 n h) :=
  (firstTwistData Q n h).fundamentalExtension_central (secondTwistLatticeExtension 𝔈 n)

/-- For a skew pairing the fundamental extension is commutative. -/
theorem fundamental_commute (skew : ∀ a b, h b a = (h a b)⁻¹) (z z' : Fundamental 𝔈 n h) :
    Commute z z' :=
  (firstTwistData Q n h).fundamental_commute (secondTwistLatticeExtension 𝔈 n) skew z z'

/-- A family of characters `χ̃ a` of the lattice extension (5.1), with `χ̃ a` restricting to
`h(·, a)` on `Fˣ/Fˣⁿ` and `χ̃ (a b) = (c₁(a, b) ∘ p) · χ̃ a · χ̃ b`, splits the fundamental
extension: `a ↦ [(1, a), (a, χ̃ a)]`. -/
def fundamentalSplitting (χ : UnitsModPow F n → Dual.Character (SecondTwistLattice 𝔈 n))
    (hχ : ∀ a b, χ a ((secondTwistLatticeExtension 𝔈 n).inl b) = h b a)
    (hmul : ∀ a a', χ (a * a') =
      ((firstTwistData Q n h).c₁ a a').comp (secondTwistLatticeExtension 𝔈 n).rightHom *
        (χ a * χ a')) :
    (fundamentalExtension 𝔈 n h).Splitting :=
  (firstTwistData Q n h).fundamentalSplitting (secondTwistLatticeExtension 𝔈 n) χ hχ hmul

theorem fundamentalSplitting_apply
    (χ : UnitsModPow F n → Dual.Character (SecondTwistLattice 𝔈 n))
    (hχ : ∀ a b, χ a ((secondTwistLatticeExtension 𝔈 n).inl b) = h b a)
    (hmul : ∀ a a', χ (a * a') =
      ((firstTwistData Q n h).c₁ a a').comp (secondTwistLatticeExtension 𝔈 n).rightHom *
        (χ a * χ a')) (a : UnitsModPow F n) :
    fundamentalSplitting 𝔈 n h χ hχ hmul a =
      (firstTwistData Q n h).fundamentalMk (secondTwistLatticeExtension 𝔈 n)
        ((firstTwistData Q n h).sectionMap a) a (χ a)
        ((firstTwistData Q n h).projection_sectionMap a) (hχ a) :=
  rfl

section LGroup

variable {H : Type x} [Group H] {W : Type y} [Group W]
  (ζ : LatticeQuotientCharacter Q n →* Subgroup.center H) (ρ : W →* UnitsModPow F n)

/-- The group of the L-group extension of a lattice datum. -/
abbrev LGroup : Type _ :=
  Dual.PushoutPullback (fundamentalExtension 𝔈 n h) (fundamentalExtension_central 𝔈 n h) ζ ρ

/-- The L-group extension of `W` by `H`: the fundamental extension pushed out along a
homomorphism `ζ` from the character group of `Y_{Q,n}/Y^sc_{Q,n}` to the centre of `H` and pulled
back along `ρ : W → Fˣ/Fˣⁿ`. -/
def lGroupExtension : GroupExtension H (LGroup 𝔈 n h ζ ρ) W :=
  Dual.pushoutPullbackExtension (fundamentalExtension 𝔈 n h) (fundamentalExtension_central 𝔈 n h)
    ζ ρ

/-- The canonical splitting of the L-group extension over the kernel of `ρ`. -/
def lGroupKerSplitting : ρ.ker →* LGroup 𝔈 n h ζ ρ :=
  Dual.pushoutPullbackKerSplitting (fundamentalExtension 𝔈 n h)
    (fundamentalExtension_central 𝔈 n h) ζ ρ

@[simp] theorem lGroupExtension_rightHom_kerSplitting (w : ρ.ker) :
    (lGroupExtension 𝔈 n h ζ ρ).rightHom (lGroupKerSplitting 𝔈 n h ζ ρ w) = w :=
  rfl

end LGroup

end Fundamental

end Langlands.Covering.BrylinskiDeligne
