import Langlands.Covering.KazhdanPatterson.BruhatTorus
import Langlands.Covering.KazhdanPatterson.WeylBraid

/-! # Coroot commutators of the canonical lifts -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped commutatorElement

universe u v

variable {r : ℕ} {F A : Type u} {W : Type v} [Field F] [CommGroup A] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

local notation "M" => powerMonomialLiftData e hq he

private def corootColumns (i : Fin r) (x : Fˣ) : Fin (r + 1) → Fˣ :=
  Pi.mulSingle i.castSucc x * Pi.mulSingle i.succ x⁻¹

private theorem toGL_powerSimpleCoroot (i : Fin r) (x : Fˣ) :
    toGL (q ((M).simpleCoroot i x)) = monomialRepresentative 1 (corootColumns i x) := by
  rw [(M).simpleCoroot_projects, monomialRepresentative, map_one, one_mul]
  change toGL (slDiagonalMatrix r F ((simpleCorootCoordinates r Fˣ).symm (Pi.mulSingle i x))) =
    diagonalUnits (corootColumns i x)
  apply Units.ext
  change Matrix.diagonal (fun j => (↑(((simpleCorootCoordinates r Fˣ).symm
    (Pi.mulSingle i x)).val j) : F)) = Matrix.diagonal (fun j => (↑(corootColumns i x j) : F))
  rw [simpleCorootCoordinates_symm_mulSingle]
  rfl

include hc hk in
private theorem powerSimpleCoroot_conj (i j : Fin r) (x y : Fˣ) :
    (M).simpleCoroot i x * (M).simpleCoroot j y * ((M).simpleCoroot i x)⁻¹ =
      (M).simpleCoroot j (corootColumns i x j.castSucc / corootColumns i x j.succ * y) *
        ((M).simpleCoroot j (corootColumns i x j.castSucc / corootColumns i x j.succ))⁻¹ := by
  let g := (M).simpleCoroot i x
  let d := corootColumns i x
  let w := rootWeylPowerLift e hq j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne
  let a := d j.castSucc / d j.succ
  have h (t : Fˣ) : g * w t * g⁻¹ = w (a * t) :=
    monomial_conj_rootWeylPowerLift e hq hc hk g 1 d
      (toGL_powerSimpleCoroot e hq he i x) _ _ _ t
  change g * (w y * (w 1)⁻¹) * g⁻¹ = (w (a * y) * (w 1)⁻¹) * (w a * (w 1)⁻¹)⁻¹
  calc
    _ = (g * w y * g⁻¹) * (g * w 1 * g⁻¹)⁻¹ := by group
    _ = w (a * y) * (w a)⁻¹ := by rw [h, h, mul_one]
    _ = _ := by group

include hc hk in
private theorem powerSimpleCoroot_commutator_eq (i j : Fin r) (x y : Fˣ) :
    (M).simpleCorootCommutator i j x y =
      ((M).simpleCorootDefect j y (corootColumns i x j.castSucc / corootColumns i x j.succ))⁻¹ := by
  apply Subtype.ext
  let a := corootColumns i x j.castSucc / corootColumns i x j.succ
  change ⁅(M).simpleCoroot i x, (M).simpleCoroot j y⁆ =
    ((M).simpleCoroot j y * (M).simpleCoroot j a * ((M).simpleCoroot j (y * a))⁻¹)⁻¹
  rw [commutatorElement_def, powerSimpleCoroot_conj e hq he hc hk i j x y]
  change (M).simpleCoroot j (a * y) * ((M).simpleCoroot j a)⁻¹ * ((M).simpleCoroot j y)⁻¹ = _
  rw [mul_comm a y]
  group

private theorem corootColumns_ratio_of_lt {i j : Fin r} (hij : i < j) (x : Fˣ) :
    corootColumns i x j.castSucc / corootColumns i x j.succ =
      if (i : ℕ) + 1 = j then x⁻¹ else 1 := by
  have ha : j.castSucc ≠ i.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr hij).ne.symm
  have hb : j.succ ≠ i.castSucc := ((Fin.castSucc_lt_castSucc_iff.mpr hij).trans
    Fin.castSucc_lt_succ).ne.symm
  have hc' : j.succ ≠ i.succ := (Fin.succ_lt_succ_iff.mpr hij).ne.symm
  have hd : j.castSucc = i.succ ↔ (i : ℕ) + 1 = j := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp [corootColumns, Pi.mulSingle_apply, ha, hb, hc', hd]

include hc hk in
/-- Exact monomial conjugation determines the increasing-pair coroot commutators from
the symbol of the same-coroot defect. -/
theorem powerCorootSymbolRelations (ρ : q.ker →* A) (b : Fˣ →* Fˣ →* A)
    (diagonal : ∀ i x y, ρ ((M).simpleCorootDefect i x y) = b x y)
    (skew : ∀ x y, b x y * b y x = 1) : (M).CorootSymbolRelations ρ b where
  diagonal := diagonal
  crossing i j hij x y := by
    rw [powerSimpleCoroot_commutator_eq e hq he hc hk, map_inv, diagonal,
      corootColumns_ratio_of_lt hij]
    split
    · rw [map_inv, inv_inv]
      exact eq_inv_of_mul_eq_one_left (skew y x)
    · rw [map_one, inv_one]

/-- The Banks–Levy–Sepanski Bruhat representative with the Kazhdan–Patterson
determinant parameter. The arithmetic specialization uses the special-linear
Hilbert pushout, with inverse Hilbert values on the coroot defects. -/
noncomputable def powerBruhatKPCocycle (ρ : q.ker →* A) (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    CentralTwoCocycle (GeneralLinear r F) A :=
  twistedSectionCocycle (powerBruhatLiftData e hq he hc hk).sectionMap ρ hc H (c + 1)

/-- In Bruhat section coordinates the BLS representative uses the inverse Hilbert
symbol, and the additional Kazhdan–Patterson twist has exponent `c`. -/
theorem powerBruhatKPCocycle_apply (ρ : q.ker →* A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (g h : GeneralLinear r F) :
    powerBruhatKPCocycle e hq he hc hk ρ H c (g, h) =
      blsPullbackCocycle ((powerBruhatLiftData e hq he hc hk).sectionMap.centralCocycle ρ hc)
        H⁻¹ (g, h) * determinantTwist H c (g, h) :=
  kpPullbackCocycle_apply _ H c g h

/-- The torus formula for the constructed section reduces to the simple-coroot
evaluation by the inverse Hilbert symbol. -/
theorem powerBruhatKPCocycle_diagonal (ρ : q.ker →* A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (diagonal : ∀ i x y, ρ ((M).simpleCorootDefect i x y) = H⁻¹ x y)
    (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1) (t u : Fin r → Fˣ) :
    powerBruhatKPCocycle e hq he hc hk ρ H c (diagonalUnits t, diagonalUnits u) =
      torusPairing H c t u :=
  (powerBruhatLiftData e hq he hc hk).twistedSectionCocycle_diagonal (M) rfl ρ hc H c
    (powerCorootSymbolRelations e hq he hc hk ρ H⁻¹ diagonal skew) skew t u

end Langlands.KazhdanPatterson
