import Langlands.RingTheory.Coalgebra.DoubleTwistDatumOfForms
import Langlands.Covering.BrylinskiDeligne.DistinguishedSplitting
import Langlands.Covering.BrylinskiDeligne.ModifiedCorootLattice
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # The twisting data of Weissman's L-group of a Brylinski–Deligne cover

For a Weyl-invariant quadratic form `Q` and a degree `n`, the class of `Q` modulo `n` is additive
on the congruence lattice `Y_{Q,n}` and vanishes on the span `Y^sc_{Q,n}` of the modified coroots,
so it defines `q : Y_{Q,n}/Y^sc_{Q,n} → ℤ/n`. For `n` even and a fair bisector `D` of `Q`, the
class of `D` modulo `2` descends to `c : Y_{Q,n}/Y^sc_{Q,n} × Y_{Q,n}/Y^sc_{Q,n} → ℤ/2` and is
symmetric there; for `n` odd, `c` is taken to be `0`. Over a `p`-adic field `F` containing the
`n`-th roots of unity, the `μₙ(F)`-valued `n`-th Hilbert symbol `H` on `Fˣ/Fˣⁿ` followed by a
character `ι : μₙ(F) → kˣ` is a bimultiplicative pairing `h = ι ∘ H` whose diagonal
`ε(e) = h(e, e)` is a character of order dividing `2`. These data give the twisting datum
`σ_m(e₁, e₂) = h(e₁, e₂)^{q(m)}`, `τ_e(a, b) = ε(e)^{c(a, b)}` of the central double twist
(Weissman, Constructions 3.7 and 3.11). -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GaloisCohomology
open Langlands.RingTheory.GroupAlgebraComodule

namespace Langlands.Covering.Dual

open Langlands.Covering.BrylinskiDeligne

section Lattice

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ) (hn : 0 < n)
  (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)

/-- The class of `Q` modulo `n` on the congruence lattice `Y_{Q,n}`; it is additive because the
polarization of `Q` takes values in `nℤ` on `Y_{Q,n}`. -/
def congruenceQuadraticClass : congruenceLattice Q.polarBilin n →+ ZMod n where
  toFun y := ((Q (y : Y) : ℤ) : ZMod n)
  map_zero' := by simp
  map_add' a b := by
    have hdiv : (n : ℤ) ∣ Q.polarBilin (a : Y) (b : Y) := a.2 (b : Y)
    have hpolar : Q ((a : Y) + b) = Q a + Q b + Q.polarBilin (a : Y) (b : Y) := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      ring
    rw [Submodule.coe_add, hpolar, Int.cast_add, Int.cast_add,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hdiv, add_zero]

theorem congruenceQuadraticClass_apply (y : congruenceLattice Q.polarBilin n) :
    congruenceQuadraticClass Q n y = ((Q (y : Y) : ℤ) : ZMod n) :=
  rfl

/-- The class of a bilinear form `D` modulo `2` on the congruence lattice `Y_{Q,n}`. -/
def congruenceBisectorClass (D : LinearMap.BilinForm ℤ Y) :
    congruenceLattice Q.polarBilin n →ₗ[ℤ] congruenceLattice Q.polarBilin n →ₗ[ℤ] ZMod 2 :=
  (D.compl₁₂ (congruenceLattice Q.polarBilin n).subtype
    (congruenceLattice Q.polarBilin n).subtype).compr₂ (Int.castAddHom (ZMod 2)).toIntLinearMap

theorem congruenceBisectorClass_apply (D : LinearMap.BilinForm ℤ Y)
    (a b : congruenceLattice Q.polarBilin n) :
    congruenceBisectorClass Q n D a b = ((D (a : Y) (b : Y) : ℤ) : ZMod 2) :=
  rfl

variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

/-- `Q` takes values in `nℤ` on `Y^sc_{Q,n}`: `Q(nᵢ αᵢ∨) = nᵢ² Q(αᵢ∨)` and `n ∣ nᵢ Q(αᵢ∨)`. -/
theorem scaledCorootSpan_le_ker_congruenceQuadraticClass :
    scaledCorootSpan P Q n hn hQ ≤
      LinearMap.ker (congruenceQuadraticClass Q n).toIntLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
    dualModifiedRootDatum_root, congruenceQuadraticClass_apply, coe_modifiedCoroot,
    QuadraticMap.map_smul, smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, mul_assoc]
  exact Dvd.dvd.mul_left
    ((degree_dvd_mul_coroot_value_iff P Q n (Int.natCast_pos.mpr hn) i _).2 dvd_rfl) _

/-- The class `q` of `Q` modulo `n` on `Y_{Q,n}/Y^sc_{Q,n}`. -/
def modifiedDualCentreQuadraticClass : modifiedDualCentreLattice P Q n hn hQ →+ ZMod n :=
  ((scaledCorootSpan P Q n hn hQ).liftQ (congruenceQuadraticClass Q n).toIntLinearMap
    (scaledCorootSpan_le_ker_congruenceQuadraticClass P Q n hn hQ)).toAddMonoidHom

@[simp]
theorem modifiedDualCentreQuadraticClass_mk (y : congruenceLattice Q.polarBilin n) :
    modifiedDualCentreQuadraticClass P Q n hn hQ (modifiedDualCentreQuotient P Q n hn hQ y) =
      ((Q (y : Y) : ℤ) : ZMod n) :=
  rfl

/-- The class `c` of `D` modulo `2` on `Y_{Q,n}/Y^sc_{Q,n}`, for a bilinear form `D` taking
even values on `Y^sc_{Q,n} × Y` and `Y × Y^sc_{Q,n}`. -/
def modifiedDualCentreBisectorClass (D : LinearMap.BilinForm ℤ Y)
    (hD : ∀ l ∈ scaledCorootSpan P Q n hn hQ, ∀ y : Y, Even (D (l : Y) y) ∧ Even (D y l)) :
    modifiedDualCentreLattice P Q n hn hQ →+ modifiedDualCentreLattice P Q n hn hQ →+ ZMod 2 :=
  LinearMap.toAddMonoidHom'.comp
    ((congruenceBisectorClass Q n D).liftQ₂ (scaledCorootSpan P Q n hn hQ)
      (scaledCorootSpan P Q n hn hQ)
      (fun l hl => LinearMap.mem_ker.2 (LinearMap.ext fun b => by
        rw [congruenceBisectorClass_apply, LinearMap.zero_apply,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
        exact even_iff_two_dvd.1 (hD l hl b).1))
      (fun l hl => LinearMap.mem_ker.2 (LinearMap.ext fun a => by
        rw [LinearMap.flip_apply, congruenceBisectorClass_apply, LinearMap.zero_apply,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
        exact even_iff_two_dvd.1 (hD l hl a).2))).toAddMonoidHom

@[simp]
theorem modifiedDualCentreBisectorClass_mk (D : LinearMap.BilinForm ℤ Y)
    (hD : ∀ l ∈ scaledCorootSpan P Q n hn hQ, ∀ y : Y, Even (D (l : Y) y) ∧ Even (D y l))
    (a b : congruenceLattice Q.polarBilin n) :
    modifiedDualCentreBisectorClass P Q n hn hQ D hD (modifiedDualCentreQuotient P Q n hn hQ a)
        (modifiedDualCentreQuotient P Q n hn hQ b) = ((D (a : Y) (b : Y) : ℤ) : ZMod 2) :=
  rfl

end Lattice

end Langlands.Covering.Dual

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance] SplitPinning.isReduced finiteCocharacterLattice

section Bisector

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]

/-- The character group `Y_{Q,n}/Y^sc_{Q,n}` of the centre of the dual group. -/
abbrev weissmanCentreLattice : Type u :=
  Dual.modifiedDualCentreLattice P.rootDatum Q.form n (Nat.pos_of_neZero n) Q.form_coreflection

/-- For `n` even and a fair bisector `D`, the values `D(λ, y)` and `D(y, λ)` are even for every
`λ ∈ Y^sc_{Q,n}` and `y ∈ Y`. -/
theorem even_bisector_of_mem_modifiedCorootLattice (D : Bisector Q.form) (hfair : D.IsFair P)
    (hn : Even n) {l : congruenceLattice (polarization Q.form) n}
    (hl : l ∈ modifiedCorootLattice Q n) (y : cocharacterLattice P.torus) :
    Even (D.form (l : cocharacterLattice P.torus) y) ∧ Even (D.form y l) := by
  rw [modifiedCorootLattice_eq_span_simple] at hl
  revert y
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro y
    have hcoe : ((modifiedSimpleCoroot Q n i : congruenceLattice (polarization Q.form) n) :
        cocharacterLattice P.torus) =
          Dual.corootScale P.rootDatum Q.form (n : ℤ) (i : P.rootIndex) •
            P.rootDatum.coroot (i : P.rootIndex) :=
      Dual.coe_modifiedCoroot _ _ _ _ _ _
    rw [hcoe, LinearMap.map_smul₂, map_zsmul, smul_eq_mul, smul_eq_mul]
    by_cases hce : Even (Dual.corootScale P.rootDatum Q.form (n : ℤ) (i : P.rootIndex))
    · exact ⟨hce.mul_right _, hce.mul_right _⟩
    · have hg : Even ((Int.gcd (n : ℤ) (Q.form (P.rootDatum.coroot (i : P.rootIndex))) : ℤ)) := by
        have hmul : Dual.corootScale P.rootDatum Q.form (n : ℤ) (i : P.rootIndex) *
            (Int.gcd (n : ℤ) (Q.form (P.rootDatum.coroot (i : P.rootIndex))) : ℤ) = n :=
          Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
        have hne : Even ((n : ℤ)) := (Int.even_coe_nat n).2 hn
        rw [← hmul, Int.even_mul] at hne
        exact hne.resolve_left hce
      have hQe : Even (Q.form (P.rootDatum.coroot (i : P.rootIndex))) :=
        even_iff_two_dvd.2 ((even_iff_two_dvd.1 hg).trans (Int.gcd_dvd_right _ _))
      obtain ⟨h₁, h₂⟩ := hfair i hQe y
      exact ⟨h₁.mul_left _, h₂.mul_left _⟩
  | zero =>
    intro y
    rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, map_zero]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add x z _ _ hx hz =>
    intro y
    rw [Submodule.coe_add, map_add, LinearMap.add_apply, map_add]
    exact ⟨(hx y).1.add (hz y).1, (hx y).2.add (hz y).2⟩
  | smul a x _ hx =>
    intro y
    rw [Submodule.coe_smul, LinearMap.map_smul₂, map_zsmul, smul_eq_mul, smul_eq_mul]
    exact ⟨(hx y).1.mul_left _, (hx y).2.mul_left _⟩

omit [NeZero n] in
/-- For `n` even, the class of a bisector modulo `2` is symmetric on `Y_{Q,n}`:
`D(a, b) + D(b, a) = B_Q(a, b) ∈ nℤ`. -/
theorem bisector_intCast_symm (D : Bisector Q.form) (hn : Even n)
    (a b : congruenceLattice Q.form.polarBilin n) :
    ((D.form (a : cocharacterLattice P.torus) b : ℤ) : ZMod 2) =
      ((D.form (b : cocharacterLattice P.torus) a : ℤ) : ZMod 2) := by
  have hpol : polarization Q.form (a : cocharacterLattice P.torus) b =
      D.form (a : cocharacterLattice P.torus) b + D.form b a := by
    rw [D.polarization_eq]
    rfl
  have hdiv : (n : ℤ) ∣ polarization Q.form (a : cocharacterLattice P.torus) b := a.2 b
  have h2 : (2 : ℤ) ∣ D.form (a : cocharacterLattice P.torus) b + D.form b a :=
    hpol ▸ (Int.natCast_dvd_natCast.2 (even_iff_two_dvd.1 hn)).trans hdiv
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_ofNat]
  obtain ⟨k, hk⟩ := h2
  exact ⟨k - D.form (a : cocharacterLattice P.torus) b, by linarith⟩

/-- The class `c` of a fair bisector `D` modulo `2` on `Y_{Q,n}/Y^sc_{Q,n}` for `n` even, and
`0` for `n` odd (where the sign character `ε` it is paired with is trivial). -/
def weissmanBisectorClass (D : Bisector Q.form) (hfair : D.IsFair P) :
    weissmanCentreLattice Q n →+ weissmanCentreLattice Q n →+ ZMod 2 :=
  if hn : Even n then
    Dual.modifiedDualCentreBisectorClass P.rootDatum Q.form n (Nat.pos_of_neZero n)
      Q.form_coreflection D.form
      (fun _ hl y => even_bisector_of_mem_modifiedCorootLattice Q n D hfair hn hl y)
  else 0

theorem weissmanBisectorClass_mk (D : Bisector Q.form) (hfair : D.IsFair P) (hn : Even n)
    (a b : congruenceLattice Q.form.polarBilin n) :
    weissmanBisectorClass Q n D hfair
        (Dual.modifiedDualCentreQuotient P.rootDatum Q.form n (Nat.pos_of_neZero n)
          Q.form_coreflection a)
        (Dual.modifiedDualCentreQuotient P.rootDatum Q.form n (Nat.pos_of_neZero n)
          Q.form_coreflection b) =
      ((D.form (a : cocharacterLattice P.torus) b : ℤ) : ZMod 2) := by
  rw [weissmanBisectorClass, dite_eq_left hn, Dual.modifiedDualCentreBisectorClass_mk]

theorem weissmanBisectorClass_of_not_even (D : Bisector Q.form) (hfair : D.IsFair P)
    (hn : ¬Even n) : weissmanBisectorClass Q n D hfair = 0 := by
  rw [weissmanBisectorClass, dite_eq_right hn]

theorem weissmanBisectorClass_symm (D : Bisector Q.form) (hfair : D.IsFair P)
    (a b : weissmanCentreLattice Q n) :
    weissmanBisectorClass Q n D hfair a b = weissmanBisectorClass Q n D hfair b a := by
  by_cases hn : Even n
  · obtain ⟨a, rfl⟩ := Dual.modifiedDualCentreQuotient_surjective P.rootDatum Q.form n
      (Nat.pos_of_neZero n) Q.form_coreflection a
    obtain ⟨b, rfl⟩ := Dual.modifiedDualCentreQuotient_surjective P.rootDatum Q.form n
      (Nat.pos_of_neZero n) Q.form_coreflection b
    rw [weissmanBisectorClass_mk Q n D hfair hn, weissmanBisectorClass_mk Q n D hfair hn,
      bisector_intCast_symm Q n D hn]
  · rw [weissmanBisectorClass_of_not_even Q n D hfair hn]
    rfl

/-- The class `q` of `Q` modulo `n` on `Y_{Q,n}/Y^sc_{Q,n}`. -/
abbrev weissmanQuadraticClass : weissmanCentreLattice Q n →+ ZMod n :=
  Dual.modifiedDualCentreQuadraticClass P.rootDatum Q.form n (Nat.pos_of_neZero n)
    Q.form_coreflection

end Bisector

section Hilbert

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F.Carrier).Nonempty)
  {k : Type v} [CommRing k] (ι : rootsOfUnity n F.Carrier →* kˣ)

/-- The pairing `h = ι ∘ H` on `Fˣ/Fˣⁿ` with values in `kˣ`, where `H` is the `n`-th Hilbert
symbol of `F` induced on `Fˣ/Fˣⁿ`, with values in `μ_n(F)`. -/
def unitsHilbertPairing : UnitsModPow F.Carrier n →* UnitsModPow F.Carrier n →* kˣ :=
  (MonoidHom.compHom ι).comp
    (KTheory.pairingOnUnitPowerQuotient n (KTheory.hilbertNormResiduePairing hζ))

theorem unitsHilbertPairing_mk (a b : F.Carrierˣ) :
    unitsHilbertPairing F n hζ ι (a : UnitsModPow F.Carrier n) (b : UnitsModPow F.Carrier n) =
      ι (KTheory.hilbertNormResidue hζ a b) :=
  rfl

/-- For `k = ℂ` the pairing is the pairing `complexHilbertPairing` of the local L-group. -/
theorem unitsHilbertPairing_eq_complexHilbertPairing (ε : rootsOfUnity n F.Carrier →* ℂˣ) :
    unitsHilbertPairing F n hζ ε = complexHilbertPairing F n hζ ε :=
  rfl

/-- Interchanging the arguments inverts the pairing. -/
theorem unitsHilbertPairing_mul_swap (e₁ e₂ : UnitsModPow F.Carrier n) :
    unitsHilbertPairing F n hζ ι e₁ e₂ * unitsHilbertPairing F n hζ ι e₂ e₁ = 1 := by
  induction e₁ using QuotientGroup.induction_on with | H a => ?_
  induction e₂ using QuotientGroup.induction_on with | H b => ?_
  rw [unitsHilbertPairing_mk, unitsHilbertPairing_mk, ← map_mul,
    KTheory.hilbertNormResidue_mul_swap, map_one]

/-- The values of the pairing are `n`-th roots of unity. -/
theorem unitsHilbertPairing_pow (e₁ e₂ : UnitsModPow F.Carrier n) :
    unitsHilbertPairing F n hζ ι e₁ e₂ ^ n = 1 := by
  set x := KTheory.pairingOnUnitPowerQuotient n (KTheory.hilbertNormResiduePairing hζ) e₁ e₂
  have hx : x ^ n = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity n _).1 x.2)
  change ι x ^ n = 1
  rw [← map_pow, hx, map_one]

/-- The diagonal `ε(e) = h(e, e)` of the pairing, a character because `h` is skew. -/
def unitsHilbertSign : UnitsModPow F.Carrier n →* kˣ where
  toFun e := unitsHilbertPairing F n hζ ι e e
  map_one' := by simp
  map_mul' a b := by
    have h := unitsHilbertPairing_mul_swap F n hζ ι a b
    calc unitsHilbertPairing F n hζ ι (a * b) (a * b)
        = unitsHilbertPairing F n hζ ι a a * unitsHilbertPairing F n hζ ι b b *
            (unitsHilbertPairing F n hζ ι a b * unitsHilbertPairing F n hζ ι b a) := by
          simp only [map_mul, MonoidHom.mul_apply]
          simp only [mul_comm, mul_left_comm]
      _ = unitsHilbertPairing F n hζ ι a a * unitsHilbertPairing F n hζ ι b b := by
          rw [h, mul_one]

theorem unitsHilbertSign_apply (e : UnitsModPow F.Carrier n) :
    unitsHilbertSign F n hζ ι e = unitsHilbertPairing F n hζ ι e e :=
  rfl

theorem unitsHilbertSign_sq (e : UnitsModPow F.Carrier n) :
    unitsHilbertSign F n hζ ι e ^ 2 = 1 := by
  rw [sq]
  exact unitsHilbertPairing_mul_swap F n hζ ι e e

/-- For `n` odd the diagonal `ε` is trivial: its values have order dividing both `2` and `n`. -/
theorem unitsHilbertSign_eq_one_of_not_even (hn : ¬Even n) : unitsHilbertSign F n hζ ι = 1 := by
  refine MonoidHom.ext fun e => ?_
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hn
  have h2 : unitsHilbertSign F n hζ ι e ^ 2 = 1 := unitsHilbertSign_sq F n hζ ι e
  have hn' : unitsHilbertSign F n hζ ι e ^ n = 1 := unitsHilbertPairing_pow F n hζ ι e e
  have hpow : unitsHilbertSign F n hζ ι e ^ n = unitsHilbertSign F n hζ ι e ^ (2 * m + 1) :=
    congrArg (unitsHilbertSign F n hζ ι e ^ ·) hm
  rw [hpow, pow_succ, pow_mul, h2, one_pow, one_mul] at hn'
  rw [hn', MonoidHom.one_apply]

end Hilbert

section Datum

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} (Q : WeylInvariantQuadraticForm P) (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F.Carrier).Nonempty) {k : Type v} [CommRing k]
  (ι : rootsOfUnity n F.Carrier →* kˣ) (D : Bisector Q.form) (hfair : D.IsFair P)

/-- The twisting datum of Weissman's L-group of the degree-`n` cover attached to `Q` over `F`,
with the fair bisector `D`: `σ_m(e₁, e₂) = h(e₁, e₂)^{q(m)}` and `τ_e(a, b) = ε(e)^{c(a, b)}`.
Here `h = ι ∘ H` for `H` the `μ_n(F)`-valued Hilbert pairing on `Fˣ/Fˣⁿ`, `ε` is the diagonal
of `h`, `q` is the class of `Q` modulo `n` on `Y_{Q,n}/Y^sc_{Q,n}`, and `c` is the class of `D`
modulo `2` on `Y_{Q,n}/Y^sc_{Q,n}` when `n` is even and `0` when `n` is odd. -/
def weissmanTwistDatum :
    DoubleTwistDatum k (weissmanCentreLattice Q n) (UnitsModPow F.Carrier n) :=
  DoubleTwistDatum.ofForms (n := n) (fun e₁ e₂ => unitsHilbertPairing F n hζ ι e₁ e₂)
    (fun e₁ e₂ e₃ => by simp only [map_mul, MonoidHom.mul_apply])
    (fun e₁ e₂ e₃ => map_mul _ _ _) (unitsHilbertPairing_pow F n hζ ι)
    (weissmanQuadraticClass Q n) (unitsHilbertSign F n hζ ι) (unitsHilbertSign_sq F n hζ ι)
    (weissmanBisectorClass Q n D hfair)
    (fun e a b => by rw [weissmanBisectorClass_symm Q n D hfair a b])

theorem weissmanTwistDatum_σ (m : weissmanCentreLattice Q n) (e₁ e₂ : UnitsModPow F.Carrier n) :
    (weissmanTwistDatum F Q n hζ ι D hfair).σ m e₁ e₂ =
      unitsHilbertPairing F n hζ ι e₁ e₂ ^ (weissmanQuadraticClass Q n m).val :=
  rfl

theorem weissmanTwistDatum_τ (e : UnitsModPow F.Carrier n) (a b : weissmanCentreLattice Q n) :
    (weissmanTwistDatum F Q n hζ ι D hfair).τ e a b =
      unitsHilbertPairing F n hζ ι e e ^ (weissmanBisectorClass Q n D hfair a b).val :=
  rfl

end Datum

end Langlands.Covering.BrylinskiDeligne
