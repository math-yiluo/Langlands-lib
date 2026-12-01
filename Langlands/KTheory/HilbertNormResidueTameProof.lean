import Langlands.KTheory.HilbertNormResidueTameStatement
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.MilnorK2Laws
import Langlands.KTheory.TameResidue
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Arithmetic Frobenius and the tame Hilbert formula

This module proves `HilbertNormResidueTameStatement`
(`hilbertNormResidue_tame`): for a nonarchimedean local field `F` containing a
primitive `n`-th root of unity, with `n` invertible in the residue field, the
arithmetic Hilbert symbol of two units is `tameResiduePower` applied to the
inverse of their tame symbol (Milnor's convention), transported to `𝓀[F]`.

An `n`-th root of an integer unit lies in an unramified extension (Hensel's
lemma); there the Artin symbol of an integer unit is trivial and that of a
uniformizer is the arithmetic Frobenius, which gives the formula on pairs
(unit, unit) and (uniformizer, unit). Both sides are Steinberg symbols, so the
sign laws of `Langlands.KTheory.MilnorK2Laws` and bimultiplicativity extend the
formula to all pairs. Sources: Milnor, *Introduction to Algebraic K-Theory*
(1971), Lemma 11.5 and Remarks 15.9–15.10; Neukirch, *Algebraic Number Theory*
(1999), Chapter V, Proposition (3.4).
-/

noncomputable section

namespace Langlands.KTheory

open IsLocalRing Polynomial ValuativeRel
open Langlands.ClassFieldTheory.Local Langlands.ClassFieldTheory.Local.Artin
open Langlands.GaloisCohomology.Local Langlands.LocalField Langlands.LocalGalois.Separable
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

set_option maxHeartbeats 800000 in
private theorem exists_unit_pow_in_unramified (hn : (n : 𝓀[F]) ≠ 0) (b : 𝒪[F]ˣ) :
    ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E),
      IsGalois F E ∧ ArithmeticUnramified F E ∧
      letI := FiniteExtension.valuativeRel F E
      ∃ β : 𝒪[E]ˣ, ((β : 𝒪[E]) : E) ^ n = algebraMap F E ((b : 𝒪[F]) : F) := by
  let P : Polynomial 𝓀[F] := X ^ n - C (residue 𝒪[F] (b : 𝒪[F]))
  have hP : 0 < P.natDegree := by
    simpa only [P, natDegree_X_pow_sub_C] using NeZero.pos n
  obtain ⟨Q, hQ, hQP⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos P hP) (ne_zero_of_natDegree_gt hP)
  let E := finiteUnramifiedFieldOfDegree F Q.natDegree hQ.natDegree_pos
  have hE : ArithmeticUnramified F E :=
    finiteUnramifiedFieldOfDegree_unramified F Q.natDegree hQ.natDegree_pos
  refine ⟨E, inferInstance, inferInstance, hE, ?_⟩
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let := spectralFiniteExtension_valuativeExtension F E
  have hd : Module.finrank 𝓀[F] 𝓀[E] = Q.natDegree := by
    refine (Nat.pow_right_injective (show 1 < Nat.card 𝓀[F] from Finite.one_lt_card)
      ((localResidue_card F E).symm.trans (spectralFiniteExtensionResidue_card F E hE))).trans ?_
    exact finiteUnramifiedFieldOfDegree_finrank F Q.natDegree hQ.natDegree_pos
  have : Fact (Irreducible Q) := ⟨hQ⟩
  have hdim : Module.finrank 𝓀[F] (AdjoinRoot Q) = Q.natDegree :=
    (AdjoinRoot.powerBasis hQ.ne_zero).finrank
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := 𝓀[F]) (K := AdjoinRoot Q) (L := 𝓀[E]) (by
      rw [hdim, hd])
  let z := f (AdjoinRoot.root Q)
  have hzQ : (Q.map (algebraMap 𝓀[F] 𝓀[E])).eval z = 0 := by
    simpa only [z, eval_map, ← aeval_def] using AdjoinRoot.aeval_algHom_eq_zero Q f
  have hzP := eval_eq_zero_of_dvd_of_eval_eq_zero
    (Polynomial.map_dvd (algebraMap 𝓀[F] 𝓀[E]) hQP) hzQ
  have hz : z ^ n = algebraMap 𝓀[F] 𝓀[E] (residue 𝒪[F] (b : 𝒪[F])) := by
    simpa [P, sub_eq_zero] using hzP
  have hb0 := (residue_ne_zero_iff_isUnit (b : 𝒪[F])).mpr b.isUnit
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hz
    exact (map_ne_zero (algebraMap 𝓀[F] 𝓀[E])).mpr hb0 hz.symm
  obtain ⟨a, ha⟩ := (residue_surjective (R := 𝒪[E])) z
  let g : Polynomial 𝒪[E] := X ^ n - C (algebraMap 𝒪[F] 𝒪[E] (b : 𝒪[F]))
  have hg : g.eval a ∈ 𝓂[E] := by
    rw [← residue_eq_zero_iff]
    have heval : g.eval a = a ^ n - algebraMap 𝒪[F] 𝒪[E] (b : 𝒪[F]) := by
      simp only [g, eval_sub, eval_pow, eval_X, eval_C]
    rw [heval, (residue 𝒪[E]).map_sub (a ^ n) (algebraMap 𝒪[F] 𝒪[E] (b : 𝒪[F])),
      map_pow, ha,
      ← ResidueField.algebraMap_residue (R := 𝒪[F]) (S := 𝒪[E]), sub_eq_zero]
    exact hz
  have hg' : IsUnit (residue 𝒪[E] (g.derivative.eval a)) := by
    have hnE : (n : 𝓀[E]) ≠ 0 := by
      rw [← map_natCast (R := 𝓀[F]) (S := 𝓀[E]) (algebraMap 𝓀[F] 𝓀[E]) n]
      exact (map_ne_zero (algebraMap 𝓀[F] 𝓀[E])).mpr hn
    rw [isUnit_iff_ne_zero]
    simpa only [g, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      eval_mul, eval_natCast, eval_pow, eval_X, map_mul, map_natCast, map_pow, ha] using
        mul_ne_zero hnE (pow_ne_zero (n - 1) hz0)
  have := isAdicComplete_integer E
  obtain ⟨c, hc, _⟩ := ClassFieldTheory.Global.exists_isRoot_of_isAdicComplete 𝓂[E] g a hg hg'
  have hc' : c ^ n = algebraMap 𝒪[F] 𝒪[E] (b : 𝒪[F]) := by
    simpa [g, sub_eq_zero] using hc.eq_zero
  have hcu : IsUnit c := (isUnit_pow_iff (NeZero.ne n)).mp (hc' ▸ b.isUnit.map _)
  refine ⟨hcu.unit, ?_⟩
  rw [hcu.unit_spec]
  exact congrArg (fun x : 𝒪[E] => (x : E)) hc'

private theorem hilbertNormResidue_integerUnits (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (a b : 𝒪[F]ˣ) :
    hilbertNormResidue hζ (integerUnitsMap F a) (integerUnitsMap F b) = 1 := by
  obtain ⟨E, hfin, hG, hE, β, hβ⟩ := exists_unit_pow_in_unramified hn b
  have := hfin
  have := hG
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  have := spectral_hasExtension F E
  have := isUnramifiedValuedExtension_of_arithmeticUnramified F E hE
  have := isAbelianGalois_of_arithmeticUnramified F E hE
  have h := algebraMap_hilbertNormResidue (E := E) hζ (integerUnitsMap F a)
    (b := integerUnitsMap F b) (β := ((β : 𝒪[E]) : E)) hβ
  have hβ0 : ((β : 𝒪[E]) : E) ≠ 0 := (integerUnitsMap E β).ne_zero
  rw [arithmeticFiniteArtin_eq_arithmeticFrobenius_zpow,
    (normalizedUnitOrder_eq_zero_iff F _).mpr (valuation_integerUnitsMap a), zpow_zero,
    AlgEquiv.one_apply, div_self hβ0] at h
  exact Subtype.ext (Units.ext ((algebraMap F E).injective (h.trans (map_one _).symm)))

private theorem hilbertNormResidue_uniformizer_integerUnit (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (π : Fˣ)
    (hπ : normalizedUnitOrder F (.ofMul π) = 1) (b : 𝒪[F]ˣ) :
    hilbertNormResidue hζ π (integerUnitsMap F b) = tameResiduePower hn hζ (unitsToResidue F b) := by
  obtain ⟨E, hfin, hG, hE, β, hβ⟩ := exists_unit_pow_in_unramified hn b
  have := hfin
  have := hG
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  have := spectralFiniteExtension_valuativeExtension F E
  have := spectral_hasExtension F E
  have := isUnramifiedValuedExtension_of_arithmeticUnramified F E hE
  have := isAbelianGalois_of_arithmeticUnramified F E hE
  let ζ := rootOfUnityIntegerUnit (hilbertNormResidue hζ π (integerUnitsMap F b))
  have hβ0 : ((β : 𝒪[E]) : E) ≠ 0 := (integerUnitsMap E β).ne_zero
  have h := algebraMap_hilbertNormResidue (E := E) hζ π
    (b := integerUnitsMap F b) (β := ((β : 𝒪[E]) : E)) hβ
  obtain ⟨c, hc, hc_residue⟩ := arithmeticFiniteArtin_residue_pow F E π hπ (β : 𝒪[E])
  have hmul : algebraMap 𝒪[F] 𝒪[E] (ζ : 𝒪[F]) * (β : 𝒪[E]) = c := by
    apply Subtype.ext
    change algebraMap F E (hilbertNormResidue hζ π (integerUnitsMap F b) : Fˣ) *
      ((β : 𝒪[E]) : E) = (c : E)
    rw [hc]
    exact (eq_div_iff hβ0).mp h
  have hpow : (β : 𝒪[E]) ^ n = algebraMap 𝒪[F] 𝒪[E] (b : 𝒪[F]) := Subtype.ext hβ
  let βbar := residue 𝒪[E] (β : 𝒪[E])
  let q := Nat.card 𝓀[F]
  have hred : algebraMap 𝓀[F] 𝓀[E] (residue 𝒪[F] (ζ : 𝒪[F])) * βbar = βbar ^ q := by
    rw [ResidueField.algebraMap_residue, ← map_mul, hmul]
    exact hc_residue
  have hredpow : βbar ^ n = algebraMap 𝓀[F] 𝓀[E] (residue 𝒪[F] (b : 𝒪[F])) := by
    rw [ResidueField.algebraMap_residue, ← map_pow (residue 𝒪[E]), hpow]
  have hβbar0 : βbar ≠ 0 := (residue_ne_zero_iff_isUnit (β : 𝒪[E])).mpr β.isUnit
  have hq : 0 < q := Finite.card_pos
  have hd : n ∣ q - 1 := rootDegree_dvd_residueCard_sub_one hn hζ
  have hqpow : q = n * ((q - 1) / n) + 1 := by
    rw [mul_comm n, Nat.div_mul_cancel hd]
    omega
  have hcalc : βbar ^ q =
      algebraMap 𝓀[F] 𝓀[E] (residue 𝒪[F] (b : 𝒪[F]) ^ ((q - 1) / n)) * βbar := by
    conv_lhs => rw [hqpow, pow_succ, pow_mul, hredpow, ← map_pow]
  apply rootsOfUnityReduction_injective hn
  rw [rootsOfUnityReduction_tameResiduePower]
  exact Units.ext ((algebraMap 𝓀[F] 𝓀[E]).injective
    (mul_right_cancel₀ hβbar0 (hred.trans hcalc)))

/-- The arithmetic Hilbert symbol of two units is the residue power of the
inverse of their tame symbol. -/
theorem hilbertNormResidue_tame : HilbertNormResidueTameStatement.{u} := by
  intro F _ _ _ _ n _ hn hζ
  let π := localUniformizer F
  let v := discreteLocalValuation F
  let transport := Units.map (discreteResidueEquiv F).toMonoidHom
  let f := (tameResiduePower hn hζ).comp (invMonoidHom.comp transport)
  let s : SteinbergSymbol F (rootsOfUnity n F) :=
    { toFun := hilbertNormResidue hζ
      map_mul_left' := fun a b c =>
        DFunLike.congr_fun ((hilbertNormResiduePairing hζ).map_mul a b) c
      map_mul_right' := fun a b c => (hilbertNormResiduePairing hζ a).map_mul b c
      steinberg' := hilbertNormResidue_steinberg hζ }
  let t := tameSteinbergSymbol v
  let r : SteinbergSymbol F (rootsOfUnity n F) :=
    { toFun := fun a b => f (t a b)
      map_mul_left' := fun a b c => by rw [t.map_mul_left, map_mul]
      map_mul_right' := fun a b c => by rw [t.map_mul_right, map_mul]
      steinberg' := fun a b h => by rw [t.steinberg a b h, map_one] }
  let ofUnit (b : 𝒪[F]ˣ) : v.valuationSubring.unitGroup :=
    ⟨integerUnitsMap F b, (Valuation.mem_unitGroup_iff F v _).mpr (by
      change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (valuation F (integerUnitsMap F b : Fˣ)) = 1
      rw [valuation_integerUnitsMap, map_one])⟩
  have hred (b : 𝒪[F]ˣ) :
      transport (v.valuationSubring.unitGroupToResidueFieldUnits (ofUnit b)) =
        unitsToResidue F b := by
    apply Units.ext
    rfl
  have hπ : valuationOrder v π = 1 := normalizedUnitOrder_localUniformizer F
  have huu (a b : 𝒪[F]ˣ) :
      s (integerUnitsMap F a) (integerUnitsMap F b) =
        r (integerUnitsMap F a) (integerUnitsMap F b) := by
    change hilbertNormResidue hζ (integerUnitsMap F a) (integerUnitsMap F b) =
      f (tameSymbol v (ofUnit a : Fˣ) (ofUnit b : Fˣ))
    rw [hilbertNormResidue_integerUnits hn, tameSymbol_unitGroup_unitGroup, map_one]
  have hπu (b : 𝒪[F]ˣ) :
      s π (integerUnitsMap F b) = r π (integerUnitsMap F b) := by
    change hilbertNormResidue hζ π (integerUnitsMap F b) =
      f (tameSymbol v π (ofUnit b : Fˣ))
    rw [hilbertNormResidue_uniformizer_integerUnit hn hζ π hπ,
      tameSymbol_swap v (ofUnit b : Fˣ) π, tameSymbol_unitGroup_uniformizer v (ofUnit b) π hπ]
    change _ = tameResiduePower hn hζ
      ((transport ((v.valuationSubring.unitGroupToResidueFieldUnits (ofUnit b))⁻¹))⁻¹)
    rw [map_inv transport, inv_inv, hred]
  have huπ (b : 𝒪[F]ˣ) :
      s (integerUnitsMap F b) π = r (integerUnitsMap F b) π := by
    rw [eq_inv_of_mul_eq_one_right (SteinbergSymbol.mul_swap s π _),
      eq_inv_of_mul_eq_one_right (SteinbergSymbol.mul_swap r π _), hπu]
  have hππ : s π π = r π π := by
    have hneg : -π = integerUnitsMap F (-1) * π := by
      apply Units.ext
      simp
    have hs := SteinbergSymbol.neg_self s π
    have hr := SteinbergSymbol.neg_self r π
    rw [hneg, s.map_mul_right] at hs
    rw [hneg, r.map_mul_right] at hr
    rw [eq_inv_of_mul_eq_one_right hs, eq_inv_of_mul_eq_one_right hr, hπu]
  have expand (w : SteinbergSymbol F (rootsOfUnity n F)) (a b : Fˣ) :
      w a b =
        (w (integerUnitsMap F (unitPart F a)) (integerUnitsMap F (unitPart F b)) *
          (w (integerUnitsMap F (unitPart F a)) π) ^ normalizedUnitOrder F (.ofMul b)) *
        ((w π (integerUnitsMap F (unitPart F b))) ^ normalizedUnitOrder F (.ofMul a) *
          ((w π π) ^ normalizedUnitOrder F (.ofMul a)) ^ normalizedUnitOrder F (.ofMul b)) := by
    have hleft (x y : Fˣ) (m : ℤ) : w (x ^ m) y = (w x y) ^ m :=
      map_zpow (MonoidHom.mk' (fun x => w x y) (fun x z => w.map_mul_left x z y)) x m
    have hright (x y : Fˣ) (m : ℤ) : w x (y ^ m) = (w x y) ^ m :=
      map_zpow (MonoidHom.mk' (fun y => w x y) (fun y z => w.map_mul_right x y z)) y m
    conv_lhs =>
      rw [← integerUnitsMap_unitPart_mul (K := F) a, ← integerUnitsMap_unitPart_mul (K := F) b]
    simp only [w.map_mul_left, w.map_mul_right, hright, hleft]
    rfl
  intro a b
  change s a b = r a b
  rw [expand s a b, expand r a b, huu, huπ, hπu, hππ]

end Langlands.KTheory
