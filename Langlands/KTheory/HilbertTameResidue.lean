import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.GaloisCohomology.Local.Arithmetic.Integers
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Residue coordinates for the tame Hilbert symbol

For a nonarchimedean local field `F` with residue field `𝓀[F]` of cardinality `q`: the
identification of the residue field of the normalized valuation with `𝓀[F]`, reduction
`μₙ(F) → 𝓀[F]ˣ`, and, for `n` invertible in `𝓀[F]` and `F` containing a primitive `n`-th root
of unity, the isomorphism `μₙ(F) ≃* μₙ(𝓀[F])`, the divisibility `n ∣ q - 1` and the
homomorphism `𝓀[F]ˣ →* μₙ(F)` whose reduction is the `(q - 1) / n`-th power (Gan–Gao 2018, §4.1).
-/

noncomputable section

namespace Langlands.KTheory

open IsLocalRing Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local
open ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F]

variable (F) [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The residue field of the normalized discrete valuation is the intrinsic
residue field of the local field. -/
def discreteResidueEquiv :
    ResidueField (discreteLocalValuation F).valuationSubring ≃+* 𝓀[F] :=
  ResidueField.mapEquiv (RingEquiv.subringCongr (by
    ext x
    change discreteLocalValuation F x ≤ 1 ↔ valuation F x ≤ 1
    rw [← (discreteLocalValuation F).vle_one_iff, (valuation F).vle_one_iff]))

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `discreteResidueEquiv` sends the residue of an element of the valuation ring of
the normalized valuation to the residue of the same element of `𝒪[F]`. -/
theorem discreteResidueEquiv_residue {y : (discreteLocalValuation F).valuationSubring}
    {x : 𝒪[F]} (h : (y : F) = x) :
    discreteResidueEquiv F (residue (discreteLocalValuation F).valuationSubring y) =
      residue 𝒪[F] x := by
  change residue 𝒪[F] (RingEquiv.subringCongr _ y) = _
  congr 1
  exact Subtype.ext h

variable {n : ℕ} [NeZero n]

private theorem valuation_rootOfUnity (z : rootsOfUnity n F) :
    valuation F ((z : Fˣ) : F) = 1 := by
  have h := (mem_rootsOfUnity' n _).mp z.property
  have hv : (valuation F ((z : Fˣ) : F)) ^ n = 1 := by
    rw [← map_pow, h, map_one]
  exact (pow_left_inj₀ zero_le zero_le_one (NeZero.ne n)).mp (hv.trans (one_pow n).symm)

/-- A root of unity regarded as a unit of the valuation ring. -/
def rootOfUnityIntegerUnit (z : rootsOfUnity n F) : 𝒪[F]ˣ :=
  integerUnitOfValuationEqOne (z : Fˣ) (valuation_rootOfUnity z)

@[simp]
theorem integerUnitsMap_rootOfUnityIntegerUnit (z : rootsOfUnity n F) :
    integerUnitsMap F (rootOfUnityIntegerUnit z) = (z : Fˣ) :=
  Units.ext rfl

/-- Reduction of roots of unity to units of the intrinsic residue field. -/
def rootsOfUnityReduction : rootsOfUnity n F →* 𝓀[F]ˣ :=
  (unitsToResidue F).comp
    { toFun := rootOfUnityIntegerUnit
      map_one' := integerUnitsMap_injective (by simp)
      map_mul' := fun x y => integerUnitsMap_injective (by simp) }

@[simp]
theorem coe_rootsOfUnityReduction (z : rootsOfUnity n F) :
    ((rootsOfUnityReduction z : 𝓀[F]ˣ) : 𝓀[F]) =
      residue 𝒪[F] (rootOfUnityIntegerUnit z : 𝒪[F]) :=
  rfl

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem rootsOfUnityReduction_injective (hn : (n : 𝓀[F]) ≠ 0) :
    Function.Injective (rootsOfUnityReduction (F := F) (n := n)) := by
  intro x y hxy
  have hp (z : rootsOfUnity n F) : (rootOfUnityIntegerUnit z : 𝒪[F]) ^ n = 1 := by
    apply Subtype.ext
    change ((z : Fˣ) : F) ^ n = 1
    exact (mem_rootsOfUnity' n _).mp z.property
  have hval : residue 𝒪[F] (rootOfUnityIntegerUnit x : 𝒪[F]) =
      residue 𝒪[F] (rootOfUnityIntegerUnit y : 𝒪[F]) :=
    congrArg Units.val hxy
  have he := eq_of_pow_eq_one_of_residue_eq hn (hp x) (hp y) hval
  exact Subtype.ext (Units.ext (congrArg Subtype.val he))

theorem rootDegree_dvd_residueCard_sub_one (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) : n ∣ Nat.card 𝓀[F] - 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hc := ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity
  have h := Subgroup.card_dvd_of_injective rootsOfUnityReduction
    (rootsOfUnityReduction_injective hn)
  rw [hc, Nat.card_units] at h
  exact h

/-- For tame degree and a primitive root in the base field, reduction is an
isomorphism onto the residue field's roots of unity of the same degree. -/
def rootsOfUnityResidueEquiv (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) : rootsOfUnity n F ≃* rootsOfUnity n 𝓀[F] := by
  let f := rootsOfUnityReduction.codRestrict (rootsOfUnity n 𝓀[F]) fun z => by
    rw [mem_rootsOfUnity, ← map_pow, show z ^ n = 1 from Subtype.ext z.property, map_one]
  have hf : Function.Injective f := fun _ _ h =>
    rootsOfUnityReduction_injective hn (congrArg Subtype.val h)
  refine MulEquiv.ofBijective f (hf.bijective_of_nat_card_le ?_)
  obtain ⟨ζ, hζ⟩ := hζ
  rw [((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity]
  exact card_rootsOfUnity _ _

@[simp]
theorem coe_rootsOfUnityResidueEquiv (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (z : rootsOfUnity n F) :
    (rootsOfUnityResidueEquiv hn hζ z : 𝓀[F]ˣ) = rootsOfUnityReduction z :=
  rfl

/-- Raise a residue unit to the power `(q - 1) / n` and lift the resulting
root of unity by the tame reduction isomorphism. -/
def tameResiduePower (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) : 𝓀[F]ˣ →* rootsOfUnity n F :=
  (rootsOfUnityResidueEquiv hn hζ).symm.toMonoidHom.comp
    ((powMonoidHom ((Nat.card 𝓀[F] - 1) / n)).codRestrict (rootsOfUnity n 𝓀[F]) fun z => by
      change (z ^ ((Nat.card 𝓀[F] - 1) / n)) ^ n = 1
      rw [← pow_mul, Nat.div_mul_cancel (rootDegree_dvd_residueCard_sub_one hn hζ),
        ← Nat.card_units]
      exact pow_card_eq_one')

@[simp]
theorem rootsOfUnityReduction_tameResiduePower (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (z : 𝓀[F]ˣ) :
    rootsOfUnityReduction (tameResiduePower hn hζ z) = z ^ ((Nat.card 𝓀[F] - 1) / n) := by
  rw [← coe_rootsOfUnityResidueEquiv hn hζ]
  simp [tameResiduePower]

/-- `tameResiduePower` is the only homomorphism `𝓀[F]ˣ →* rootsOfUnity n F` whose
composite with reduction is the `(q - 1) / n`-th power map. -/
theorem eq_tameResiduePower (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) {φ : 𝓀[F]ˣ →* rootsOfUnity n F}
    (hφ : ∀ z, rootsOfUnityReduction (φ z) = z ^ ((Nat.card 𝓀[F] - 1) / n)) :
    φ = tameResiduePower hn hζ :=
  MonoidHom.ext fun z => rootsOfUnityReduction_injective hn
    ((hφ z).trans (rootsOfUnityReduction_tameResiduePower hn hζ z).symm)

end Langlands.KTheory
