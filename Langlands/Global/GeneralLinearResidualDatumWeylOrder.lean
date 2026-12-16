import Langlands.Global.GeneralLinearResidualDatumLaplaceWeight
import Langlands.Global.GeneralLinearResidualIntervalCentreGeometry

/-! # Recovery of the matching Weyl class from the target permutation -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic.DiscreteHeckeIsolation
open AdelicBlockDeterminantCharacter
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable (F : Type) [Field F] [NumberField F]
section Block
variable {n : ℕ} (B : BlockShape n) (τ : Equiv.Perm (Fin B.length))
local notation "fam" => family F n
local notation "J" => blockIndex F n B

/-- The action of a specified size-preserving permutation on every complex parameter. -/
theorem weylParameter_of_block_class (hτ : ∀ i, B.size (τ i) = B.size i)
    (w : normalizerPoints (fam).i)
    (hw : (QuotientGroup.mk w : relativeWeylGroup (fam).i) = QuotientGroup.mk (datumBlockNormalizer B F τ))
    (c : (fam).M J ⟶ (fam).M J) (ret : (fam).P J ⟶ (fam).M J)
    (hc : IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p J) ((fam).l J) w.val c)
    (hr : (fam).l J ≫ ret = 𝟙 ((fam).M J)) (s : Fin B.length → ℂ) :
    weylParameter ((fam).l J) c ret (datumBlockParameter F B s) =
      datumBlockParameter F B (s ∘ τ) := by
  have he : B.permute τ = B := by
    cases B
    unfold BlockShape.permute
    congr 1
    exact funext hτ
  suffices ∀ D : BlockShape n, B.permute τ = D → ∀ hl : D.length = B.length,
      ∀ (c' : (fam).M (blockIndex F n D) ⟶ (fam).M J)
        (r' : (fam).P (blockIndex F n D) ⟶ (fam).M (blockIndex F n D)),
        IsWeylConjugation ((fam).p J) ((fam).l J) ((fam).p (blockIndex F n D))
          ((fam).l (blockIndex F n D)) w.val c' →
        (fam).l (blockIndex F n D) ≫ r' = 𝟙 ((fam).M (blockIndex F n D)) →
        weylParameter ((fam).l J) c' r' (datumBlockParameter F B s) =
          datumBlockParameter F D (fun i => s (τ (Fin.cast hl i))) from this B he rfl c ret hc hr
  rintro _ rfl _ c' r' hc' hr'
  exact weylParameter_datumBlockParameter_permute F B τ w hw c' r' hc' hr' s
end Block

variable (a : ℕ) {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F (a + 1)
local notation "J" => blockIndex F (a + 1) B
local notation "P" => StandardParabolicFamily.P (family F (a + 1)) J

private theorem datumCentrePoint_separates {i j : Fin b}
    (h : ∀ u : DatumCentreSpace d, datumCentrePoint d u 0 i = datumCentrePoint d u 0 j) : i = j := by
  by_contra hne
  have hw : (∑ k : Fin b, ((1 * (d k + 1) : ℕ) : ℝ)) ≠ 0 := by
    exact ne_of_gt (Finset.sum_pos (fun k _ => by positivity) ⟨i, Finset.mem_univ _⟩)
  let u := intervalCentreDirection (fun _ => 1) (fun k => d k + 1) i hw
  have he : u.val i = u.val j := by simpa [datumCentrePoint] using h u
  have hx := intervalCentreDirection_difference (fun _ => 1) (fun k => d k + 1) i i j hw
  change u.val i - u.val j = _ at hx
  simp [he, Ne.symm hne] at hx

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)

theorem weylOrder_eq_of_action (i : Fin C.l) (τ : Equiv.Perm (Fin b)) (hτ : ∀ k, d (τ k) = d k)
    (hw : ∀ σ t, weylParameter ((fam).l J) (C.c i) (C.ret i) (C.point σ t) =
      datumBlockParameter F B (C.source σ t ∘ τ)) : C.weylOrder hc i = τ := by
  apply Equiv.ext
  intro j
  apply datumCentrePoint_separates d
  intro u
  let σ := C.centreEquiv.symm u
  let t := C.imaginaryEquiv.symm 0
  let s := C.source σ t ∘ τ
  have hs : ∑ k, s k * (((d k + 1 : ℕ) : ℝ) : ℂ) = 0 := by
    rw [← C.source_centred σ t, ← Equiv.sum_comp τ (fun k =>
      C.source σ t k * (((d k + 1 : ℕ) : ℝ) : ℂ))]
    simp only [s, Function.comp_apply, hτ]
  have hval := C.pairing_datumBlockParameter_corootHeight hc s hs (Pi.single j 1)
  have he : complexParameterPairing F P
      (weylParameter ((fam).l J) (C.c i) (C.ret i) (C.point σ t)) (C.corootHeight (Pi.single j 1)) =
      datumCentrePoint d u 0 (τ j) := by
    rw [hw]
    have hp : C.source σ t = datumCentrePoint d u 0 := C.source_centrePoint u 0
    simpa [s, hp, Pi.single_apply, apply_ite Complex.ofReal] using hval
  apply (show Function.Injective (fun z : ℂ => -conj z) from fun x y e =>
    (starRingEnd ℂ).injective (neg_injective e))
  change -conj _ = -conj _
  rw [← he, ← congrFun (C.target_centrePoint hc i u 0) j]
  simp only [datumMellinExponent, target, corootHeight, σ, t, map_sum, map_smul,
    Complex.real_smul, map_mul, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weylOrder_eq_chosen (i : Fin C.l) :
    C.weylOrder hc i = (C.exists_permutation i).choose :=
  C.weylOrder_eq_of_action hc i _ (C.exists_permutation i).choose_spec.1
    (C.exists_permutation i).choose_spec.2

theorem weylOrder_eq_of_class (i : Fin C.l) (τ : Equiv.Perm (Fin b)) (hτ : ∀ k, d (τ k) = d k)
    (hw : (QuotientGroup.mk (C.w i) : relativeWeylGroup (fam).i) =
      QuotientGroup.mk (datumBlockNormalizer B F τ)) : C.weylOrder hc i = τ := by
  apply C.weylOrder_eq_of_action hc i τ hτ
  intro σ t
  rw [C.point_eq]
  exact weylParameter_of_block_class F B τ (fun k => congrArg Nat.succ (hτ k)) (C.w i) hw
    (C.c i) (C.ret i) (C.conjugation i) (C.retract i) _

theorem weylOrder_class (i : Fin C.l) :
    (QuotientGroup.mk (C.w i) : relativeWeylGroup (fam).i) =
      QuotientGroup.mk (datumBlockNormalizer B F (C.weylOrder hc i)) := by
  obtain ⟨e, he⟩ := C.matching
  obtain ⟨τ, hτ, hw⟩ := exists_datumBlockNormalizer B F (e i)
  have h := (he i).symm.trans hw
  rw [C.weylOrder_eq_of_class hc i τ (fun k => Nat.succ.inj (hτ k)) h]
  exact h

theorem weylOrder_injective : Function.Injective (C.weylOrder hc) := by
  obtain ⟨e, he⟩ := C.matching
  intro i j hij
  apply e.injective
  apply Subtype.ext
  rw [he i, he j, C.weylOrder_class hc, C.weylOrder_class hc, hij]

/-- The permutation from source slots to target slots, inverse to the ordering
used to evaluate the target exponent. -/
def weylSlot : Fin C.l ↪ Equiv.Perm (Fin b) where
  toFun i := (C.weylOrder hc i)⁻¹
  inj' _ _ h := C.weylOrder_injective hc (inv_injective h)

theorem weylSlot_size (i : Fin C.l) (j : Fin b) : d (C.weylSlot hc i j) = d j := by
  have h := C.weylOrder_size hc i ((C.weylOrder hc i).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The finite set of source-to-target permutations occurring in the sum. -/
def weylSlots : Finset (Equiv.Perm (Fin b)) := Finset.univ.map (C.weylSlot hc)

theorem nonempty_weylIndex : Nonempty (Fin C.l) := by
  obtain ⟨e, _⟩ := C.matching
  refine ⟨e.symm ⟨1, ?_⟩⟩
  rw [inv_one, map_one]
  exact Set.image_id _

/-- Inverse indexing on the support, with unspecified values outside it. -/
def indexOfSlot (w : Equiv.Perm (Fin b)) : Fin C.l :=
  let _ := C.nonempty_weylIndex
  Function.invFun (C.weylSlot hc) w

theorem indexOfSlot_apply (i : Fin C.l) : C.indexOfSlot hc (C.weylSlot hc i) = i := by
  let _ := C.nonempty_weylIndex
  exact Function.leftInverse_invFun (C.weylSlot hc).injective i

theorem weylSlot_indexOfSlot {w : Equiv.Perm (Fin b)} (hw : w ∈ C.weylSlots hc) :
    C.weylSlot hc (C.indexOfSlot hc w) = w := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  rw [C.indexOfSlot_apply]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
