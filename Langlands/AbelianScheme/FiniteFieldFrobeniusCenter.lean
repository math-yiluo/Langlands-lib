import Langlands.AbelianScheme.FiniteFieldFrobeniusHom
import Langlands.AbelianScheme.HomFiniteFreeFieldProof

/-! # A central power of geometric Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators

universe u

namespace Langlands.AbelianScheme

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {F k : Type u} [Field F] [Field k] [Finite F] [Algebra F k]

private theorem exists_fieldFrobenius_pow_commute_end [Algebra.IsAlgebraic F k]
    (A : AbelianScheme (Spec (.of F))) :
    ∃ n : ℕ, 0 < n ∧
      ∀ e : End ((baseChange (baseMap F k)).obj A),
        Commute e (baseChangedFieldFrobenius (L := k) A ^ n) := by
  classical
  let X := (baseChange (baseMap F k)).obj A
  let φ := baseChangedFieldFrobenius (L := k) A
  obtain ⟨hFree, hFinite⟩ := homFiniteFreeField k X X
  let _ := hFree
  let _ := hFinite
  let I := Module.Free.ChooseBasisIndex ℤ (X ⟶ X)
  let b := Module.Free.chooseBasis ℤ (X ⟶ X)
  let _ := Fintype.ofFinite I
  have h (i : I) : ∃ n : ℕ, 0 < n ∧ Commute (End.of (b i)) (φ ^ n) := by
    obtain ⟨n, hn, he⟩ := exists_fieldFrobenius_pow_naturality (b i)
    rw [← baseChangedFieldFrobenius_pow_asHom] at he
    exact ⟨n, hn, End.ext he⟩
  choose n hn hcomm using h
  let N := ∏ i : I, n i
  have hN : 0 < N := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => (hn i).ne')
  have hcommN (i : I) : Commute (End.of (b i)) (φ ^ N) := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [show N = n i * m from hm, pow_mul]
    exact (hcomm i).pow_right m
  let f := (φ ^ N).asHom
  let left : (X ⟶ X) →ₗ[ℤ] (X ⟶ X) := (Preadditive.leftComp X f).toIntLinearMap
  let right : (X ⟶ X) →ₗ[ℤ] (X ⟶ X) := (Preadditive.rightComp X f).toIntLinearMap
  have hlin : left = right := by
    apply b.ext
    intro i
    exact congrArg End.asHom (hcommN i).eq
  refine ⟨N, hN, fun e => End.ext ?_⟩
  exact LinearMap.congr_fun hlin e.asHom

omit [Finite F] [Algebra F k] in
private theorem endToEnd0_mem_center {X : AbelianScheme (Spec (.of k))} (f : End X)
    (hf : ∀ e : End X, Commute e f) :
    endToEnd0 X f ∈ Subalgebra.center ℚ (End0 X) := by
  apply Subalgebra.mem_center_iff.mpr
  intro x
  obtain ⟨a, ha, e, he⟩ := Rationalization.exists_integral_multiple x.asHom
  have hx : endToEnd0 X (End.of e) = (a : ℚ) • x := by
    rw [Int.cast_smul_eq_zsmul]
    exact congrArg End.of he
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hx' : x = (a : ℚ)⁻¹ • endToEnd0 X (End.of e) := by
    rw [hx, inv_smul_smul₀ haQ]
  have h := congrArg (endToEnd0 X) (hf (End.of e)).eq
  rw [map_mul, map_mul] at h
  rw [hx', Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h]

/-- Some positive power of genuine Frobenius is central in the
rational endomorphism algebra over the extension field. -/
def HasCentralFieldFrobeniusPower (A : AbelianScheme (Spec (.of F))) : Prop :=
  let X := (baseChange (baseMap F k)).obj A
  ∃ n : ℕ, 0 < n ∧
    (endToEnd0 X (baseChangedFieldFrobenius (L := k) A)) ^ n ∈
      Subalgebra.center ℚ (End0 X)

theorem hasCentralFieldFrobeniusPower [Algebra.IsAlgebraic F k]
    (A : AbelianScheme (Spec (.of F))) : HasCentralFieldFrobeniusPower (k := k) A := by
  obtain ⟨n, hn, hc⟩ := exists_fieldFrobenius_pow_commute_end (k := k) A
  exact ⟨n, hn, by rw [← map_pow]; exact endToEnd0_mem_center _ hc⟩

end Langlands.AbelianScheme
