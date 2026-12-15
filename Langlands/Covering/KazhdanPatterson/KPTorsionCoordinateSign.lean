import Langlands.Covering.KazhdanPatterson.KPRestrictedStarFactor
import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateSpectrum
import Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
import Langlands.Covering.KazhdanPatterson.KPStarTensorSymbol
import Langlands.BaseChange.ScalarCoordinateRegularity

/-! # The star sign in coordinates with a common even torsion limit -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial _root_.Matrix UniqueFactorizationMonoid LocalClassField ValuativeRel Classical
open GeneralLinear (scalar)
open Filter BaseChange JacquetLanglands
open scoped _root_.Topology
open private kpStarFactorNorms_of_regular_pow from
  Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof

private theorem prod_map_sum {ι α M : Type} [CommMonoid M] (s : Finset ι)
    (t : ι → Multiset α) (f : α → M) :
    ((∑ i ∈ s, t i).map f).prod = ∏ i ∈ s, ((t i).map f).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi,
      Multiset.map_add, Multiset.prod_add, ih]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

private theorem sign_data (g : GeneralLinear r F) (hn : Even n) (hg : IsRegularSemisimple (g ^ n)) :
    let P := g.val.charpoly
    let R := kpRootSumDiscriminant g.val
    R ≠ 0 ∧ kpStarSign g = ((normalizedFactors P).map (kpStarSignFactor r P)).prod * symbol (-1 : F) R ∧
      ((normalizedFactors P).map (fun p => ((kpStarFactorNorms r P p).2 : F))).prod = R ^ 2 := by
  obtain ⟨h, _, _, h2⟩ := kpStarFactorNorms_of_regular_pow (E := AlgebraicClosure F) g hn hg
  refine ⟨h, ?_, ?_⟩
  · rw [kpStarSign, dite_eq_left h]
    exact congrArg (_ * ·) (symbol_units (-1 : Fˣ) (Units.mk0 _ h)).symm
  · have H := congrArg (Units.coeHom F) h2
    rw [_root_.map_multiset_prod, Multiset.map_map, map_pow] at H
    exact H

private theorem symbol_neg_one_eq (h₂ : valuation F (2 : F) = 1) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : valuation F x ^ 2 = valuation F y ^ 2) :
    symbol (-1 : F) x = symbol (-1 : F) y := by
  have hv : valuation F x = valuation F y := pow_left_inj₀ (by simp) (by simp) (by decide : 2 ≠ 0) |>.mp he
  have h : symbol (-1 : F) (x / y) = 1 := by
    rw [show (-1 : F) = ((-1 : Fˣ) : F) by simp,
      show x / y = (↑(Units.mk0 (x / y) (div_ne_zero hx hy)) : F) from rfl, symbol_units]
    apply hilbertSymbol_eq_one_of_valuation_eq_one h₂
    · simp
    · change valuation F (x / y) = 1
      rw [map_div₀, hv, div_self ((_root_.map_ne_zero _).mpr hy)]
  simpa only [div_mul_cancel₀ _ hy, h, one_mul] using
    symbol_mul (-1 : F) (x / y) y (neg_ne_zero.mpr one_ne_zero) (div_ne_zero hx hy) hy

/-- Even regular powers with scalar limits in generating torsion coordinates give a
product formula for the star sign. -/
def TorsionCoordinateSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) : Prop :=
  Even n → valuation F (2 : F) = 1 →
  ∀ (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, CharZero (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, (valuation F).HasExtension (valuation (L i))]
    (d : ι → ℕ) (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i)) (x : ∀ i, (L i)ˣ),
    IsRegularSemisimple (g ^ n) → (∀ v i, e (g.val *ᵥ v) i = (B i).val *ᵥ e v i) →
    Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) →
    ∀ (m : ℕ), valuation F (m : F) = 1 → (∀ i, x i ^ m = 1) →
    ∀ (q : ℕ → ℕ), (∀ j, 0 < q j) → (∀ j, Even (q j)) →
    (∀ i, Tendsto (fun j => B i ^ q j) atTop (𝓝 (scalar (x i)))) →
    kpStarSign g = ∏ i, kpStarSign (B i)

attribute [local instance] LocalFieldTopology.t2Space

set_option maxHeartbeats 1600000 in
theorem torsionCoordinateSign : TorsionCoordinateSign F r n := by
  intro hn h₂ ι _ L _ _ _ _ _ _ _ _ d e g B x hg he hx m hm hxm q hq hqe hlim
  have he' (k : ℕ) (v) (i) : e ((g ^ k).val *ᵥ v) i = (B i ^ k).val *ᵥ e v i := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ← mulVec_mulVec, ih, he, pow_succ,
        Units.val_mul, ← mulVec_mulVec]
  have hB (i) := regularSemisimple_scalarCoordinate e (g ^ n) (fun j => B j ^ n) (he' n) hg i
  let (i : ι) : IsModuleTopology F (L i) := kpFactorModuleTopology F (L i)
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let E := AlgebraicClosure F
  let : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField F E
  let : NormedAlgebra F E := spectralNorm.normedAlgebra F E
  let : IsUltrametricDist E := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    exact isNonarchimedean_spectralNorm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hmE : ‖(m : E)‖ = 1 := by
    rw [← map_natCast (algebraMap F E), norm_algebraMap', ← norm_one (α := F),
      le_antisymm_iff, LocalGalois.localNormedField_le, LocalGalois.localNormedField_le, hm, map_one]
    exact ⟨le_rfl, le_rfl⟩
  have hc (i) (σ : L i →ₐ[F] E) : Continuous σ.toRingHom :=
    σ.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨hP, hcop, heval⟩ := torsionCoordinateSpectrum (F := F) (E := E) (r := r)
    ι L d e g B x he hx hc m hm0 hmE hxm q hq hqe hlim
  let P := g.val.charpoly
  let Q (i) := (B i).val.charpoly
  have hf := separatedFactorRestriction (F := F) (E := E) ι L P Q
    (fun i => charpoly_monic _) hP hcop
  have hfac (i) (p) (hp : p ∈ normalizedFactors (Q i)) := by
    obtain ⟨hi, hmon, hd⟩ := (Polynomial.mem_normalizedFactors_iff (charpoly_monic (B i).val).ne_zero).mp hp
    exact restrictedStarFactor (L := L i) h₂ r (d i) P (Q i) p hi hmon hd (hcop i) (heval i)
  obtain ⟨hR, hs, hsq⟩ := sign_data g hn hg
  have hS (i) := sign_data (B i) hn (hB i)
  rw [hs, hf, prod_map_sum]
  simp_rw [fun i => (hS i).2.1]
  rw [Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => (hfac i p hp).1)
  let R (i) := kpRootSumDiscriminant (B i).val
  have hN (i) : Algebra.norm F (R i) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hS i).1
  trans symbol (-1 : F) (∏ i, Algebra.norm F (R i))
  · apply symbol_neg_one_eq h₂ hR (Finset.prod_ne_zero_iff.mpr fun i _ => hN i)
    rw [← map_pow, ← map_pow, ← hsq, hf, prod_map_sum, ← Finset.prod_pow, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_pow, show R i ^ 2 = _ from (hS i).2.2.symm,
      _root_.map_multiset_prod, _root_.map_multiset_prod, _root_.map_multiset_prod]
    simp only [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => (hfac i p hp).2)
  · rw [symbol_prod _ _ _ (neg_ne_zero.mpr one_ne_zero) (fun i _ => hN i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← symbol_norm (L i) _ _ (neg_ne_zero.mpr one_ne_zero) (hS i).1, map_neg, map_one]

end Langlands.KazhdanPatterson.BlockStar
