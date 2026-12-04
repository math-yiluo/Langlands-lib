import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedSwapLifting
import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentSocleShuffleJacquetStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetAssembly
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.TwoSupercuspidalNonadjacentIrreducibilityProof
import Langlands.AllFieldBZ.Representation.Classification.IrreducibleTwoFactorProductSwapProof
import Langlands.Representation.Classification.JuxtaposedShuffleInducedIso
import Langlands.Representation.Classification.JuxtaposedSwapFromLibrary

/-! Transport between the nonidentity shuffles of a juxtaposed pair. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.JuxtaposedShuffle

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (twoBlockFactors shuffleExponent)
open Langlands.Classification.JuxtaposedShuffle (initShuffle idShuffle swapShuffle shuffle_induction
  shuffleExponent_swapShuffle shuffleExponent_add_one_lt_of_move exists_natCast_shuffleExponent
  twoBlocks_rankCast_eq_uniform)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem twist_ne_twist_one {r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    {a b : ℕ} (hab : b ≠ a + 1) :
    letI := T.topology
    (⟨r, (twistedFactor T A (b : ℝ)).isoClass⟩ :
        Σ d : ℕ, SupercuspidalClass.{uV,uF} (F := F.Carrier) (n := d)) ≠
      ⟨r, T.supercuspidalClassRealPowerTwist r 1 (twistedFactor T A (a : ℝ)).isoClass⟩ := by
  let _ := T.topology
  intro h
  have hc := eq_of_heq (Sigma.mk.inj h).2
  let ρ : CuspidalDatum.{uV,uF} T := ⟨r, hr, A.isoClass⟩
  have ht : ρ.twist ((b : ℤ) : ℝ) = ρ.twist (((a + 1 : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Int.cast_natCast,
      show ((a + 1 : ℕ) : ℝ) = 1 + (a : ℝ) by push_cast; ring, ← CuspidalDatum.twist_twist]
    exact congrArg (CuspidalDatum.mk r hr) hc
  have he := ρ.integralTwist_injective (cuspidalIntegralTwistFreeness T) ht
  omega

private theorem rankCast_nonempty_iso {m n : ℕ} (h : m = n) (B : BlockShape m)
    (A A' : letI := T.topology;
      ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (e : letI := T.topology;
      Nonempty ((T.normalizedProductInductionFunctor B).obj A ≅
        (T.normalizedProductInductionFunctor B).obj A')) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor (B.rankCast h)).obj A ≅
      (T.normalizedProductInductionFunctor (B.rankCast h)).obj A') := by
  subst n
  exact e

private theorem normalizedProduct_eq_of_shape_eq {n : ℕ} {B C : BlockShape n} (h : B = C)
    (A : letI := T.topology;
      ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (A' : letI := T.topology;
      ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (C.size i) F.Carrier))
    (hA : HEq A A') :
    letI := T.topology
    (T.normalizedProductInductionFunctor B).obj A =
      (T.normalizedProductInductionFunctor C).obj A' := by
  subst C
  obtain rfl := eq_of_heq hA
  rfl

private theorem twoBlockFactors_heq {r : ℕ} (hr : 0 < r)
    (A B : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier)) :
    letI := T.topology
    HEq (twoBlockFactors hr hr A B) (![A, B] : Fin 2 →
      SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier)) := by
  let _ := T.topology
  refine Function.hfunext rfl fun i i' hi => ?_
  obtain rfl : i = i' := eq_of_heq hi
  fin_cases i <;> exact HEq.rfl

/-- Twists whose integral exponents differ by more than one may exchange
positions in an actual two-factor normalized product. -/
theorem nonadjacentUniformSwap {r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (a b : ℕ) (hab : b + 1 < a) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor (BlockShape.uniform 2 r hr)).obj
        ![(twistedFactor T A (a : ℝ)).obj, (twistedFactor T A (b : ℝ)).obj] ≅
      (T.normalizedProductInductionFunctor (BlockShape.uniform 2 r hr)).obj
        ![(twistedFactor T A (b : ℝ)).obj, (twistedFactor T A (a : ℝ)).obj]) := by
  let _ := T.topology
  let A' := twistedFactor T A (a : ℝ)
  let B' := twistedFactor T A (b : ℝ)
  have h1 := twoSupercuspidalNonadjacentProductIrreducible.{uF,uV} F T r r hr hr A' B'
    (twist_ne_twist_one T hr A (by omega : b ≠ a + 1))
    (twist_ne_twist_one T hr A (by omega : a ≠ b + 1))
  have h2 := irreducibleTwoFactorProductSwap.{uF,uV} F T r hr A'.obj B'.obj
    A'.property.1 B'.property.1 h1
  obtain ⟨e⟩ := rankCast_nonempty_iso T (two_mul r).symm (Shahidi.twoBlocks r r hr hr)
    (twoBlockFactors hr hr A'.obj B'.obj) (twoBlockFactors hr hr B'.obj A'.obj) h2
  have hShape := twoBlocks_rankCast_eq_uniform hr
  have hAB := normalizedProduct_eq_of_shape_eq T hShape _ _ (twoBlockFactors_heq T hr A'.obj B'.obj)
  have hBA := normalizedProduct_eq_of_shape_eq T hShape _ _ (twoBlockFactors_heq T hr B'.obj A'.obj)
  exact ⟨eqToIso hAB.symm ≪≫ e ≪≫ eqToIso hBA⟩

/-- Every nonidentity shuffle of the two juxtaposed runs gives the same
actual normalized product as the initial shuffle. -/
theorem shuffle_induced_iso {q l r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (S : Finset (Fin (q + l))) (hS : S.card = q) (hid : S ≠ idShuffle q l) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor (BlockShape.uniform (q + l) r hr)).obj
        (shuffleFactors T A S (l : ℝ) 0) ≅
      (T.normalizedProductInductionFunctor (BlockShape.uniform (q + l) r hr)).obj
        (shuffleFactors T A (initShuffle q l) (l : ℝ) 0)) := by
  let _ := T.topology
  let I := T.normalizedProductInductionFunctor.{uF,uV} (BlockShape.uniform (q + l) r hr)
  let Q (S : Finset (Fin (q + l))) := shuffleFactors T A S (l : ℝ) 0
  refine shuffle_induction (fun S => Nonempty (I.obj (Q S) ≅ I.obj (Q (initShuffle q l))))
    ⟨Iso.refl _⟩ ?_ S hS hid
  rintro S ⟨iv, hiv⟩ ⟨jv, hjv⟩ hS hij hi hj hgap ⟨e⟩
  dsimp only at hij
  subst jv
  have hlt := shuffleExponent_add_one_lt_of_move hS hi hj hgap
  obtain ⟨a, ha⟩ := exists_natCast_shuffleExponent S l ⟨iv, hiv⟩
  obtain ⟨b, hb⟩ := exists_natCast_shuffleExponent S l ⟨iv + 1, hjv⟩
  rw [ha, hb] at hlt
  have h2 := nonadjacentUniformSwap T hr A a b (by exact_mod_cast hlt)
  rw [← ha, ← hb] at h2
  obtain ⟨e'⟩ := uniform_adjacentSwap.{uF,uV} (T := T) hr (Q S) iv hjv h2
  have hQ : Q (swapShuffle S ⟨iv, hiv⟩ ⟨iv + 1, hjv⟩) =
      fun k => Q S (Equiv.swap ⟨iv, hiv⟩ ⟨iv + 1, hjv⟩ k) := by
    funext k
    simp only [Q, shuffleFactors, shuffleExponent_swapShuffle S (l : ℝ) 0 rfl
      ⟨fun _ => hj, fun _ => hi⟩]
  rw [hQ]
  exact ⟨e'.symm ≪≫ e⟩

end Langlands.AllFieldBZ.Classification.JuxtaposedShuffle
