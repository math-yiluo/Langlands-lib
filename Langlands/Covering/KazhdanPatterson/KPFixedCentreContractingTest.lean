import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.Representation.Jacquet.ElementaryTrace
import Langlands.Representation.Jacquet.IwahoriContractionTrace
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Local power traces at a contracting element -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke.TestFunction BaseChange Jacquet
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The indicator of the double coset of a power, divided by its mass
computed by the left coset decomposition. -/
def kpContractingTest (g : G) (k : ℕ) : SchwartzBruhat G :=
  (((μ (K : Set G)).toReal : ℂ) * (Nat.card (K ⧸ conjIntersectionSubgroup K (g ^ k)) : ℂ))⁻¹ •
    doubleCosetIndicator K hK (g ^ k)

variable {N M Nbar : Subgroup G} (hMN : M ≤ Subgroup.normalizer N)
    (t : Subgroup.center M) (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- The normalized double-coset test computes the power of the compression. -/
theorem distribution_kpContractingTest {g : G} (hg : IsIwahoriContraction K N M Nbar g) (k : ℕ) :
    Character.distribution μ ρ hρ (kpContractingTest μ K hK g k) =
      LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK g ^ k) := by
  have := finite_quotient_conjIntersectionSubgroup K hK (g ^ k)
  let := Fintype.ofFinite (K ⧸ conjIntersectionSubgroup K (g ^ k))
  have he := twistedDistribution_doubleCosetIndicator μ ρ hρ K hK (g ^ k)
    (1 : Module.End ℂ V) (fun _ hx => hx)
  rw [twistedDistribution_one, show LinearMap.restrict (1 : Module.End ℂ V)
    (p := fixedVectors ρ K.toSubgroup) (fun _ hx => hx) = 1 from rfl, one_mul,
    hg.compressedAction_pow ρ hρ.1 hK] at he
  have hp : 0 < (μ (K : Set G)).toReal := ENNReal.toReal_pos
    (ne_of_gt (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩)) hK.measure_ne_top
  have hn : (((μ (K : Set G)).toReal : ℂ) * (Fintype.card (K ⧸ conjIntersectionSubgroup K (g ^ k)) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [kpContractingTest, map_smul, smul_eq_mul, Nat.card_eq_fintype_card, he, inv_mul_cancel_left₀ hn]

/-- Every positive power sees only the Jacquet quotient of the fixed space. -/
theorem distribution_kpContractingTest_jacquet
    (hg : IsIwahoriContraction K N M Nbar t.val.val) {k : ℕ} (hk : 0 < k) :
    Character.distribution μ ρ hρ (kpContractingTest μ K hK t.val.val k) =
      LinearMap.trace ℂ _ (elementaryJacquetAction ρ N M hMN K.toSubgroup t ^ k) := by
  let C := compressedAction ρ hρ.1 K hK t.val.val
  let Z := elementaryJacquetAction ρ N M hMN K.toSubgroup t
  let q := fixedJacquetMap ρ N M hMN K.toSubgroup
  have he (v) : q (C v) = Z (q v) :=
    Subtype.ext (mk_compressedAction_of_iwahoriContraction ρ hρ.1 hK hg hMN v)
  have hp (s : ℕ) (v) : q ((C ^ s) v) = (Z ^ s) (q v) := by
    induction s with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ s ih => rw [pow_succ', pow_succ' Z, Module.End.mul_apply, he, ih, Module.End.mul_apply]
  rw [distribution_kpContractingTest μ K hK ρ hρ hg]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ']
  exact trace_compressedAction_mul_of_iwahoriContraction ρ hρ.1 hK hg hMN (hρ.2 K)
    (C ^ s) ((Commute.refl C).pow_right s) (Z ^ (s + 1))
    (fun v => by simpa only [pow_succ' C, Module.End.mul_apply] using hp (s+1) v)

private theorem power_roots {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : Module.End ℂ W) (hinj : Function.Injective f) :
    ∃ z : Multiset ℂˣ, z.card = Module.finrank ℂ W ∧ ∀ k : ℕ,
      LinearMap.trace ℂ W (f ^ k) = (z.map fun a : ℂˣ => (a : ℂ) ^ k).sum := by
  have hn : 0 ∉ f.charpoly.roots := by
    intro h
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly f 0).mpr (Polynomial.isRoot_of_mem_roots h)
    have heq : ¬ f.HasEigenvalue 0 ↔ LinearMap.ker f = ⊥ := (LinearMap.not_hasEigenvalue_zero_tfae f).out 1 5
    exact heq.mpr (LinearMap.ker_eq_bot.mpr hinj) he
  let z : ℂ → ℂˣ := fun a => if ha : a = 0 then 1 else Units.mk0 a ha
  refine ⟨f.charpoly.roots.map z, ?_, ?_⟩
  · rw [Multiset.card_map, ← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  · intro k
    let b := Module.finBasis ℂ W
    rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow,
      Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow,
      LinearMap.charpoly_toMatrix, Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro a ha
    have hne : a ≠ 0 := fun h => hn (h ▸ ha)
    simp [z, hne]

/-- The roots are units with multiplicity exactly the dimension of the
fixed Jacquet space, bounded by the dimension of the original fixed space. -/
theorem exists_kpContractingTest_roots (hg : IsIwahoriContraction K N M Nbar t.val.val) :
    ∃ z : Multiset ℂˣ,
      z.card = Module.finrank ℂ (fixedVectors (action ρ N M hMN) (K.toSubgroup.comap M.subtype)) ∧
      z.card ≤ Module.finrank ℂ (fixedVectors ρ K.toSubgroup) ∧
      ∀ k : ℕ, 0 < k → Character.distribution μ ρ hρ (kpContractingTest μ K hK t.val.val k) =
        (z.map fun a : ℂˣ => (a : ℂ) ^ k).sum := by
  have := hρ.2 K
  have := finiteDimensional_fixedVectors_action_of_iwahoriContraction ρ hρ.1 hK hg hMN (hρ.2 K)
  let Z := elementaryJacquetAction ρ N M hMN K.toSubgroup t
  have hz : Function.Injective Z := by
    intro x y he
    have h : action ρ N M hMN t.val x.val = action ρ N M hMN t.val y.val := congrArg Subtype.val he
    have he' := congrArg (action ρ N M hMN t.val⁻¹) h
    exact Subtype.ext (by simpa only [Representation.inv_self_apply] using he')
  obtain ⟨z, hc, hp⟩ := power_roots Z hz
  refine ⟨z, hc, hc.le.trans ?_, fun k hk => ?_⟩
  · exact LinearMap.finrank_le_finrank_of_surjective
      (fixedJacquetMap_surjective_of_iwahoriContraction ρ hρ.1 hK hg hMN (hρ.2 K))
  · exact (distribution_kpContractingTest_jacquet μ K hK hMN t ρ hρ hg hk).trans (hp k)

end Langlands.KazhdanPatterson
