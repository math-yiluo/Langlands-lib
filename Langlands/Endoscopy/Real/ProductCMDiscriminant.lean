import Langlands.Endoscopy.Real.ProductCMAssembly
import Langlands.Endoscopy.Real.ProductCharts

/-! # The global discriminant of a family of CM determinant rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField ComplexConjugate

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.CMHalfWeight Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global
open NumberField (IsTotallyReal IsCMField)
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u v w
variable {K : Type u} [Field K] [NumberField K] {s : Shape}

namespace AuxiliaryField

variable (L : AuxiliaryField K)

theorem even_of_unramified (v : FinitePlace K) (hv : v ∉ L.ramified) :
    Even ((topologicalData v).ord (algebraMap K (FiniteCompletion K v) L.radical.a)) := by
  let q := placeAbove L.E v
  let y := finiteIdeleProjection L.E q.1 (diagonalUnits L.E L.radical.b)
  have h : (y : FiniteCompletion L.E q.1) * (y : FiniteCompletion L.E q.1) =
      completionUnitInclusion v q.1 (finiteIdeleProjection K v (diagonalUnits K L.radical.a)) := by
    change algebraMap L.E (FiniteCompletion L.E q.1) L.radical.b *
      algebraMap L.E (FiniteCompletion L.E q.1) L.radical.b =
      FiniteExtension.completionMap v q.1 (algebraMap K (FiniteCompletion K v) L.radical.a)
    rw [← sq, ← map_pow, L.radical.square, FiniteExtension.completionMap_coe]
  have he := ((topologicalData q.1).ord_mul y.ne_zero y.ne_zero).symm.trans
    ((congrArg (topologicalData q.1).ord h).trans (order_inclusion v q.1 _))
  rw [(L.notMem_ramified v).mp hv q.1 q.2, Nat.cast_one, one_mul] at he
  exact ⟨_, he.symm⟩

theorem negative [IsTotallyReal K] (v : InfinitePlace K) :
    (realUnit v L.radical.a : ℝ) < 0 := by
  let f : K →+* ℂ := Complex.ofRealHom.comp
    ((realChart v).toRingHom.comp (algebraMap K v.Completion))
  let : Algebra K ℂ := f.toAlgebra
  let φ : L.E →ₐ[K] ℂ := IsAlgClosed.lift
  let R := L.radical
  have ha : (R.b : L.E) = -(IsCMField.complexConj L.E R.b) := by
    have h := div_eq_iff_eq_mul.mp R.anti
    rw [neg_one_mul] at h
    exact congrArg Units.val h
  have hc : conj (φ R.b) = -φ R.b := by
    have h := IsCMField.complexEmbedding_complexConj L.E φ.toRingHom R.b
    rw [← neg_eq_iff_eq_neg.mpr ha, map_neg] at h
    exact h.symm
  have hr : (realUnit v R.a : ℝ) = -‖φ R.b‖ ^ 2 := by
    apply Complex.ofReal_injective
    change algebraMap K ℂ R.a = _
    rw [← φ.commutes, ← R.square, map_pow, Complex.ofReal_neg, Complex.sq_norm,
      ← Complex.mul_conj, hc, mul_neg, neg_neg, sq]
  rw [hr]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr R.b.ne_zero)))

end AuxiliaryField

namespace Family

variable (F : Family K (Negative s))

def rowRad (i : s.I) : Kˣ :=
  if h : (s.kind i).detSign = 1 then 1 else (F.ext ⟨i, h⟩).radical.a

def discriminant : Kˣ := ∏ i, F.rowRad i

/-- The distinguished prime of one row detects it in every subproduct. -/
theorem odd_subproduct (i : Negative s) (J : Finset s.I) (hi : i.1 ∈ J) :
    let p := (F.ext i).p
    Odd ((topologicalData p).ord (algebraMap K (FiniteCompletion K p)
      ((∏ j ∈ J, F.rowRad j : Kˣ) : K))) := by
  let p := (F.ext i).p
  let d := (topologicalData p).orderHom.comp
    (Units.map (algebraMap K (FiniteCompletion K p)).toMonoidHom)
  change Odd (d (∏ j ∈ J, F.rowRad j)).toAdd
  rw [map_prod, toAdd_prod, ← Finset.add_sum_erase J _ hi]
  refine Odd.add_even ?_ ?_
  · rw [rowRad, dite_eq_right i.2]
    exact (F.ext i).radical.odd
  · refine Finset.sum_induction _ Even (fun _ _ ha hb => ha.add hb) Even.zero ?_
    intro j hj
    rw [rowRad]
    split
    · rw [map_one]
      exact Even.zero
    · rename_i h
      apply (F.ext ⟨j, h⟩).even_of_unramified p
      intro hp
      exact (Finset.mem_erase.mp hj).1 (congrArg Subtype.val (F.sparse p hp (F.ext i).p_mem))

theorem nonsquare_at (i : Negative s) :
    let p := (F.ext i).p
    ¬ IsSquare (algebraMap K (FiniteCompletion K p) F.discriminant) := by
  let p := (F.ext i).p
  change ¬ IsSquare (algebraMap K (FiniteCompletion K p) F.discriminant)
  rintro ⟨z, hz⟩
  have hn : z ≠ 0 := by
    intro h
    apply (map_ne_zero (algebraMap K (FiniteCompletion K p))).mpr F.discriminant.ne_zero
    rw [hz, h, zero_mul]
  apply Int.not_even_iff_odd.mpr (F.odd_subproduct i Finset.univ (Finset.mem_univ i.1))
  change Even ((topologicalData p).ord (algebraMap K (FiniteCompletion K p) F.discriminant))
  rw [hz, (topologicalData p).ord_mul hn hn]
  exact ⟨_, rfl⟩

theorem nonsquare (i : Negative s) : ¬ IsSquare (F.discriminant : K) := by
  rintro ⟨z, hz⟩
  exact F.nonsquare_at i ⟨_, (congrArg (algebraMap K (FiniteCompletion K (F.ext i).p)) hz).trans
    (map_mul _ z z)⟩

theorem nonsquare_binary (hd : s.DiscreteSeries) (h : s.NO = 2) :
    ¬ IsSquare (F.discriminant : K) := by
  have hn : s.eta ≠ 1 := by
    rw [hd (by rw [h]; decide), h]
    decide
  intro he
  apply hn
  exact Finset.prod_eq_one fun i _ => by_contradiction fun hi => F.nonsquare ⟨i, hi⟩ he

private theorem sign_cast : s.realSign = Units.map (Int.castRingHom ℝ).toMonoidHom s.eta := by
  unfold Shape.realSign
  rcases Int.units_eq_one_or s.eta with h|h <;> rw [h] <;> apply Units.ext <;> simp

variable [IsTotallyReal K]

theorem positive (v : InfinitePlace K) :
    0 < ((realUnit v F.discriminant / s.realSign : ℝˣ) : ℝ) := by
  rw [sign_cast, discriminant, Shape.eta, map_prod, map_prod, ← Finset.prod_div_distrib,
    Units.coe_prod]
  apply Finset.prod_pos
  intro i _
  rw [rowRad]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [(Int.units_eq_one_or (s.kind i).detSign).resolve_left h, Units.val_div_eq_div_val]
    apply div_pos_of_neg_of_neg ((F.ext ⟨i, h⟩).negative v)
    simp

def chart (v : InfinitePlace K) : RealIdentification s F.discriminant v :=
  RealIdentification.ofPositive s F.discriminant v fun _ => F.positive v

variable {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
  {T : CentralTests s K} {H : Setting.{u,v} s K}

theorem single_of_realization (hs : ∀ i : Orthogonal s, T.Signs i.2)
    (h : 1 < Module.finrank ℚ K → ∃ B : ℕ, ∀ n ≥ B, Admissible P u₀ T n →
      ∀ A : Preparation F P u₀ T n, ∃ R : Realization A H, R.Compatible F.discriminant) :
    SingleFieldStatement P u₀ H T :=
  F.single F.discriminant F.chart hs h

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
