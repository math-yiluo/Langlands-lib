import Langlands.Algebra.ReducedCharpolyRegularElements
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.JacquetLanglands.DivisionTraceIndependence
import Mathlib.Algebra.GroupWithZero.Action.Center

/-! # Central characters of the constituents of an elliptic expansion -/

noncomputable section

namespace Langlands.JacquetLanglands

open CentralSimple _root_.Polynomial

universe u uV uW

section Scalars

variable (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]

/-- The central inclusion of the scalar units in the units of a division algebra. -/
def divisionScalarToCenter : Fˣ →* Subgroup.center Dˣ :=
  (Units.map (algebraMap F D : F →* D)).codRestrict _ fun z =>
    Subgroup.mem_center_iff.mpr fun g =>
      Units.ext ((Algebra.commutes (z : F) (g : D)).symm)

/-- Every central unit of a central division algebra is a scalar unit. -/
theorem divisionScalarToCenter_surjective [Algebra.IsCentral F D] :
    Function.Surjective (divisionScalarToCenter F D) := by
  intro g
  have hg : ((g : Dˣ) : D) ∈ Subalgebra.center F D := by
    change ((g : Dˣ) : D) ∈ Set.center D
    exact (Subgroup.centerUnitsEquivUnitsCenter D g).val.property
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff F).mp hg
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨Units.mk0 a ha₀, Subtype.ext (Units.ext ?_)⟩
  exact ha.symm

variable [CharZero F] [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- Matched regular elements remain matched after multiplication by the same scalar unit. -/
private theorem Corresponds.scalar_mul {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}
    (h : Corresponds F D g g') (z : Fˣ) :
    Corresponds F D (GeneralLinear.scalar z * g)
      ((divisionScalarToCenter F D z : Dˣ) * g') := by
  have : Infinite F := Infinite.of_injective (fun k : ℕ => (k : F)) Nat.cast_injective
  let M : Matrix (Fin n) (Fin n) F := g
  have hm : ((GeneralLinear.scalar z * g : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      (z : F) • M := by
    change Matrix.scalar _ (z : F) * M = _
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hd : ((((divisionScalarToCenter F D z : Dˣ) * g') : Dˣ) : D) = (z : F) • (g' : D) :=
    (Algebra.smul_def _ _).symm
  have hreg := reducedCharpoly_separable_smul z.ne_zero h.2.1
  have hp : ((z : F) • M).charpoly = reducedCharpoly F D ((z : F) • (g' : D)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    suffices he : ∀ x : F, (((z : F) • M).charpoly).eval x =
        (reducedCharpoly F D ((z : F) • (g' : D))).eval x by
      simpa only [he, Set.ofPred_true] using (Set.infinite_univ : (Set.univ : Set F).Infinite)
    intro x
    obtain ⟨y, rfl⟩ : ∃ y : F, (z : F) * y = x :=
      ⟨(z : F)⁻¹ * x, by rw [← mul_assoc, mul_inv_cancel₀ z.ne_zero, one_mul]⟩
    rw [reducedCharpoly_smul _ z.ne_zero, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
      ← mul_assoc, inv_mul_cancel₀ z.ne_zero, one_mul, ← h.eq_reducedDegree, ← h.2.2,
      Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hdet (N : Matrix (Fin n) (Fin n) F) : ((z : F) • N).det = (z : F) ^ n * N.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [← hdet, smul_sub, Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul]
    rfl
  apply (corresponds_iff F D _ _).mpr
  rw [IsRegularSemisimple, IsRegular, hm, hd, hp]
  exact ⟨hreg, hreg, rfl⟩

end Scalars

section CharacterExpansion

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ}

attribute [local instance] generalLinear_t2Space generalLinear_locallyCompactSpace
  generalLinear_totallyDisconnectedSpace

/-- In an elliptic character expansion, a division character with nonzero coefficient
has the same scalar central character as the split representation. -/
theorem scalarCharacter_eq_of_ne_zero_coefficient (hn : Module.finrank F D = n ^ 2)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (cπ : UnitaryCentralCharacter π)
    {J : Type} [Fintype J] (τ : J → SmoothRep.{0, u, uW} ℂ Dˣ)
    [∀ j, FiniteDimensional ℂ (τ j)]
    (hτ : ∀ j, (τ j).representation.IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((τ i).representation.Equiv (τ j).representation))
    (ω : J → (Subgroup.center Dˣ →* ℂˣ))
    (hω : ∀ j (z : Subgroup.center Dˣ) (v : τ j),
      (τ j).representation (z : Dˣ) v = (ω j z : ℂ) • v)
    (a : J → ℂ)
    (hexp : ∀ (g : GeneralLinear n F) (g' : Dˣ), Corresponds F D g g' →
      HasCharacterValue π hπ g (∑ j, a j * LinearMap.trace ℂ (τ j) ((τ j).representation g')))
    {j : J} (hj : a j ≠ 0) :
    (ω j).comp (divisionScalarToCenter F D) = cπ.character.comp GeneralLinear.scalarToCenter := by
  ext z
  let s := GeneralLinear.scalarToCenter (n := n) z
  let t := divisionScalarToCenter F D z
  let b := fun i => a i * ((ω i t : ℂ) - (cπ.character s : ℂ))
  let θ := fun i (x : Dˣ) => LinearMap.trace ℂ (τ i) ((τ i).representation x)
  have hθ (i : J) (x : Dˣ) : θ i (t * x) = (ω i t : ℂ) * θ i x := by
    have hρ : (τ i).representation (t * x) = (ω i t : ℂ) • (τ i).representation x := by
      ext v
      rw [map_mul, Module.End.mul_apply, hω]
      rfl
    change LinearMap.trace ℂ (τ i) ((τ i).representation (t * x)) = _
    rw [hρ, map_smul, smul_eq_mul]
  have hb : b = 0 := by
    apply coeff_eq_zero_of_traceSum_corresponds F D hn τ hτ hne
    intro g g' h
    have he := (hexp (s * g) (t * g') (h.scalar_mul F D z)).unique
      (BaseChange.hasCharacterValue_mul_left_of_scalar (hexp g g' h) (cπ.acts s))
    change ∑ i, a i * θ i (t * g') = (cπ.character s : ℂ) * ∑ i, a i * θ i g' at he
    simp_rw [hθ] at he
    rw [Finset.mul_sum] at he
    calc
      ∑ i, b i * θ i g' =
          (∑ i, a i * ((ω i t : ℂ) * θ i g')) -
            ∑ i, (cπ.character s : ℂ) * (a i * θ i g') := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hb j)).resolve_left hj)

end CharacterExpansion

end Langlands.JacquetLanglands
