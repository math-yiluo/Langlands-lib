import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Weil.Archimedean
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Odd constituents of an orthogonal parameter for the real Weil group -/

noncomputable section

namespace Langlands.Weil.Archimedean.RealWeil

open FiniteIndexRestriction Module

universe v

/-- The two normal forms with the lift on the right. -/
theorem cases_complex_j (w : RealWeil) :
    w = ofComplex w.complexPart ∨ w = ofComplex w.complexPart * j := by
  rcases w with ⟨z, _ | _⟩
  · exact Or.inl rfl
  · right
    change ((z, true) : RealWeil) = (z * 1 * 1, true)
    rw [mul_one, mul_one]

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A complex eigenline and its translate span the irreducible representation. -/
theorem exists_spanning_pair (ρ : Representation ℂ RealWeil V) (hirr : ρ.IsIrreducible) :
    ∃ v : V, v ≠ 0 ∧ (∀ z, ∃ c : ℂ, ρ (ofComplex z) v = c • v) ∧
      Submodule.span ℂ ({v, ρ j v} : Set V) = ⊤ := by
  let σ : Representation ℂ ComplexWeil V := ρ.comp ofComplex.toMonoidHom
  let emb : Subrepresentation σ ↪o Submodule ℂ V :=
    ⟨⟨Subrepresentation.toSubmodule, Subrepresentation.toSubmodule_injective⟩, Iff.rfl⟩
  let : WellFoundedLT (Subrepresentation σ) := emb.wellFoundedLT
  obtain ⟨S, hS, _⟩ := (eq_bot_or_exists_atom_le (⊤ : Subrepresentation σ)).resolve_left (by
    obtain ⟨x, hx⟩ := exists_ne_zero ρ hirr
    intro h
    have hx' : x ∈ (⊥ : Subrepresentation σ) := h ▸ (show x ∈ (⊤ : Subrepresentation σ) from trivial)
    exact hx hx')
  let := isIrreducible_toRepresentation_of_isAtom S hS
  have hdim := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
  obtain ⟨u, hu⟩ := exists_ne_zero S.toRepresentation this
  let v : V := u.val
  have hv : v ≠ 0 := fun h => hu (Subtype.ext h)
  have he (z : ComplexWeil) : ∃ c : ℂ, ρ (ofComplex z) v = c • v := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hdim (S.toRepresentation z u)
    exact ⟨c, congrArg Subtype.val hc.symm⟩
  refine ⟨v, hv, he, top_unique ?_⟩
  rw [← span_orbit_eq_top ρ hirr hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  change ρ w v ∈ Submodule.span ℂ ({v, ρ j v} : Set V)
  rcases cases_complex_j w with hw | hw
  · obtain ⟨c, hc⟩ := he w.complexPart
    rw [hw, hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
  · obtain ⟨c, hc⟩ := he (star w.complexPart)
    have h : ofComplex w.complexPart * j = j * ofComplex (star w.complexPart) := by
      rw [j_mul_ofComplex, star_star]
    rw [hw, h, map_mul, Module.End.mul_apply, hc, map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- This bound requires no continuity or semisimplicity test on the restriction. -/
theorem irreducible_finrank_le_two (ρ : Representation ℂ RealWeil V) (hirr : ρ.IsIrreducible) :
    finrank ℂ V ≤ 2 := by
  obtain ⟨v, _, _, h⟩ := exists_spanning_pair ρ hirr
  have hb := finrank_span_le_ncard (R := ℂ) {v, ρ j v} (by simp)
  rw [h, finrank_top] at hb
  exact hb.trans (by simpa using Set.ncard_insert_le v {ρ j v})

end Langlands.Weil.Archimedean.RealWeil

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil Module

/-- The trivial and sign characters in the coordinates of the real Weil group. -/
def IsRealLine {n : ℕ} (r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ) (a : ℂ) : Prop :=
  n = 1 ∧ (∀ z x, columnRep r (ofComplex z) x = x) ∧ ∀ x, columnRep r j x = a • x

/-- An orthogonal line is killed by the complex subgroup and the lift acts by a sign. -/
theorem isRealLine_of_odd {n : ℕ} (r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hirr : (columnRep r).IsIrreducible) (hp : HasParity (.untwisted RealWeil) r 1)
    (ho : Odd n) : IsRealLine r 1 ∨ IsRealLine r (-1) := by
  let ρ := columnRep r
  have hd := irreducible_finrank_le_two ρ hirr
  have hn : finrank ℂ (Fin n → ℂ) = n := by simp
  rw [hn] at hd
  have hn' : n = 1 := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨B, ⟨hB, hi⟩, _⟩ := hp.2
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ hirr
  have hspan := (finrank_eq_one_iff_of_nonzero' v hv).mp (hn.trans hn')
  have hBv : B v v ≠ 0 := by
    intro h
    apply hv
    apply hB.1
    intro x
    obtain ⟨b, rfl⟩ := hspan x
    rw [map_smul, h, smul_zero]
  have hs (w : RealWeil) : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∀ x, ρ w x = c • x := by
    obtain ⟨c, hc⟩ := hspan (ρ w v)
    have he : B (ρ w v) (ρ w v) = B v v := hi w v v
    rw [← hc, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq] at he
    refine ⟨c, sq_eq_one_iff.mp (mul_right_cancel₀ hBv (he.trans (one_mul _).symm)), ?_⟩
    intro x
    obtain ⟨b, rfl⟩ := hspan x
    rw [map_smul, ← hc, smul_comm]
  have hz (z : ComplexWeil) (x : Fin n → ℂ) : ρ (ofComplex z) x = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
    have hy0 : y ≠ 0 := by
      intro h
      exact z.ne_zero (hy.symm.trans (by rw [h]; simp))
    let t := Units.mk0 y hy0
    have ht : z = t * t := Units.ext (by simpa [sq, t] using hy.symm)
    obtain ⟨c, hc, he⟩ := hs (ofComplex t)
    rw [ht, map_mul, map_mul, Module.End.mul_apply, he, he, smul_smul, ← sq,
      sq_eq_one_iff.mpr hc, one_smul]
  obtain ⟨_, rfl | rfl, hj⟩ := hs j
  · exact Or.inl ⟨hn', hz, hj⟩
  · exact Or.inr ⟨hn', hz, hj⟩

/-- Lines with the same sign on the lift are isomorphic as Weil representations. -/
theorem IsRealLine.equiv {n t : ℕ} {r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    {r' : RealWeil →* Matrix.GeneralLinearGroup (Fin t) ℂ} {a : ℂ}
    (hr : IsRealLine r a) (hr' : IsRealLine r' a) :
    Nonempty ((columnRep r).Equiv (columnRep r')) := by
  obtain ⟨rfl, he, hj⟩ := hr
  obtain ⟨rfl, he', hj'⟩ := hr'
  have h : columnRep r = columnRep r' := by
    apply MonoidHom.ext
    intro w
    apply LinearMap.ext
    intro x
    rcases cases_complex_j w with h | h
    · rw [h, he, he']
    · rw [h, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, he, he', hj, hj']
  rw [h]
  exact ⟨Representation.Equiv.refl _⟩

universe u

variable {m : ℕ} {ρ : RealWeil →* full m (1 : ℂˣ)} {ι : Type u} [Fintype ι]

/-- The total dimension in the orthogonal coordinates. -/
theorem OrthogonalBlocks.real_dimension (D : OrthogonalBlocks ρ ι) :
    ∑ k, D.dim k = 2 * (m + 1) := by
  have h := D.coord.finrank_eq.symm
  rw [Module.finrank_pi_fintype] at h
  simpa [Space, Index, Half, two_mul] using h

/-- There is a single line of each sign and every other summand is a plane. -/
def OrthogonalBlocks.HasRealLines (D : OrthogonalBlocks ρ ι) : Prop :=
  ∃ i k : ι, i ≠ k ∧ IsRealLine (D.block i) 1 ∧ IsRealLine (D.block k) (-1) ∧
    (∀ l, l ≠ i → l ≠ k → D.dim l = 2) ∧ Fintype.card ι = m + 2

/-- On the real Weil group, stability for a multiplicity-free orthogonal sum
in even dimension singles out the trivial and sign constituents. -/
def RealOddBlocksStatement : Prop :=
  ∀ {m : ℕ} {ρ : RealWeil →* full m (1 : ℂˣ)} {ι : Type u} [Fintype ι]
    (D : OrthogonalBlocks ρ ι),
    ((∃ i, Odd (D.dim i)) ↔ D.HasRealLines) ∧
    ((¬ ∃ i, Odd (D.dim i)) ↔ (∀ i, D.dim i = 2) ∧ Fintype.card ι = m + 1)

/-- The centralizer criterion translates this dichotomy to stability. -/
theorem RealOddBlocksStatement.stable (h : RealOddBlocksStatement.{u})
    (hb : OrthogonalBlockCentralizerStatement.{0,u}) (D : OrthogonalBlocks ρ ι) :
    HasStableOrthogonalClass ρ ↔ D.HasRealLines :=
  (hb ρ D).2.2.2.2.1.trans (h D).1

end Langlands.Endoscopy.Real
