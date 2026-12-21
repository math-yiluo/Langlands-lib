import Langlands.Endoscopy.Weighted.TriangularWalls
import Langlands.Endoscopy.Weighted.TorusCancellationProof
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin

/-! # Clearing character denominators in graded triangular equations -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
open LogGerm

universe t

variable {I ι J κ : Type} [Fintype I] {F : Type t} [NontriviallyNormedField F]

/-- Extract the positive content of a nonzero character. -/
private theorem primitive_part {β : I → ℤ} (hβ : β ≠ 0) :
    ∃ (m : ℕ) (α : I → ℤ), m ≠ 0 ∧ Primitive α ∧ β = (m : ℤ) • α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
  obtain ⟨α, ha, hg⟩ := Finset.extract_gcd β ⟨i, Finset.mem_univ i⟩
  obtain ⟨ν, hν⟩ := Finset.gcd_eq_sum_mul Finset.univ α
  let g := Finset.univ.gcd β
  have hcast : (g.natAbs : ℤ) = g := by
    rw [Int.natCast_natAbs, Int.abs_eq_normalize, Finset.normalize_gcd]
  refine ⟨g.natAbs, α, ?_, ⟨ν, hν.symm.trans hg⟩, ?_⟩
  · exact Int.natAbs_ne_zero.mpr fun h => hi (Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i))
  · funext j
    rw [Pi.smul_apply, smul_eq_mul, hcast]
    exact ha j (Finset.mem_univ j)

private theorem factor_wall [CharZero F] {β : I → ℤ} (hβ : β ≠ 0) :
    ∃ (α : I → ℤ) (u : Torus F I → F), Primitive α ∧ Continuous u ∧ u 1 ≠ 0 ∧
      ∀ b, wall β b = u b * wall α b := by
  obtain ⟨m, α, hm, ha, rfl⟩ := primitive_part hβ
  refine ⟨α, fun b => ∑ j ∈ Finset.range m, (eval α b : F) ^ j, ha, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun j _ =>
      (Units.continuous_val.comp (continuous_torusEval α)).pow j
  · simpa [torusEval_one] using (Nat.cast_ne_zero (R := F)).mpr hm
  · intro b
    simp only [wall, torusEval_zsmul, zpow_natCast, Units.val_pow_eq_pow_val, geom_sum_mul]

/-- Factor a finite list of character differences, keeping all multiplicities. -/
theorem primitiveWalls : PrimitiveWallsStatement.{t} := by
  intro F _ _ I _ n β hβ
  choose α u ha hu hu1 h using fun j => factor_wall (F := F) (hβ j)
  refine ⟨α, fun b => ∏ j, u j b, ha, ?_, Finset.prod_ne_zero_iff.mpr (fun j _ => hu1 j), ?_⟩
  · exact (continuous_finsetProd _ fun j _ => hu j).continuousAt
  · intro b
    simp only [walls, h, Finset.prod_mul_distrib]

section Degree

variable {D E : ℕ} {f g : Torus F I → (ι → F) → F}

private theorem space_mono (h : D ≤ E) : space F I ι D ≤ space F I ι E := by
  apply Submodule.span_mono
  rintro _ ⟨β, p, hp, rfl⟩
  exact ⟨β, p, hp.trans h, rfl⟩

private theorem one_mem_space : (1 : Torus F I → (ι → F) → F) ∈ space F I ι 0 := by
  refine Submodule.subset_span ⟨0, 1, by simp, ?_⟩
  funext b z
  simp [eval]

/-- The integration degree bounds add under pointwise multiplication. -/
private theorem mul_mem_space (hf : f ∈ space F I ι D) (hg : g ∈ space F I ι E) :
    f * g ∈ space F I ι (D + E) := by
  refine space_induction (fun f => f * g ∈ space F I ι (D + E))
    (fun α p hp => ?_) (by simp) (fun f f' hf hf' => ?_) (fun c f hf => ?_) hf
  · refine space_induction (fun g => spaceMonomial α p * g ∈ space F I ι (D + E))
      (fun β q hq => ?_) (by simp) (fun g g' hg hg' => ?_) (fun c g hg => ?_) hg
    · have he : spaceMonomial α p * spaceMonomial β q = spaceMonomial (α + β) (p * q) := by
        funext b z
        simp only [Pi.mul_apply, spaceMonomial, torusEval_add, Units.val_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _
      rw [he]
      exact spaceMonomial_mem _ ((MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq))
    · rw [mul_add]
      exact add_mem hg hg'
    · rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hg
  · rw [add_mul]
    exact add_mem hf hf'
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hf

private theorem walls_mem_space [Fintype J] (β : J → I → ℤ) :
    (fun b _ => walls β b) ∈ space F I ι 0 := by
  suffices ∀ s : Finset J, (fun b _ => ∏ j ∈ s, wall (β j) b) ∈ space F I ι 0 from
    this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Pi.one_def] using (one_mem_space (F := F) (I := I) (ι := ι))
  | insert j s hj ih =>
    have hw : (fun b _ => wall (β j) b) ∈ space F I ι 0 := by
      have h := sub_mem (spaceMonomial_mem (β j) (p := (1 : MvPolynomial ι F))
        (D := 0) (by simp)) one_mem_space
      simpa [spaceMonomial, wall, Pi.sub_def] using h
    simp only [Finset.prod_insert hj]
    simpa only [Pi.mul_def] using mul_mem_space hw ih

end Degree

variable {T : Set (Torus F I)} {a d : Torus F I → F}

/-- A product of nontrivial character differences that stays nonzero on `T`. -/
private def IsDenominator (T : Set (Torus F I)) (d : Torus F I → F) : Prop :=
  ∃ (n : ℕ) (β : Fin n → I → ℤ), (∀ j, β j ≠ 0) ∧ (∀ b ∈ T, d b ≠ 0) ∧ d = walls β

private theorem IsDenominator.one : IsDenominator T 1 := by
  refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, by simp, ?_⟩
  funext b
  simp [walls]

private theorem IsDenominator.mul (ha : IsDenominator T a) (hd : IsDenominator T d) :
    IsDenominator T (a * d) := by
  obtain ⟨m, α, hα, haT, rfl⟩ := ha
  obtain ⟨n, β, hβ, hdT, rfl⟩ := hd
  refine ⟨m + n, Fin.append α β, ?_, fun b hb => mul_ne_zero (haT b hb) (hdT b hb), ?_⟩
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using And.intro hα hβ
  · funext b
    simp only [Pi.mul_apply, walls, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem IsDenominator.prod (s : Finset J) {d : J → Torus F I → F}
    (hd : ∀ j, IsDenominator T (d j)) : IsDenominator T (∏ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert j s hj ih => rw [Finset.prod_insert hj]; exact (hd j).mul ih

private theorem IsDenominator.mem (hd : IsDenominator T d) :
    (fun b _ => d b) ∈ space F I ι 0 := by
  obtain ⟨_, β, _, _, rfl⟩ := hd
  exact walls_mem_space β

/-- A single denominator clears the germ uniformly in all integration variables. -/
private def Cleared (T : Set (Torus F I)) (D : ℕ) (f : Torus F I → (ι → F) → F) : Prop :=
  ∃ d, IsDenominator T d ∧ ∃ p ∈ space F I ι D, ∀ᶠ b in 𝓝[T] 1, ∀ z, p b z = d b * f b z

variable {D E : ℕ} {f g : Torus F I → (ι → F) → F}

private theorem IsDenominator.mul_mem (hd : IsDenominator T d) (hf : f ∈ space F I ι D) :
    (fun b z => d b * f b z) ∈ space F I ι D := by
  simpa only [Pi.mul_def, Nat.zero_add] using mul_mem_space hd.mem hf

private theorem Cleared.of_mem (hf : f ∈ space F I ι D) : Cleared T D f := by
  exact ⟨1, .one, f, hf, Eventually.of_forall fun b z => by simp⟩

private theorem Cleared.mono (hf : Cleared T D f) (h : D ≤ E) : Cleared T E f := by
  obtain ⟨d, hd, p, hp, he⟩ := hf
  exact ⟨d, hd, p, space_mono h hp, he⟩

private theorem Cleared.mul (hf : Cleared T D f) (hg : Cleared T E g) :
    Cleared T (D + E) (f * g) := by
  obtain ⟨a, ha, p, hp, hep⟩ := hf
  obtain ⟨d, hd, q, hq, heq⟩ := hg
  refine ⟨a * d, ha.mul hd, p * q, mul_mem_space hp hq, ?_⟩
  filter_upwards [hep, heq] with b hb hb' z
  simp only [Pi.mul_apply, hb, hb']
  exact mul_mul_mul_comm _ _ _ _

private theorem Cleared.add (hf : Cleared T D f) (hg : Cleared T D g) :
    Cleared T D (f + g) := by
  obtain ⟨a, ha, p, hp, hep⟩ := hf
  obtain ⟨d, hd, q, hq, heq⟩ := hg
  have hsum := (space F I ι D).add_mem (hd.mul_mem hp) (ha.mul_mem hq)
  refine ⟨a * d, ha.mul hd, _, hsum, ?_⟩
  filter_upwards [hep, heq] with b hb hb' z
  simp only [Pi.add_apply, Pi.mul_apply, hb, hb']
  rw [mul_add, mul_left_comm (d b) (a b), mul_assoc, mul_assoc]

private theorem Cleared.smul (hf : Cleared T D f) (c : F) : Cleared T D (c • f) := by
  obtain ⟨d, hd, p, hp, he⟩ := hf
  refine ⟨d, hd, c • p, Submodule.smul_mem _ c hp, ?_⟩
  filter_upwards [he] with b hb z
  simp only [Pi.smul_apply, smul_eq_mul, hb]
  exact mul_left_comm _ _ _

private theorem Cleared.prod (s : Finset J) {δ : J → ℕ} {y : J → Torus F I → (ι → F) → F}
    (hy : ∀ j, Cleared T (δ j) (y j)) : Cleared T (∑ j ∈ s, δ j) (∏ j ∈ s, y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact .of_mem one_mem_space
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (hy j).mul ih

/-- Substitute fractions into a graded expression and clear all the terms of the span. -/
private theorem generated.cleared {δ : J → ℕ} {y : J → Torus F I → (ι → F) → F}
    (hf : generated T δ y D f) (hy : ∀ j, Cleared T (δ j) (y j)) : Cleared T D f := by
  obtain ⟨g, hg, he⟩ := hf
  have hg' : Cleared T D g := by
    clear he
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m, k, j, p, hp, hdeg, rfl⟩ := hg
      have hprod := Cleared.prod Finset.univ (fun i => hy (j i))
      simpa only [Pi.mul_def, Finset.prod_apply] using
        ((Cleared.of_mem hp).mul hprod).mono hdeg
    | zero => exact .of_mem (zero_mem _)
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c _ _ h => exact h.smul c
  obtain ⟨d, hd, p, hp, hep⟩ := hg'
  refine ⟨d, hd, p, hp, ?_⟩
  filter_upwards [he, hep] with b hb hb' z
  rw [hb, hb']

/-- In a triangular system the left-hand wall factors join the denominator. -/
private theorem Triangular.cleared {n : ℕ} {δ : Fin n → ℕ}
    {y : Fin n → Torus F I → (ι → F) → F} (hy : Triangular T δ y) (i : Fin n) :
    Cleared T (δ i) (y i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨m, β, hβ, hT, h⟩ := hy i
    obtain ⟨d, hd, p, hp, he⟩ := h.cleared fun j => ih j.val j.property
    have hw : IsDenominator T (walls β) := ⟨m, β, hβ, hT, rfl⟩
    refine ⟨d * walls β, hd.mul hw, p, hp, ?_⟩
    filter_upwards [he] with b hb z
    rw [hb, Pi.mul_apply, mul_assoc]

/-- Clear all output components with a single product, then extract its primitive walls. -/
theorem triangularOutput : TriangularOutputStatement.{t} := by
  classical
  intro F _ _ I ι κ _ _ _ T D w hw
  obtain ⟨n, δ, y, hy, hw⟩ := hw
  choose d hd p hp he using fun k => (hw k).cleared hy.cleared
  obtain ⟨N, β, hβ, hT, hdβ⟩ := IsDenominator.prod Finset.univ hd
  obtain ⟨α, u, ha, hu, hu1, hfact⟩ := primitiveWalls F I N β hβ
  have hprod (b : Torus F I) : (∏ k, d k) b = u b * walls α b := by rw [hdβ, hfact]
  let e : κ → Torus F I → F := fun k => ∏ j ∈ Finset.univ.erase k, d j
  have heprod (k : κ) : e k * d k = ∏ j, d j := Finset.prod_erase_mul _ d (Finset.mem_univ k)
  refine ⟨N, α, u, ha, ?_, hu, hu1, fun k b z => e k b * p k b z, ?_, ?_⟩
  · intro b hb hzero
    exact hT b hb (by rw [hprod, hzero, mul_zero])
  · intro k
    exact (IsDenominator.prod (Finset.univ.erase k) hd).mul_mem (hp k)
  · filter_upwards [eventually_all.mpr he] with b hb z k
    rw [hb k z, ← mul_assoc, ← Pi.mul_apply, heprod, hprod]

/-- Primitive wall factorization and denominator clearing for triangular outputs. -/
theorem triangularWalls : TriangularWallsStatement.{t} :=
  ⟨primitiveWalls, triangularOutput⟩

end Langlands.Endoscopy.Weighted.Unramified.TorusCancellation
