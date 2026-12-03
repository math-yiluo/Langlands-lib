import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.Tactic.Abel

/-! # The codimension contributed by the residues on the branches of a curve -/

universe u v w

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {ι : Type v}

/-- The differences between the branch residues and the residue in a chosen branch. -/
def branchResidueDifferences (i₀ : ι) : (ι → k) →ₗ[k] ({i : ι // i ≠ i₀} → k) where
  toFun f i := f i - f i₀
  map_add' f g := by
    ext i
    change (f i + g i) - (f i₀ + g i₀) = (f i - f i₀) + (g i - g i₀)
    abel
  map_smul' a f := by
    ext i
    change a * f i - a * f i₀ = a * (f i - f i₀)
    exact (mul_sub _ _ _).symm

@[simp]
theorem branchResidueDifferences_apply (i₀ : ι) (f : ι → k) (i : {i : ι // i ≠ i₀}) :
    branchResidueDifferences i₀ f i = f i - f i₀ := rfl

/-- Every tuple of differences occurs, using zero in the chosen branch. -/
theorem surjective_branchResidueDifferences (i₀ : ι) :
    Function.Surjective (branchResidueDifferences (k := k) i₀) := by
  classical
  intro f
  refine ⟨fun i ↦ if h : i ≠ i₀ then f ⟨i, h⟩ else 0, ?_⟩
  ext i
  simp [i.property]

/-- The differences vanish precisely on the diagonal. -/
theorem branchResidueDifferences_eq_zero_iff (i₀ : ι) (f : ι → k) :
    branchResidueDifferences i₀ f = 0 ↔ ∀ i j, f i = f j := by
  constructor
  · intro h
    have h₀ (i : ι) : f i = f i₀ := by
      by_cases hi : i = i₀
      · rw [hi]
      · exact sub_eq_zero.mp (congrFun h ⟨i, hi⟩)
    exact fun i j ↦ (h₀ i).trans (h₀ j).symm
  · intro h
    ext i
    exact sub_eq_zero.mpr (h i i₀)

/-- If the residues on `S` are diagonal, the residue differences are a surjective
linear quotient of `B/S`. The codimension of `S` is the number of branches minus
one exactly when `S` is the inverse image of the diagonal. -/
theorem finrank_quotient_ge_branch_count_sub_one [Fintype ι] (i₀ : ι)
    {B : Type w} [AddCommGroup B] [Module k B] (S : Submodule k B)
    [Module.Finite k (B ⧸ S)] (ρ : B →ₗ[k] (ι → k)) (hρ : Function.Surjective ρ)
    (hS : ∀ b ∈ S, ∀ i j, ρ b i = ρ b j) :
    Fintype.card ι - 1 ≤ Module.finrank k (B ⧸ S) ∧
      (Module.finrank k (B ⧸ S) = Fintype.card ι - 1 ↔
        ∀ b, (∀ i j, ρ b i = ρ b j) → b ∈ S) := by
  classical
  let D := {i : ι // i ≠ i₀}
  let d : B →ₗ[k] (D → k) := (branchResidueDifferences i₀).comp ρ
  have hd : Function.Surjective d := (surjective_branchResidueDifferences i₀).comp hρ
  have hk : S ≤ LinearMap.ker d := fun b hb ↦
    (branchResidueDifferences_eq_zero_iff i₀ (ρ b)).mpr (hS b hb)
  let q := S.liftQ d hk
  have hq : Function.Surjective q := by
    intro f
    obtain ⟨b, hb⟩ := hd f
    exact ⟨S.mkQ b, hb⟩
  have hcard : Fintype.card D = Fintype.card ι - 1 := by
    letI : Unique {i : ι // i = i₀} := ⟨⟨i₀, rfl⟩, fun i ↦ Subtype.ext i.property⟩
    rw [Fintype.card_subtype_compl (· = i₀), Fintype.card_unique (α := {i : ι // i = i₀})]
  have hdim : Module.finrank k (D → k) = Fintype.card ι - 1 := by
    rw [Module.finrank_pi, hcard]
  constructor
  · rw [← hdim]
    exact LinearMap.finrank_le_finrank_of_surjective hq
  · rw [← hdim]
    constructor
    · intro hrank b hb
      have hinj : Function.Injective q :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hq
      have he : q (S.mkQ b) = q 0 := by
        rw [map_zero]
        exact (branchResidueDifferences_eq_zero_iff i₀ (ρ b)).mpr hb
      exact (Submodule.Quotient.mk_eq_zero S).mp (hinj he)
    · intro h
      have hinj : Function.Injective q := (injective_iff_map_eq_zero q).mpr (by
        intro x hx
        obtain ⟨b, rfl⟩ := S.mkQ_surjective x
        exact (Submodule.Quotient.mk_eq_zero S).mpr
          (h b ((branchResidueDifferences_eq_zero_iff i₀ (ρ b)).mp hx)))
      exact (LinearEquiv.ofBijective q ⟨hinj, hq⟩).finrank_eq

/-- Rational evaluations on an algebra over `k` are determined by their kernels. -/
theorem rationalEvaluation_eq_of_ker_eq {B : Type w} [CommRing B] [Algebra k B]
    {f g : B →ₐ[k] k} (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) : f = g := by
  ext b
  have hb : b - algebraMap k B (g b) ∈ RingHom.ker g.toRingHom := by
    change g (b - algebraMap k B (g b)) = 0
    simp
  rw [← h] at hb
  change f (b - algebraMap k B (g b)) = 0 at hb
  simpa [sub_eq_zero] using hb

/-- Evaluation at finitely many distinct rational points is surjective onto the product
of their values. -/
theorem surjective_pi_of_distinct_rational_evaluations [Finite ι]
    {B : Type w} [CommRing B] [Algebra k B] (eval : ι → B →ₐ[k] k)
    (he : Function.Injective eval) : Function.Surjective (fun b i ↦ eval i b) := by
  classical
  let I (i : ι) := RingHom.ker (eval i).toRingHom
  have hs (i : ι) : Function.Surjective (eval i) := fun a ↦ ⟨algebraMap k B a, by simp⟩
  haveI (i : ι) : (I i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hs i)
  have hinj : Function.Injective I := fun _ _ h ↦ he (rationalEvaluation_eq_of_ker_eq h)
  let e (i : ι) : B ⧸ I i ≃+* k := (eval i).toRingHom.quotientKerEquivOfSurjective (hs i)
  intro x
  obtain ⟨z, hz⟩ := Ideal.quotientInfToPiQuotient_surj
    (I := I) (fun _ _ hij ↦ Ideal.isCoprime_of_isMaximal (hinj.ne hij)) (fun i ↦ (e i).symm (x i))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨b, funext fun i ↦ ?_⟩
  have hi := congrArg (e i) (congrFun hz i)
  have h : e i (Ideal.Quotient.mk (I i) b) = e i ((e i).symm (x i)) := hi
  rw [RingEquiv.apply_symm_apply] at h
  exact h

end Langlands.AbelianScheme
