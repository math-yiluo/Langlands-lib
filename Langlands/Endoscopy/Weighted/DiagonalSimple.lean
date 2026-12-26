import Langlands.Endoscopy.Weighted.TransverseReindex
import Langlands.Endoscopy.Weighted.AffineSpecialization
import Langlands.Endoscopy.Weighted.DiagonalDirection

/-! # Uniform simple intersection on diagonal charts -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.DiagonalChart
open MvPolynomial

universe u r v w b e

variable {K : Type u} [Field K] {σ : Type w} [Fintype σ] (D : DiagonalChart K σ) (n : ℕ)

/-- On the open chart `t ≠ 0`, every zero avoids the branch locus and
has nonvanishing derivative along the polynomial direction. -/
def Simple (p : MvPolynomial (Option σ) K) : Prop :=
  ∀ (Ω : Type b) [Field Ω] [Algebra K Ω] (z : Option σ → Ω),
    (∀ i, aeval z (D.equation n i) = 0) → z none ≠ 0 → aeval z p = 0 →
    aeval z (branch K σ) ≠ 0 ∧ aeval z (AffineFamily.along (D.direction n) p) ≠ 0

private theorem simple_of_transverse {k : Type r} [Field k] [Algebra k K]
    {ι : Type v} [Fintype ι] {τ : Type e} [Fintype τ]
    (A : AffineFamily τ (Option σ) ι K) (f : MvPolynomial τ k) (Y : ι → K)
    (h : ∀ (Ω : Type b) [Field Ω] [Algebra K Ω],
      (A.jet (D.direction n)).Transverse (fun i => rename Sum.inl (D.equation n i))
        (rename Sum.inl (X none)) (rename Sum.inl (branch K σ)) f (algebraMap K Ω ∘ Y)) :
    Simple.{u,w,b} D n (aeval (A.specialize Y) f) := by
  intro Ω _ _ z hz ht hf
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he (p : MvPolynomial (Option σ) K) :
      aeval (Sum.elim z (algebraMap K Ω ∘ Y)) (rename Sum.inl p) = aeval z p := by
    rw [aeval_rename]
    rfl
  have hu := (he (X none)).trans (aeval_X z none)
  obtain ⟨hB, hV⟩ := h Ω z (fun i => (he _).trans (hz i)) (hu.symm ▸ ht)
    ((A.eval_value Y f z).trans hf)
  exact ⟨fun h₀ => hB ((he _).trans h₀),
    fun h₀ => hV ((A.eval_direction Y (D.direction n) f z).trans h₀)⟩

/-- For fixed exponent, number of root variables, parameter type and degree
bound, a single field-size threshold suffices for simple intersections. -/
theorem exists_simple (ι : Type v) [Fintype ι] (n c d : ℕ) [NeZero n] :
    ∃ q : ℕ, ∀ {k : Type r} [Field k] [Finite k] {K : Type u} [Field K] [Finite K]
      [Algebra k K], q < Nat.card k → ∀ {σ : Type w} [Fintype σ], Fintype.card σ = c →
      ∀ (D : DiagonalChart K σ), (∀ i, D.b i ≠ 0) → ∀ {τ : Type e} [Fintype τ]
        (A : AffineFamily τ (Option σ) ι K) (f : MvPolynomial τ k),
        A.Bounded d → f.totalDegree ≤ d → Squarefree f →
        (∀ (L : Type v) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
          (z : Option σ → L), (∀ i, aeval z (D.equation n i) = 0) → z none ≠ 0 →
          LinearIndependent L (fun i j => aeval z (A.coeff i j))) →
        ∃ y : ι ⊕ ι → k, Simple.{u,w,b} D n
          (aeval ((A.double none).specialize (algebraMap k K ∘ y)) f) := by
  obtain ⟨q, hq⟩ := PolynomialJet.exists_transverse_equiv.{u,r,v,w,w,b,e}
    (ι ⊕ ι) (Option (Fin c)) (Fin c) (d + 1 + (n + n * c) + 1)
  refine ⟨q, ?_⟩
  intro k _ _ K _ _ _ hsize σ _ hc D hb τ _ A f hA hd hf hr
  let l := Fintype.equivFinOfCardEq hc
  let _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hjet := (hA.double none).jet (D.direction n) (D.degree_direction n)
  rw [hc] at hjet
  have hle := Nat.le_mul_of_pos_left c (NeZero.pos n)
  obtain ⟨y, hy⟩ := hq (ringChar k) hsize (Equiv.optionCongr l) l.symm _ _ _ _ f hjet
    (fun i => (totalDegree_rename_le _ _).trans ((D.degree_equation n i).trans (by omega)))
    ((totalDegree_rename_le _ _).trans ((totalDegree_X _).le.trans (by omega)))
    ((totalDegree_rename_le _ _).trans (degree_branch.trans (by omega))) (by omega)
    hf (D.fullRank n A hb hr)
  exact ⟨y, D.simple_of_transverse n _ _ _ hy⟩

end Langlands.Endoscopy.Weighted.DiagonalChart
