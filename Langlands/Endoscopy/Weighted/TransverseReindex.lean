import Langlands.Endoscopy.Weighted.TransverseGrid

/-! # A uniform transversality bound independent of chart labels -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.PolynomialJet

open MvPolynomial

universe u r v w a b e

variable {ι : Type v} {ξ : Type w} {ξ₀ : Type} {σ : Type a} {σ₀ : Type} {τ : Type e}
  {K : Type u} [Field K] {k : Type r} [Field k] [Algebra k K]
  (P : PolynomialJet τ (ξ ⊕ ι) K) (g : σ → MvPolynomial (ξ ⊕ ι) K)
  (u₀ B : MvPolynomial (ξ ⊕ ι) K) (l : ξ ≃ ξ₀) (s : σ₀ ≃ σ)

/-- Change the labels of chart coordinates while keeping parameters fixed. -/
def reindex : PolynomialJet τ (ξ₀ ⊕ ι) K where
  value i := rename (Sum.map l id) (P.value i)
  velocity i := rename (Sum.map l id) (P.velocity i)

private theorem eval_reindex {Ω : Type*} [Field Ω] [Algebra K Ω]
    (z : ξ₀ → Ω) (Y : ι → Ω) (p : MvPolynomial (ξ ⊕ ι) K) :
    aeval (Sum.elim z Y) (rename (Sum.map l id) p) = aeval (Sum.elim (z ∘ l) Y) p := by
  rw [aeval_rename, show Sum.elim z Y ∘ Sum.map l id = Sum.elim (z ∘ l) Y by
    funext i; cases i <;> rfl]

private theorem rank_reindex [Fintype ι] [Fintype τ]
    (h : FullRank.{u,r,v,w,a,v,e} P g u₀ B k) :
    FullRank.{u,r,v,0,0,v,e} (P.reindex l) (fun i => rename (Sum.map l id) (g (s i)))
      (rename (Sum.map l id) u₀) (rename (Sum.map l id) B) k := by
  intro Ω _ _ _ _ Y z
  simp only [reindex, eval_reindex]
  intro hg hu
  exact h Ω Y (z ∘ l) (fun i => by simpa only [s.apply_symm_apply] using hg (s.symm i)) hu

private theorem transverse_pullback [Fintype τ] (f : MvPolynomial τ k)
    {Ω : Type*} [Field Ω] [Algebra K Ω] (Y : ι → Ω)
    (h : (P.reindex l).Transverse (fun i => rename (Sum.map l id) (g (s i)))
      (rename (Sum.map l id) u₀) (rename (Sum.map l id) B) f Y) :
    P.Transverse g u₀ B f Y := by
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z
  have h' := h (z ∘ l.symm)
  have hz : z ∘ l.symm ∘ l = z := by ext; simp
  simp only [eval_substitution, eval_direction] at h' ⊢
  simp only [reindex, eval_reindex, Function.comp_assoc, hz] at h'
  exact fun hg => h' (fun i => hg (s i))

/-- The chart and equation labels can depend on the fields, provided they
are equivalent to the fixed finite types used to obtain the bound. -/
theorem exists_transverse_equiv (ι : Type v) (ξ₀ σ₀ : Type) [Fintype ι] [Finite ξ₀] [Finite σ₀]
    (d : ℕ) : ∃ q : ℕ, ∀ {k : Type r} [Field k] [Finite k] {K : Type u} [Field K] [Finite K]
      [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p], q < Nat.card k →
      ∀ {ξ : Type w} {σ : Type a} (_ : ξ ≃ ξ₀) (_ : σ₀ ≃ σ) {τ : Type e} [Fintype τ]
        (P : PolynomialJet τ (ξ ⊕ ι) K) (g : σ → MvPolynomial (ξ ⊕ ι) K)
        (u₀ B : MvPolynomial (ξ ⊕ ι) K) (f : MvPolynomial τ k), P.Bounded d →
        (∀ i, (g i).totalDegree ≤ d) → u₀.totalDegree ≤ d → B.totalDegree ≤ d →
        f.totalDegree ≤ d → Squarefree f → FullRank.{u,r,v,w,a,v,e} P g u₀ B k →
        ∃ y : ι → k, ∀ (Ω : Type b) [Field Ω] [Algebra K Ω],
          P.Transverse g u₀ B f (algebraMap K Ω ∘ algebraMap k K ∘ y) := by
  obtain ⟨q, hq⟩ := exists_transverse.{u,r,v,0,0,b,e} ι ξ₀ σ₀ d
  refine ⟨q, ?_⟩
  intro k _ _ K _ _ _ p _ _ _ hsize ξ σ l s τ _ P g u₀ B f hp hg hu hb hd hf hr
  have hp' : (P.reindex l).Bounded d :=
    ⟨fun i => (totalDegree_rename_le _ _).trans (hp.1 i),
     fun i => (totalDegree_rename_le _ _).trans (hp.2 i)⟩
  obtain ⟨y, hy⟩ := hq p hsize _ _ _ _ f hp'
    (fun i => (totalDegree_rename_le _ _).trans (hg (s i))) ((totalDegree_rename_le _ _).trans hu)
    ((totalDegree_rename_le _ _).trans hb) hd hf (rank_reindex P g u₀ B l s hr)
  refine ⟨y, ?_⟩
  intro Ω _ _
  exact transverse_pullback P g u₀ B l s f _ (hy Ω)

end Langlands.Endoscopy.Weighted.PolynomialJet
