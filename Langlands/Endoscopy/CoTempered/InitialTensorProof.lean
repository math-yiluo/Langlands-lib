import Langlands.Endoscopy.Parameter.TensorBlocksProof
import Langlands.Endoscopy.Parameter.BlockGammaProof
import Langlands.Endoscopy.CoTempered.InitialTensor

/-! # Reading the tensor products in terms of the initial multisets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v w
namespace InitialCalculation

private theorem reverse_weight {M : Type*} [CommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∏ i : Fin n, f ((n : ℤ) - 1 - 2 * (i : ℕ))) =
      ∏ i ∈ Finset.range n, f (2 * (i : ℤ) + 1 - (n : ℤ)) := by
  let g (i : ℕ) := f ((n : ℤ) - 1 - 2 * i)
  refine (Fin.prod_univ_eq_prod_range g n).trans
    ((Finset.prod_range_reflect g n).symm.trans (Finset.prod_congr rfl ?_))
  intro i hi
  unfold g
  rw [Finset.mem_range] at hi
  congr 1
  omega

private theorem exchange_spectrum (X : Multiset ℂ) (d : ℕ) (f : ℤ → ℂ → ℂ) :
    (∏ i : Fin d, (X.map (f ((d : ℤ) - 1 - 2 * (i : ℕ)))).prod) =
      (X.map fun z => ∏ i ∈ Finset.range d, f (2 * (i : ℤ) + 1 - (d : ℤ)) z).prod := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons z X ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih,
      reverse_weight d (fun a => f a z)]

theorem denominator_strings {W : Type w} (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)
    (φ : Multiset (W × ℕ)) (s : ℂ) :
    initialDenominator q Z n (initialStrings φ) s = initialNumerator q Z n φ s := by
  unfold initialDenominator initialNumerator initialStrings
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons t φ ih =>
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, ih, Multiset.map_cons,
      Multiset.prod_cons, Multiset.map_map, Finset.prod_map_val]
    congr 1
    simp only [Function.comp_apply, initialBlock, initialString]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact exchange_spectrum (Z t.1) t.2 (fun a z => blockTerm q
      (z * (Real.sqrt q : ℂ) ^ (-(2 * (i : ℤ) + 1 - (n : ℤ) + a))) 1 s)

private theorem prod_eq {W : Type w} (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)
    {r : ℕ} (b : Fin r → W) (c : Fin r → ℤ) (d : Fin r → ℕ+)
    (σ : Fin (n*r) ≃ Fin n × Fin r) (s : ℂ) :
    (∏ k, ((Z (b (σ k).2)).map fun z => blockTerm q
      (z * (Real.sqrt q : ℂ) ^ (-((n : ℤ) - 1 - 2 * ((σ k).1 : ℕ) + c (σ k).2)))
        (d (σ k).2) s).prod) =
      initialDenominator q Z n (Finset.univ.val.map fun i => (b i, c i, (d i : ℕ))) s := by
  let f (t : Fin n × Fin r) := ((Z (b t.2)).map fun z => blockTerm q
    (z * (Real.sqrt q : ℂ) ^ (-((n : ℤ) - 1 - 2 * (t.1 : ℕ) + c t.2))) (d t.2) s).prod
  refine (Fintype.prod_equiv σ _ f (fun _ => rfl)).trans ?_
  rw [Fintype.prod_prod_type, Finset.prod_comm, initialDenominator, Multiset.map_map,
    Finset.prod_map_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact reverse_weight n (fun a => ((Z (b i)).map fun z =>
    blockTerm q (z * (Real.sqrt q : ℂ) ^ (-(a + c i))) (d i) s).prod)

end InitialCalculation

open InitialCalculation

theorem initialTensor_of_blocks (hT : TensorBlocksStatement.{u})
    (hB : BlockGammaStatement.{u,v}) : InitialTensorStatement.{u,v,w} := by
  intro p _ F E N M h W m φ χ τ ρ n hτ hρ hφ
  dsimp only
  suffices h : ∀ Δ, InitialFamilyShape F E χ ρ Δ → ∀ s : ℂ,
      monodromyFactor.{u,v} F E (tensorL φ χ) s =
        initialDenominator (residueCardinality F E)
          (fun b => weilSpectrum.{u,v} F E (tensorL τ (ρ b))) n Δ s by
    exact ⟨h, fun ψ hψ s => (h _ hψ s).trans (denominator_strings _ _ _ _ _)⟩
  intro Δ hΔ s
  obtain ⟨e₁,g₁,h₁⟩ := hφ
  obtain ⟨r,b,c,d,e₂,g₂,rfl,h₂⟩ := hΔ
  let σ : Fin (n*r) ≃ Fin n × Fin r := finProdFinEquiv.symm
  obtain ⟨e,g,hg⟩ := hT F E φ χ (fun _ : Fin n => τ) (fun i => ρ (b i))
    (fun i : Fin n => (n : ℤ) - 1 - 2 * (i : ℕ)) c d e₁ e₂ g₁ g₂ h₁ h₂ σ
  have htr (k : Fin (n*r)) (x : SL₂) :
      (tensorL τ (ρ (b (σ k).2))).val (1,x) = 1 := by
    change tensorGL (τ.val (1,x), (ρ (b (σ k).2)).val (1,x)) = 1
    rw [hτ, hρ]
    exact map_one tensorGL
  refine (hB F E (tensorL φ χ) (fun k => tensorL τ (ρ (b (σ k).2)))
    (fun k => (n : ℤ) - 1 - 2 * ((σ k).1 : ℕ) + c (σ k).2) (fun k => d (σ k).2)
    e g htr hg s).trans ?_
  exact prod_eq (residueCardinality F E) (fun i => weilSpectrum.{u,v} F E (tensorL τ (ρ i)))
    n b c d σ s

theorem initialTensor : InitialTensorStatement.{u,v,w} :=
  initialTensor_of_blocks tensorBlocks blockGamma

end Langlands.Endoscopy.CoTempered
