import Langlands.Covering.KazhdanPatterson.KPFixedCentreCrossSpan
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # One system of coefficients for all pairs of tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open scoped Classical

variable {I K G F X Y : Type}

/-- Choose a representative family without repetitions of the pair of
characters. Each pair of tests sees finitely many products and the same
coefficients work for all pairs of tests. -/
def HasKPCrossExpansion (p : G → ℂ) (q : F → ℂ) (x : X → G → ℂ) (y : Y → F → ℂ)
    (u : I → X) (v : I → Y) (Q : Set I) : Prop :=
  ∃ B ⊆ Q, Set.InjOn (fun i => (u i,v i)) B ∧ ∃ c : B → ℂ,
    ∀ g f, ∃ s : Finset B, (∀ i : B, i ∉ s → x (u i.val) g * y (v i.val) f = 0) ∧
      ∑ i ∈ s, c i * (x (u i.val) g * y (v i.val) f) = p g * q f

/-- A relation on the rows is supported on a finite sample. Hence it also
annihilates the target, which gives a functional on their span. -/
private theorem common_functional (r : K → I → ℂ) (t : K → ℂ)
    (hs : ∀ s : Finset K, (fun k : s => t k.val) ∈
      Submodule.span ℂ (Set.range fun i : I => fun k : s => r k.val i)) :
    ∃ φ : (I → ℂ) →ₗ[ℂ] ℂ, ∀ k, φ (r k) = t k := by
  let L := Finsupp.linearCombination ℂ r
  let P := Finsupp.linearCombination ℂ t
  have hker : LinearMap.ker L ≤ LinearMap.ker P := by
    intro z hz
    change L z = 0 at hz
    change P z = 0
    let ev : (↥z.support → ℂ) →ₗ[ℂ] ℂ := ∑ k : z.support, z k.val • LinearMap.proj k
    have app (u : K → ℂ) : ev (fun k => u k.val) = ∑ k ∈ z.support, z k • u k := by
      simp only [ev,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
      rw [← Finset.sum_attach z.support (fun k => z k • u k)]
      rfl
    have hk : Submodule.span ℂ (Set.range fun i : I => fun k : z.support => r k.val i) ≤
        LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ev (fun k => r k.val i) = 0
      rw [app (fun k => r k i)]
      simpa only [L,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
        Pi.zero_apply] using congrFun hz i
    exact (app t).symm.trans (LinearMap.mem_ker.mp (hk (hs _)))
  let ψ := ((LinearMap.ker L).liftQ P hker).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ,hφ⟩ := ψ.exists_extend
  have hfactor (z : K →₀ ℂ) : φ (L z) = P z := by
    have he := LinearMap.congr_fun hφ (L.quotKerEquivRange (Submodule.Quotient.mk z))
    change φ (L z) = (LinearMap.ker L).liftQ P hker
      (L.quotKerEquivRange.symm (L.quotKerEquivRange (Submodule.Quotient.mk z))) at he
    rw [LinearEquiv.symm_apply_apply] at he
    exact he
  refine ⟨φ,fun k => ?_⟩
  simpa only [L,P,Finsupp.linearCombination_single,one_smul] using hfactor (Finsupp.single k 1)

/-- Finiteness in each direction after fixing one test gives common
coefficients on the pairs of characters. -/
theorem HasKPCrossExpansion.of_span (p : G → ℂ) (q : F → ℂ) (x : X → G → ℂ) (y : Y → F → ℂ)
    (u : I → X) (v : I → Y) (Q : Set I)
    (hu : ∀ f, (u '' {i ∈ Q | y (v i) f ≠ 0}).Finite)
    (hv : ∀ g, (v '' {i ∈ Q | x (u i) g ≠ 0}).Finite)
    (h : ∀ (N : Type) [Fintype N] (g : N → G) (f : N → F),
      HasKPCrossSpan (fun k => p (g k)) (fun k => q (f k))
        (fun i k => x (u i) (g k)) (fun i k => y (v i) (f k)) Q) :
    HasKPCrossExpansion p q x y u v Q := by
  let a := fun i => (u i,v i)
  have ha : Set.SurjOn a Q (a '' Q) := Set.Subset.rfl
  obtain ⟨B,hB,hinj,him⟩ := ha.exists_subset_injOn_image_eq
  let r (k : G × F) (i : B) := x (u i.val) k.1 * y (v i.val) k.2
  let t (k : G × F) := p k.1 * q k.2
  have hs (s : Finset (G × F)) : (fun k : s => t k.val) ∈
      Submodule.span ℂ (Set.range fun i : B => fun k : s => r k.val i) := by
    apply Submodule.span_mono _ (h s (fun k => k.val.1) (fun k => k.val.2))
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := show a i ∈ a '' B by rw [him]; exact ⟨i,hi,rfl⟩
    refine ⟨⟨j,hj⟩,?_⟩
    have he' : u j = u i ∧ v j = v i := Prod.mk.inj he
    funext k
    simp only [r,he'.1,he'.2]
  obtain ⟨φ,hφ⟩ := common_functional r t hs
  refine ⟨B,hB,hinj,fun i => φ (Pi.single i 1),?_⟩
  intro g f
  have hfin : (Function.support (r (g,f))).Finite := by
    have hbi : Function.Injective (fun i : B => a i.val) :=
      fun i j he => Subtype.ext (hinj i.property j.property he)
    apply (((hu f).prod (hv g)).preimage hbi.injOn).subset
    intro i hi
    have hne : x (u i.val) g ≠ 0 ∧ y (v i.val) f ≠ 0 := mul_ne_zero_iff.mp hi
    exact ⟨⟨i.val,⟨hB i.property,hne.2⟩,rfl⟩,⟨i.val,⟨hB i.property,hne.1⟩,rfl⟩⟩
  let s := hfin.toFinset
  have hz (i : B) (hi : i ∉ s) : r (g,f) i = 0 :=
    Classical.byContradiction fun hn => hi (hfin.mem_toFinset.mpr hn)
  have he : ∑ i ∈ s, r (g,f) i • (Pi.single i (1 : ℂ) : B → ℂ) = r (g,f) := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji.symm]
    rw [hz i hi]
    exact Finset.sum_eq_zero fun j hj => by
      have hij : i ≠ j := fun h' => hi (h'.symm ▸ hj)
      simp [Pi.single_eq_of_ne hij]
  refine ⟨s,hz,?_⟩
  calc
    _ = φ (∑ i ∈ s, r (g,f) i • (Pi.single i (1 : ℂ) : B → ℂ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [he]; exact hφ (g,f)

end Langlands.KazhdanPatterson
