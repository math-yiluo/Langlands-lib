import Langlands.Endoscopy.Classification.ResidualLeviOrbits

/-! # Joint expansion by finitely many detecting rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis
open scoped Classical
variable {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Detected

/-- Interpolate on a finite list of tests, with one set of nodes and coefficient
functions for every distribution detected by the rows. -/
theorem interpolate (O : I → Distribution X) {α : Type*} [Fintype α]
    (u : α → SchwartzBruhat X) :
    ∃ (n : ℕ) (i : Fin n → I) (v : Fin n → SchwartzBruhat X),
      ∀ θ, Detected O θ → ∀ k, θ (u k) = ∑ j, θ (v j) * O (i j) (u k) := by
  let w : I → α → ℂ := fun i k => O i (u k)
  obtain ⟨κ,i,_,hs,hi⟩ := exists_linearIndependent' ℂ w
  let V := Submodule.span ℂ (Set.range (w ∘ i))
  let b : Module.Basis κ ℂ V := Module.Basis.span hi
  have : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  choose L hL using fun j => (b.coord j).exists_extend
  let v : κ → SchwartzBruhat X := fun j => ∑ k, L j (Pi.basisFun ℂ α k) • u k
  have coeff (l : I) (j : κ) : O l (v j) = L j (w l) := by
    have h := congrArg (L j) ((Pi.basisFun ℂ α).sum_repr (w l))
    simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
    simp only [v, map_sum, map_smul, smul_eq_mul]
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans h
  have eval (l : I) (k : α) : O l (u k) = ∑ j, O l (v j) * O (i j) (u k) := by
    have hv : w l ∈ V := by
      unfold V
      rw [hs]
      exact Submodule.subset_span ⟨l,rfl⟩
    let z : V := ⟨w l,hv⟩
    have eq : ∑ j, b.repr z j • (w (i j)) = w l := by
      have e := congrArg Subtype.val (b.sum_repr z)
      have eb (j : κ) : (b j).val = w (i j) := Module.Basis.coe_span_apply hi j
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, eb] using e
    have e (j : κ) : O l (v j) = b.repr z j :=
      (coeff l j).trans (LinearMap.congr_fun (hL j) z)
    simp_rw [e]
    have h := congrFun eq.symm k
    rw [Finset.sum_apply] at h
    exact h
  let e := (Fintype.equivFin κ).symm
  refine ⟨_,i ∘ e,v ∘ e,fun θ hθ k => ?_⟩
  change θ (u k) = ∑ j, (fun j => θ (v j) * O (i j) (u k)) (e j)
  rw [Equiv.sum_comp e (fun j => θ (v j) * O (i j) (u k))]
  have h := hθ (u k - ∑ j, O (i j) (u k) • v j) (by
    intro l
    rw [map_sub, map_sum, eval l k, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm])
  rw [map_sub, map_sum, sub_eq_zero] at h
  exact h.trans (Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm])

variable [T2Space X] [T2Space Y] [T2Space Z]

private theorem expand (f : SchwartzBruhat (X × Y)) :
    ∃ (n : ℕ) (a : Fin n → SchwartzBruhat X) (b : Fin n → SchwartzBruhat Y),
      f = ∑ k, SchwartzBruhat.tensor (a k) (b k) := by
  obtain ⟨n,a,b,h⟩ := f.exists_tensor_expansion
  refine ⟨n,a,b,?_⟩
  ext ⟨x,y⟩
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact h x y

private theorem partial_sum {n m : ℕ} (a : Fin n → SchwartzBruhat X) (b : Fin n → SchwartzBruhat Y)
    (R : Fin m → Distribution X) (v : Fin m → SchwartzBruhat X) (θ : Distribution X)
    (h : ∀ k, θ (a k) = ∑ j, θ (v j) * R j (a k)) :
    Distribution.partialApplyFst θ (∑ k, SchwartzBruhat.tensor (a k) (b k)) =
      ∑ j, θ (v j) • Distribution.partialApplyFst (R j) (∑ k, SchwartzBruhat.tensor (a k) (b k)) := by
  simp only [map_sum, Distribution.partialApplyFst_tensor, h, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

end Detected

variable [T2Space X] [T2Space Y] [T2Space Z]

/-- Use the same GL tests and sample rows to contract two product tests,
even when their residual groups are different. -/
structure JointSlices (O : I → Distribution X) (f : SchwartzBruhat (X × Y))
    (g : SchwartzBruhat (X × Z)) where
  n : ℕ
  sample : Fin n → I
  gl : Fin n → SchwartzBruhat X
  left : ∀ θ, Detected O θ → Distribution.partialApplyFst θ f =
    ∑ j, θ (gl j) • Distribution.partialApplyFst (O (sample j)) f
  right : ∀ θ, Detected O θ → Distribution.partialApplyFst θ g =
    ∑ j, θ (gl j) • Distribution.partialApplyFst (O (sample j)) g

theorem JointSlices.nonempty (O : I → Distribution X) (f : SchwartzBruhat (X × Y))
    (g : SchwartzBruhat (X × Z)) : Nonempty (JointSlices O f g) := by
  obtain ⟨n,a,b,rfl⟩ := Detected.expand f
  obtain ⟨m,c,d,rfl⟩ := Detected.expand g
  obtain ⟨l,i,v,h⟩ := Detected.interpolate O (Sum.elim a c)
  exact ⟨⟨l,i,v,fun θ hθ => Detected.partial_sum a b (O ∘ i) v θ (fun k => h θ hθ (.inl k)),
    fun θ hθ => Detected.partial_sum c d (O ∘ i) v θ (fun k => h θ hθ (.inr k))⟩⟩

end Langlands.Endoscopy.Classification.PacketTable
