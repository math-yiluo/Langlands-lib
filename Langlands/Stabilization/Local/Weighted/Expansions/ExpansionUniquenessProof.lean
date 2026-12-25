import Langlands.Stabilization.Local.Weighted.Expansions.ExpansionUniqueness
import Langlands.Stabilization.Local.Weighted.Expansions.CoefficientLawsProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof
import Mathlib.Order.WellFoundedSet

/-! # Comparing all classes by induction on the lattice

The uniqueness argument of Mœglin–Waldspurger, vol. 1, II.3.2 (printed p. 280):
off-diagonal coefficients are fixed by the projection (i), and the diagonal one by
testing its scalar germs after the other terms of the expansion (ii) are removed. -/

open Classical Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w

/-- If two representatives `g`, `h` of `z + a` and `z + b` are both equivalent to the
same function `f`, then `a` and `b` are equivalent germs. No estimate on a
representative of `z` is needed. -/
private lemma isolate {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {d : Torus F I → ℝ} (hd : IsRadius d) {f g h : Torus F I → ℂ}
    (hg : Equivalent S d f g) (hh : Equivalent S d f h)
    {a b z : Germ (atOne F I) ℂ} (eg : germ F I g = z + a) (eh : germ F I h = z + b) :
    GermEquivalent S d a b := by
  have hs : Function.Surjective (germ F I) := fun x =>
    Germ.inductionOn x fun u => ⟨u, rfl⟩
  obtain ⟨k,rfl⟩ := hs z
  refine ⟨g - k, h - k, by rw [map_sub, eg]; abel, by rw [map_sub, eh]; abel, ?_⟩
  have he := hg.symm.add hd hh
  unfold Equivalent at he ⊢
  rw [show g - k - (h - k) = g + f - (f + h) by abel]
  exact he

/-- MW II.3.2, uniqueness of the coefficients on every lattice subsystem of a fixed
rank, by well-founded induction on the lattice. -/
theorem expansionUniqueness : ExpansionUniquenessStatement.{u,v,w} := by
  intro F _ _ _ _ _ I _ S hS d hd hB n D _ _ T _ _ r f z A C V Coeff expands x y hp hx hy J hJ
  have hw : (A : Set (Submodule ℤ (I → ℤ))).WellFoundedOn (· < ·) :=
    A.finite_toSet.wellFoundedOn
  refine hw.induction (P := fun L => ∀ K ∈ C L, x L K = y L K) hJ ?_
  intro L hL ih
  have lower (K) (hK : K ∈ C L) (hne : K ≠ L) : x L K = y L K := by
    obtain ⟨hK',hle⟩ := mem_classes_rootsIn.mp hK
    have hlt := lt_of_le_of_ne hle hne
    obtain ⟨h,px,py⟩ := hp L hL K hK hlt
    have eq := ih K (Finset.mem_insert_of_mem hK') hlt K
      (mem_classes_rootsIn.mpr ⟨hK',le_rfl⟩)
    rw [← px, ← py, eq]
  intro K hK
  by_cases e : K = L
  · subst K
    apply LinearMap.ext
    intro γ
    apply (testUniqueness F I S hS d hd hB S (Finset.Subset.refl S) n L D (T L) (r L)
      (x L L γ) (y L L γ)).mp
    intro t
    obtain ⟨g,hg,eg⟩ := hx L hL γ t
    obtain ⟨j,hj,ej⟩ := hy L hL γ t
    let u (ρ : Coeff) := fun K => (testCoefficient (V K) (r L) (ρ L K γ) t).val
    have he : ∑ K ∈ (C L).erase L, u x K = ∑ K ∈ (C L).erase L, u y K := by
      refine Finset.sum_congr rfl fun K hm => ?_
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hm
      simp only [u, lower K hmem hne]
    rw [← Finset.sum_erase_add _ (u x) hK, he, ← add_assoc] at eg
    rw [← Finset.sum_erase_add _ (u y) hK, ← add_assoc] at ej
    exact isolate hd hg hj eg ej
  · exact lower K hK e

end Langlands.Stabilization.Local.Weighted.Expansions
