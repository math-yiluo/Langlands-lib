import Langlands.Endoscopy.LieKernel.WeilProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # Weil indices of orthogonal internal direct sums -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.Theta

universe u v

namespace Langlands.Endoscopy.LieKernel.WeilOrthogonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] in
/-- A summand of an orthogonal internal direct sum is nondegenerate. -/
theorem restrict_nondegenerate {ι : Type*} {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (hnd : B.Nondegenerate) (W : ι → Submodule F V) (hW : iSup W = ⊤)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) (i : ι) :
    (B.restrict (W i)).Nondegenerate := by
  have hsep : ∀ x : W i, (∀ y : W i, B x y = 0) → x = 0 := by
    intro x hx
    have hall : ∀ y : V, B x y = 0 := by
      intro y
      have hy : y ∈ iSup W := hW ▸ Submodule.mem_top
      refine Submodule.iSup_induction W (motive := fun y => B x y = 0) hy ?_ (map_zero _) ?_
      · intro j z hz
        by_cases hij : i = j
        · subst hij
          exact hx ⟨z, hz⟩
        · exact horth i j hij x x.property z hz
      · intro a b ha hb
        simp only [map_add, ha, hb, add_zero]
    exact Subtype.ext (hnd.1 x hall)
  refine ⟨fun x hx => hsep x hx, fun y hy => hsep y fun x => ?_⟩
  have h2 : B x y = 0 := hy x
  rw [← h2]
  exact hs.eq y x

/-- **The Weil index of an orthogonal internal direct sum** is the product of the Weil indices
of the summands. -/
theorem weilIndex_halfPhase_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (hnd : B.Nondegenerate) (W : ι → Submodule F V) (hW : DirectSum.IsInternal W)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, B x y = 0) :
    weilIndex (fun x => ψ.complex (B x x / 2)) =
      ∏ i, weilIndex (fun x : W i => ψ.complex (B x x / 2)) := by
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have hsi : ∀ i, (B.restrict (W i)).IsSymm := fun i => ⟨fun x y => hs.eq x y⟩
  have hndi := restrict_nondegenerate hs hnd W hW.submodule_iSup_eq_top horth
  choose b hb using fun i => LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (hsi i))
  have hb' : ∀ i k l, k ≠ l → B (b i k) (b i l) = 0 := fun i k l hkl =>
    LinearMap.isOrthoᵢ_def.mp (hb i) k l hkl
  let c := hW.collectedBasis b
  have hc : ∀ a a', a ≠ a' → B (c a) (c a') = 0 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hne
    rw [DirectSum.IsInternal.collectedBasis_coe]
    show B (b i k : V) (b j l : V) = 0
    by_cases hij : i = j
    · subst hij
      have hkl : k ≠ l := fun h => hne (by rw [h])
      exact hb' i k l hkl
    · exact horth i j hij _ (b i k).property _ (b j l).property
  let e := Fintype.equivFin (Σ i, Fin (Module.finrank F (W i)))
  let c' := c.reindex e
  have hc' : ∀ m n, m ≠ n → B (c' m) (c' n) = 0 := by
    intro m n hmn
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hc _ _ fun h => hmn (e.symm.injective h)
  rw [WeilProof.weilIndex_halfPhase_basis ψ hs hnd c' hc']
  have hi : ∀ i, weilIndex (fun x : W i => ψ.complex (B x x / 2)) =
      ∏ k, weilIndex (fun t : F => ψ.complex (B (b i k) (b i k) * t ^ 2 / 2)) := fun i =>
    WeilProof.weilIndex_halfPhase_basis ψ (hsi i) (hndi i) (b i) fun k l hkl => hb' i k l hkl
  simp_rw [hi]
  have hL : ∏ m, weilIndex (fun t : F => ψ.complex (B (c' m) (c' m) * t ^ 2 / 2)) =
      ∏ a, weilIndex (fun t : F => ψ.complex (B (c a) (c a) * t ^ 2 / 2)) := by
    simp only [c', Module.Basis.reindex_apply]
    exact e.symm.prod_comp (fun a => weilIndex (fun t : F => ψ.complex (B (c a) (c a) * t ^ 2 / 2)))
  rw [hL, Fintype.prod_sigma]
  simp only [c, DirectSum.IsInternal.collectedBasis_coe]

end Langlands.Endoscopy.LieKernel.WeilOrthogonal
