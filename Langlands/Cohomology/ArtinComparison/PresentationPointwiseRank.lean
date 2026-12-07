import Langlands.Cohomology.ArtinComparison.FreeModuleMatrices
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic

/-! # Pointwise rank of a presentation matrix of a free module -/

universe v₁ u₁

open CategoryTheory CategoryTheory.Limits SheafOfModules Matrix

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{0}}
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  {N : SheafOfModules.{0} S} {Y : Type*} (ev : (unit S ⟶ N) ≃+ (Y → ℂ))
  (val : End (unit S) → Y → ℂ)

include ev val in
/-- Evaluation of a composite `ιFree i ≫ freeMat Θ ≫ g` through a test module whose morphisms
from the unit are identified with functions on `Y`, on which endomorphisms of the unit act by
multiplication. -/
theorem ev_ιFree_freeMat_comp
    (hev : ∀ (e : End (unit S)) (s : unit S ⟶ N), ev (e.asHom ≫ s) = val e * ev s)
    {L I : Type} [Fintype L] (Θ : Matrix L I (End (unit S))) (g : free L ⟶ N) (i : I) :
    ev (ιFree i ≫ freeMat Θ ≫ g) = ∑ k, val (Θ k i) * ev (ιFree k ≫ g) := by
  rw [ιFree_freeMat_assoc, Preadditive.sum_comp, map_sum]
  simp only [Category.assoc, hev]

include ev val in
/-- **Pointwise rank of a presentation of a free module.** Let `N` be a sheaf of modules whose
morphisms from the unit are identified, additively, with all functions `Y → ℂ`, so that an
endomorphism `e` of the unit acts by multiplication with the function `val e`. If the cokernel
of the morphism with matrix `Φ : Matrix I K (End (unit S))` is free of rank `d`, then for every
`y : Y` the complex matrix `(val (Φ i k) y)` has rank `|I| - d`. -/
theorem rank_add_eq_card_of_freeIso
    (hev : ∀ (e : End (unit S)) (s : unit S ⟶ N), ev (e.asHom ≫ s) = val e * ev s)
    {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (Φ : Matrix I K (End (unit S)))
    {M : SheafOfModules.{0} S} (q : free I ⟶ M) (hq : freeMat Φ ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hq)) {d : ℕ} (b : free (Fin d) ≅ M) (y : Y) :
    (Matrix.of fun i k => val (Φ i k) y).rank + d = Fintype.card I := by
  classical
  set Ψ : Matrix (Fin d) I (End (unit S)) := freeMatOf (q ≫ b.inv) with hΨ
  have hΨmat : freeMat Ψ = q ≫ b.inv := freeMat_freeMatOf _
  -- the value function is determined by `ev` and is additive and multiplicative
  have hval : ∀ e, val e = ev (e.asHom ≫ ev.symm 1) := fun e => by
    rw [hev, AddEquiv.apply_symm_apply, mul_one]
  have hval_mul : ∀ e f, val (e * f) = val f * val e := fun e f => by
    rw [hval (e * f), End.mul_asHom, Category.assoc, hev, ← hval]
  have hval_sum : ∀ (s : Finset (Fin d ⊕ I)) (f : Fin d ⊕ I → End (unit S)),
      val (∑ x ∈ s, f x) = ∑ x ∈ s, val (f x) := fun s f => by
    rw [hval, End.sum_asHom, Preadditive.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun x _ => (hval (f x)).symm
  have hval_sum' : ∀ (f : I → End (unit S)), val (∑ x, f x) = ∑ x, val (f x) := fun f => by
    have := hval_sum (Finset.univ.map Function.Embedding.inr) (Sum.elim 0 f)
    simpa using this
  have hval_zero : val 0 = 0 := by
    rw [hval, End.zero_asHom, zero_comp, map_zero]
  -- the three categorical facts
  have hΨΦ : Ψ * Φ = 0 := by
    have h1 : freeMat (Ψ * Φ) = 0 := by
      rw [← freeMat_comp, hΨmat, ← Category.assoc, hq, zero_comp]
    rw [← freeMatOf_freeMat (Ψ * Φ), h1]
    ext k j : 2
    simp [freeMatOf]
  have hinj : ∀ g : free (Fin d) ⟶ N, freeMat Ψ ≫ g = 0 → g = 0 := fun g hg => by
    rw [hΨmat, Category.assoc] at hg
    have h2 : b.inv ≫ g = 0 :=
      Cofork.IsColimit.hom_ext hc (by rw [comp_zero]; exact hg)
    calc g = b.hom ≫ b.inv ≫ g := by rw [Iso.hom_inv_id_assoc]
      _ = 0 := by rw [h2, comp_zero]
  have hfac : ∀ g : free I ⟶ N, freeMat Φ ≫ g = 0 → ∃ g', g = freeMat Ψ ≫ g' := fun g hg => by
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc g hg
    exact ⟨b.hom ≫ l, by rw [hΨmat, Category.assoc, Iso.inv_hom_id_assoc]; exact hl.symm⟩
  -- pointwise matrices
  set My : Matrix I K ℂ := Matrix.of fun i k => val (Φ i k) y with hMy
  set Py : Matrix (Fin d) I ℂ := Matrix.of fun k i => val (Ψ k i) y with hPy
  have hPM : Py * My = 0 := by
    ext k j
    have h3 := congrArg (fun m : Matrix (Fin d) K (End (unit S)) => val (m k j) y) hΨΦ
    simp only [Matrix.mul_apply, Matrix.zero_apply, hval_sum', hval_zero, Finset.sum_apply,
      hval_mul, Pi.mul_apply, Pi.zero_apply] at h3
    simp only [Matrix.mul_apply, hMy, hPy, of_apply, Matrix.zero_apply]
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdelta : ∀ (f : Y → ℂ) (c : ℂ), f * Pi.single y c = Pi.single y (f y * c) := fun f c => by
    funext y'
    by_cases h : y' = y
    · subst h; simp
    · simp [h]
  have hsum_delta : ∀ {L : Type} [Fintype L] (f : L → Y → ℂ) (c : L → ℂ),
      ∑ l, f l * Pi.single y (c l) = Pi.single y (∑ l, f l y * c l) := fun f c => by
    simp only [hdelta]
    exact (map_sum (AddMonoidHom.single (fun _ : Y => ℂ) y) _ _).symm
  -- (a) the left kernel is contained in the row space of `Py`
  have hker_le : LinearMap.ker (Myᵀ.mulVecLin) ≤ LinearMap.range (Pyᵀ.mulVecLin) := by
    intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    let s : I → (unit S ⟶ N) := fun i => ev.symm (Pi.single y (v i))
    let g : free I ⟶ N := Cofan.IsColimit.desc (isColimitFreeCofan I) s
    have hg : ∀ i, ιFree i ≫ g = s i := fun i => Cofan.IsColimit.fac (isColimitFreeCofan I) s i
    have hg0 : freeMat Φ ≫ g = 0 := by
      refine free_hom_ext fun j => ?_
      apply ev.injective
      rw [ev_ιFree_freeMat_comp ev val hev, comp_zero, map_zero]
      simp only [hg, s, AddEquiv.apply_symm_apply]
      rw [hsum_delta]
      have := congrFun hv j
      simp only [mulVec, dotProduct, transpose_apply, hMy, of_apply, Pi.zero_apply] at this
      rw [this, Pi.single_zero]
    obtain ⟨g', hg'⟩ := hfac g hg0
    refine ⟨fun k => ev (ιFree k ≫ g') y, ?_⟩
    funext i
    rw [mulVecLin_apply]
    have h4 := congrFun (congrArg ev (hg i)) y
    rw [hg', ev_ιFree_freeMat_comp ev val hev] at h4
    simp only [s, AddEquiv.apply_symm_apply, Pi.single_eq_same, Finset.sum_apply,
      Pi.mul_apply] at h4
    rw [← h4]
    simp only [mulVec, dotProduct, transpose_apply, hPy, of_apply]
  -- (b) the rows of `Py` lie in the left kernel
  have hle_ker : LinearMap.range (Pyᵀ.mulVecLin) ≤ LinearMap.ker (Myᵀ.mulVecLin) := by
    rintro v ⟨c, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
      hPM, transpose_zero, zero_mulVec]
  -- (c) the rows of `Py` are linearly independent
  have hinjP : Function.Injective (Pyᵀ.mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc0
    rw [LinearMap.mem_ker, mulVecLin_apply] at hc0
    let t : Fin d → (unit S ⟶ N) := fun k => ev.symm (Pi.single y (c k))
    let g : free (Fin d) ⟶ N := Cofan.IsColimit.desc (isColimitFreeCofan (Fin d)) t
    have hg : ∀ k, ιFree k ≫ g = t k := fun k =>
      Cofan.IsColimit.fac (isColimitFreeCofan (Fin d)) t k
    have hg0 : freeMat Ψ ≫ g = 0 := by
      refine free_hom_ext fun i => ?_
      apply ev.injective
      rw [ev_ιFree_freeMat_comp ev val hev, comp_zero, map_zero]
      simp only [hg, t, AddEquiv.apply_symm_apply]
      rw [hsum_delta]
      have := congrFun hc0 i
      simp only [mulVec, dotProduct, transpose_apply, hPy, of_apply, Pi.zero_apply] at this
      rw [this, Pi.single_zero]
    have hgz := hinj g hg0
    rw [Submodule.mem_bot]
    funext k
    have h5 := congrFun (congrArg ev (hg k)) y
    rw [hgz, comp_zero, map_zero] at h5
    simp only [t, AddEquiv.apply_symm_apply, Pi.single_eq_same, Pi.zero_apply] at h5
    exact h5.symm
  -- conclusion by rank–nullity
  have hL : LinearMap.ker (Myᵀ.mulVecLin) = LinearMap.range (Pyᵀ.mulVecLin) :=
    le_antisymm hker_le hle_ker
  have hfin : Module.finrank ℂ (LinearMap.ker (Myᵀ.mulVecLin)) = d := by
    rw [hL, LinearMap.finrank_range_of_inj hinjP, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Myᵀ.mulVecLin)
  rw [hfin, Module.finrank_fintype_fun_eq_card] at hrn
  rw [← rank_transpose]
  exact hrn

end Langlands.Cohomology.ArtinComparison
