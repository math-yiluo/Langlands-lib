import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.Algebra.ReducedNormComparison
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Separable characteristic polynomials in splitting charts -/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace Langlands.CentralSimple

private theorem separable_charpoly_of_semisimple_commutant
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K)
    (hs : Module.End.IsSemisimple a.toLin')
    (hc : ∀ b c, Commute a b → Commute a c → Commute b c) :
    a.charpoly.Separable := by
  classical
  let V := Fin n → K
  let f : Module.End K V := a.toLin'
  let S : Set V := {v | ∃ μ : K, v ∈ f.eigenspace μ}
  have hspan : ⊤ ≤ Submodule.span K S := by
    rw [← hs.iSup_eigenspace_eq_top]
    exact iSup_le fun μ v hv => Submodule.subset_span ⟨μ, hv⟩
  let b := Module.Basis.ofSpan hspan
  let : Fintype _ := b.fintypeIndexOfRankLtAleph0
    (Module.rank_lt_aleph0 K V)
  have hb (i : _) : ∃ μ : K, f (b i) = μ • b i := by
    obtain ⟨μ, hμ⟩ := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp hμ⟩
  choose d hd using hb
  let e := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have he : e a = Matrix.diagonal d := by
    ext i j
    change (LinearMap.toMatrix b b f) i j = _
    rw [LinearMap.toMatrix_apply, hd j, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hdComm (p q : _) (hp : Commute (Matrix.diagonal d) p)
      (hq : Commute (Matrix.diagonal d) q) : Commute p q := by
    rw [← he] at hp hq
    have h₁ : Commute a (e.symm p) := by simpa using hp.map e.symm
    have h₂ : Commute a (e.symm q) := by simpa using hq.map e.symm
    simpa using (hc _ _ h₁ h₂).map e
  have hi : Function.Injective d := by
    intro i j hij
    by_contra hne
    have hsingle (r s : _) (h : d r = d s) :
        Commute (Matrix.diagonal d) (Matrix.single r s (1 : K)) := by
      apply Matrix.ext
      intro u v
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hpos : r = u ∧ s = v
      · rcases hpos with ⟨rfl, rfl⟩
        simpa using h
      · rw [Matrix.single_apply_of_ne r s (1 : K) u v hpos, mul_zero, zero_mul]
    have hh := (hdComm _ _ (hsingle i j hij) (hsingle j i hij.symm)).eq
    simp only [Matrix.single_mul_single_same, one_mul] at hh
    have hz := congrFun (congrFun hh i) i
    rw [Matrix.single_apply_same, Matrix.single_apply_of_ne j j (1 : K) i i
      (fun h => hne h.1.symm)] at hz
    exact one_ne_zero hz
  have hpoly : a.charpoly = (e a).charpoly :=
    (Matrix.charpoly_toLin' a).symm.trans (LinearMap.charpoly_toMatrix a.toLin' b).symm
  rw [hpoly, he, Matrix.charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr hi

/-- A separably annihilated element with commutative centralizer has separable
characteristic polynomial in any full matrix splitting chart. -/
theorem separable_charpoly_of_splittingChart
    {F E A : Type} [Field F] [Field E] [Algebra F E] [Ring A] [Algebra F A] {n : ℕ}
    (e : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A)
    (p : F[X]) (hp : p.Separable) (ha : aeval a p = 0)
    (hc : ∀ b c, Commute a b → Commute a c → Commute b c) :
    (e (1 ⊗ₜ[F] a)).charpoly.Separable := by
  let R := AlgebraicClosure E
  let aR : R ⊗[F] A := 1 ⊗ₜ[F] a
  let eR := ReducedNorm.extendSplittingChart e R
  have hm : eR aR = (e (1 ⊗ₜ[F] a)).map (algebraMap E R) := by
    rw [ReducedNorm.extendSplittingChart_apply, ReducedNorm.splittingMap_tmul, one_smul]
  rw [← Polynomial.separable_map (algebraMap E R), ← Matrix.charpoly_map, ← hm]
  have hsemi : Module.End.IsSemisimple (eR aR).toLin' := by
    let g : A →ₐ[F] Module.End R (Fin n → R) :=
      ((Matrix.toLinAlgEquiv'.toAlgHom.comp eR.toAlgHom).restrictScalars F).comp
        Algebra.TensorProduct.includeRight
    have hg : aeval (g a) p = 0 := by
      rw [aeval_algHom_apply, ha, map_zero]
    have hg' : aeval (R := R) (g a) (p.map (algebraMap F R)) = 0 := by
      rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq F R (Module.End R (Fin n → R))).symm p]
      exact hg
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.map.squarefree hg'
  apply separable_charpoly_of_semisimple_commutant _ hsemi
  intro b c hb hc'
  let C := Subalgebra.centralizer F ({a} : Set A)
  have hC (x : C) : Commute a x.val :=
    (Subalgebra.mem_centralizer_iff F).mp x.property a (Set.mem_singleton a)
  let ringC : CommRing C :=
    { (inferInstance : Ring C) with
      mul_comm := fun x y => Subtype.ext (hc x.val y.val (hC x) (hC y)).eq }
  let : CommRing C := ringC
  let h := baseChangeElementCentralizer (F := F) R a
  have hb' : eR.symm b ∈ Subalgebra.centralizer R ({aR} : Set (R ⊗[F] A)) := by
    simpa [Subalgebra.mem_centralizer_iff] using (hb.map eR.symm).eq
  have hc'' : eR.symm c ∈ Subalgebra.centralizer R ({aR} : Set (R ⊗[F] A)) := by
    simpa [Subalgebra.mem_centralizer_iff] using (hc'.map eR.symm).eq
  let b₀ : R ⊗[F] C := h.symm ⟨eR.symm b, hb'⟩
  let c₀ : R ⊗[F] C := h.symm ⟨eR.symm c, hc''⟩
  have hbc := (Commute.all b₀ c₀).map
    (eR.toAlgHom.comp ((Subalgebra.val _).comp h.toAlgHom))
  simpa [b₀, c₀, h] using hbc

end Langlands.CentralSimple
