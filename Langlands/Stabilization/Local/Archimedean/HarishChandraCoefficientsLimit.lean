import Langlands.Stabilization.Local.Archimedean.HarishChandraLimitInvariance
import Langlands.Stabilization.Local.Archimedean.HarishChandraLimitConvergence

/-! # Decay of the coefficients of Harish-Chandra's map along a twisted torus

Mœglin–Waldspurger IX.1.5, Lemma (ii), derived from Harish-Chandra's lemma
(`HarishChandraMapStatement`): along a twisted torus `σⱼ = τⱼ ∘ σ` going to infinity in a positive
chamber, the coefficients `a_{k,l}(σⱼ, V)` with `k ≠ k₀` of an element `V` commuting with the
`σ`-fixed part of `𝔥` tend to zero. -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct Filter Topology Langlands.Algebra

namespace Langlands.Stabilization.Local.Archimedean

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

section Transport

variable (Q : Submodule ℂ L)

theorem tensMap_comp (D C : Module.End ℂ Q) :
    tensMap Q (D ∘ₗ C) = (tensMap Q D).comp (tensMap Q C) := by
  apply TensorAlgebra.hom_ext
  ext y
  simp

theorem symTensMap_comp (D C : Module.End ℂ Q) :
    symTensMap Q (D ∘ₗ C) = symTensMap Q D ∘ₗ symTensMap Q C := by
  ext t
  simp [tensMap_comp]

theorem map_symTensMap_comp {M : Type*} [AddCommGroup M] [Module ℂ M] (D C : Module.End ℂ Q)
    (s : symmetricTensors Q ⊗[ℂ] M) :
    TensorProduct.map (symTensMap Q (D ∘ₗ C)) LinearMap.id s =
      TensorProduct.map (symTensMap Q D) LinearMap.id
        (TensorProduct.map (symTensMap Q C) LinearMap.id s) := by
  rw [symTensMap_comp, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    LinearMap.id_comp]

theorem tensMap_zero :
    tensMap Q 0 = (Algebra.ofId ℂ (TensorAlgebra ℂ Q)).comp TensorAlgebra.algebraMapInv := by
  apply TensorAlgebra.hom_ext
  ext y
  simp [TensorAlgebra.algebraMapInv]

/-- For a basis `Y` of `Sym(Q)` with `Y_{k₀} = 1`, the image of `Tens(0) ⊗ 1` has no coefficient
on `Y_k ⊗ B_l` for `k ≠ k₀`. -/
theorem repr_map_symTensMap_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {ιY ιB : Type*}
    (Y : Module.Basis ιY ℂ (symmetricTensors Q)) (B : Module.Basis ιB ℂ M) {k₀ : ιY}
    (hY : ((Y k₀ : symmetricTensors Q) : TensorAlgebra ℂ Q) = 1)
    (s : symmetricTensors Q ⊗[ℂ] M) {k : ιY} (hk : k ≠ k₀) (l : ιB) :
    (Y.tensorProduct B).repr (TensorProduct.map (symTensMap Q 0) LinearMap.id s) (k, l) = 0 := by
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    have ht : symTensMap Q 0 t = TensorAlgebra.algebraMapInv (t : TensorAlgebra ℂ Q) • Y k₀ := by
      apply Subtype.ext
      rw [coe_symTensMap, tensMap_zero, Submodule.coe_smul, hY, AlgHom.comp_apply,
        Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    rw [TensorProduct.map_tmul, ht, LinearMap.id_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hk,
      smul_zero, smul_zero]
  | add s s' hs hs' => simp only [map_add, Finsupp.add_apply, hs, hs', add_zero]

end Transport

section Torus

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

omit [FiniteDimensional ℂ L] in
/-- Two linear endomorphisms of `𝔤` agreeing on every weight space agree. -/
theorem eq_of_forall_weightSpace (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {f g : L →ₗ[ℂ] L} (h : ∀ (χ : H → ℂ) (x : L), x ∈ weightSpace L χ → f x = g x) (x : L) :
    f x = g x := by
  have hx : x ∈ ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) := by
    rw [iSup_weightSpace_toSubmodule_eq_top hH]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx => exact h χ x hx
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

omit [FiniteDimensional ℂ L] in
/-- An automorphism acting on each weight space by a scalar fixes `𝔥` pointwise. -/
theorem weightExponential_apply_of_mem (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    {Z : H} {τ : L ≃ₗ⁅ℂ⁆ L} (hτ : IsWeightExponential H Z τ) {h : L} (hh : h ∈ H) : τ h = h := by
  have h0 : h ∈ weightSpace L (0 : H → ℂ) := by
    change h ∈ (weightSpace L (0 : H → ℂ) : Submodule ℂ L)
    rw [hH.weightSpace_zero]
    exact hh
  rw [hτ 0 h h0, Pi.zero_apply, Complex.exp_zero, one_smul]

omit [FiniteDimensional ℂ L] in
/-- An automorphism acting on each weight space by a scalar preserves `𝔮`. -/
theorem weightExponential_mem_rootSubmodule {Z : H} {τ : L ≃ₗ⁅ℂ⁆ L}
    (hτ : IsWeightExponential H Z τ) {x : L} (hx : x ∈ rootSubmodule H) :
    τ x ∈ rootSubmodule H := by
  suffices h : rootSubmodule H ≤ (rootSubmodule H).comap τ.toLieHom.toLinearMap from h hx
  show (⨆ (χ : H → ℂ) (_ : χ ≠ 0), (weightSpace L χ : Submodule ℂ L)) ≤ _
  refine iSup₂_le fun χ hχ y hy => ?_
  rw [Submodule.mem_comap]
  change τ y ∈ rootSubmodule H
  rw [hτ χ y hy]
  exact Submodule.smul_mem _ _ (mem_rootSubmodule_of_mem_weightSpace hχ hy)

/-- Torus elements commute with `σ` when their parameter is fixed by `σ`. -/
theorem weightExponential_comm (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H)
    (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H) {Z : H} (hZ : σ (Z : L) = Z)
    {τ : L ≃ₗ⁅ℂ⁆ L} (hτ : IsWeightExponential H Z τ) (x : L) : τ (σ x) = σ (τ x) := by
  refine eq_of_forall_weightSpace hH (f := τ.toLieHom.toLinearMap ∘ₗ σ.toLieHom.toLinearMap)
    (g := σ.toLieHom.toLinearMap ∘ₗ τ.toLieHom.toLinearMap) (fun χ y hy => ?_) x
  simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
    LieEquiv.coe_toLieHom]
  rw [hτ _ _ (map_mem_weightSpace σ hσ hy), transportChar_apply_of_fixed σ hσ χ hZ, hτ χ y hy,
    map_smul]

omit [FiniteDimensional ℂ L] in
/-- Two torus elements commute. -/
theorem weightExponential_comm_weightExponential
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) {Z Z' : H} {τ τ' : L ≃ₗ⁅ℂ⁆ L}
    (hτ : IsWeightExponential H Z τ) (hτ' : IsWeightExponential H Z' τ') (x : L) :
    τ (τ' x) = τ' (τ x) := by
  refine eq_of_forall_weightSpace hH (f := τ.toLieHom.toLinearMap ∘ₗ τ'.toLieHom.toLinearMap)
    (g := τ'.toLieHom.toLinearMap ∘ₗ τ.toLieHom.toLinearMap) (fun χ y hy => ?_) x
  simp only [LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
    LieEquiv.coe_toLieHom]
  rw [hτ' χ y hy, map_smul, hτ χ y hy, map_smul, hτ' χ y hy, smul_comm]

end Torus

/-- Mœglin–Waldspurger IX.1.5, Lemma (ii), from Harish-Chandra's lemma. -/
theorem harishChandraCoefficientsLimit_of_harishChandraMap
    (hHC : HarishChandraMapStatement.{v}) : HarishChandraCoefficientsLimitStatement.{v} := by
  intro L _ _ _ H hH σ hσ X₀ hX₀ X hX hgrow τ hτ hreg V hV ιY ιB Y B k₀ hY a ha k hk l
  classical
  set q := rootSubmodule H with hq
  obtain ⟨u, hu, huV⟩ := exists_polyFamily_preimage H q (span_rootSubmodule_union_eq_top hH) V
  set W := transportFamily H q u with hWdef
  have hW : W ∈ polyFamilies ℂ (Module.End ℂ q) _ := transportFamily_mem_polyFamilies H q hu
  -- the inverses of `σⱼ - 1` on `𝔮`
  have hpres : ∀ j, ∀ x ∈ q, (σ.trans (τ j)) x ∈ q := fun j => (hHC L H hH _ (hreg j)).1
  have hinj : ∀ j, Function.Injective
      (symmetricHarishChandraMap H (σ.trans (τ j)).toLieHom.toLinearMap) := fun j =>
    (hHC L H hH _ (hreg j)).2.2.1
  let A : ℕ → Module.End ℂ q := fun j =>
    ((σ.trans (τ j)).toLieHom.toLinearMap - LinearMap.id).restrict
      fun x hx => q.sub_mem (hpres j x hx) hx
  have hAapp : ∀ j (y : q), (A j y : L) = (σ.trans (τ j)) y - y := fun j y => rfl
  have hAinj : ∀ j, Function.Injective (A j) := fun j y y' hyy' =>
    Subtype.ext (eq_of_twist_sub_eq hH (hreg j) y.2 y'.2
      (by rw [← hAapp, ← hAapp, hyy']))
  let Ae : ℕ → q ≃ₗ[ℂ] q := fun j =>
    LinearEquiv.ofBijective (A j) ⟨hAinj j, LinearMap.injective_iff_surjective.mp (hAinj j)⟩
  let C : ℕ → Module.End ℂ q := fun j => (Ae j).symm.toLinearMap
  have hC : ∀ j (y : q), (σ.trans (τ j)) (C j y : L) - (C j y : L) = y := by
    intro j y
    rw [← hAapp]
    exact congrArg Subtype.val ((Ae j).apply_symm_apply y)
  -- the coefficients are coordinates of `W (C j)`
  have haW : ∀ j, a j (k, l) = (Y.tensorProduct B).repr (W (C j)) (k, l) := by
    intro j
    have hs : symmetricHarishChandraMap H (σ.trans (τ j)).toLieHom.toLinearMap (W (C j)) = V := by
      rw [hWdef, symmetricHarishChandraMap_transportFamily H _ u (C j) (hC j), huV]
    rw [eq_repr_of_isHarishChandraExpansion _ (hinj j) Y B hs (ha j)]
  -- the limit `C∞`
  obtain ⟨Cinf, hCinf, hρ⟩ := exists_weakLimit_twistInverse hH σ hσ X₀ hX₀ hX hgrow hτ hreg C hC
  have hWlim : WeakTendsto (fun j => W (C j)) atTop (W Cinf) := hCinf.polyFamilies hW
  -- the torus acts on `𝔮`
  let ρ : ℕ → Module.End ℂ q := fun j' =>
    (τ j').toLieHom.toLinearMap.restrict fun x hx => weightExponential_mem_rootSubmodule (hτ j') hx
  have hρapp : ∀ j' (y : q), (ρ j' y : L) = τ j' y := fun j' y => rfl
  -- invariance of `W (C j)` and of its limit
  have hinv : ∀ j' j, TensorProduct.map (symTensMap q (ρ j')) LinearMap.id (W (C j)) = W (C j) := by
    intro j' j
    have hστ : ∀ x, (τ j').toLieHom (((σ.trans (τ j)).toLieHom.toLinearMap) x) =
        ((σ.trans (τ j)).toLieHom.toLinearMap) ((τ j').toLieHom x) := by
      intro x
      simp only [LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, LieEquiv.trans_apply]
      rw [weightExponential_comm_weightExponential hH (hτ j') (hτ j),
        weightExponential_comm hH σ hσ (hX j') (hτ j')]
    exact map_symTensMap_transportFamily H _ (hinj j) (τ j').toLieHom hστ
      (fun h hh => weightExponential_apply_of_mem hH (hτ j') hh) (ρ j') (hρapp j')
      (envelopingMap_eq_self_of_commute hH (X j') (τ j') (hτ j') (hV (X j') (hX j'))) u huV
      (C j) (hC j)
  have hinvlim : ∀ j', TensorProduct.map (symTensMap q (ρ j')) LinearMap.id (W Cinf) = W Cinf := by
    intro j'
    have h1 := hWlim.map (TensorProduct.map (symTensMap q (ρ j')) LinearMap.id)
    simp only [hinv j'] at h1
    exact (hWlim.unique h1).symm
  -- letting the torus go to infinity
  have hWinf : W Cinf = TensorProduct.map (symTensMap q 0) LinearMap.id (u Cinf) := by
    have hconst : ∀ j', W Cinf =
        TensorProduct.map (symTensMap q (ρ j' ∘ₗ Cinf)) LinearMap.id (u Cinf) := by
      intro j'
      rw [map_symTensMap_comp, ← hinvlim j']
      rfl
    have h2 := (hρ ρ hρapp).polyFamilies (map_symTensMap_mem_polyFamilies H q (u Cinf))
    simp only [← hconst] at h2
    exact (weakTendsto_const (l := atTop) (W Cinf)).unique h2
  have hzero : (Y.tensorProduct B).repr (W Cinf) (k, l) = 0 := by
    rw [hWinf]
    exact repr_map_symTensMap_zero q Y B hY.1 (u Cinf) hk l
  have hcoord := hWlim ((Y.tensorProduct B).coord (k, l))
  simp only [Module.Basis.coord_apply, hzero] at hcoord
  simpa only [haW] using hcoord

end Langlands.Stabilization.Local.Archimedean
