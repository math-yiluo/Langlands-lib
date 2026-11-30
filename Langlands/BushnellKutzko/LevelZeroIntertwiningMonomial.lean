import Langlands.BushnellKutzko.LevelZeroIntertwiningNormalForm
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Monomial automorphisms intertwine the inflated tensor power

Let `𝓛` be a lattice chain normalized by `E`, of period `e` over `𝔬_E`, `U` the group of
`E`-linear units of its order, `φ : U → GL_f(k_E)^e` a layer reduction in bases `b i` of the
layers `L_i / L_{i+1}`, `0 ≤ i < e`, and `v i k ∈ L_i` lifts of the `b i k`. Let `m` be an
`E`-linear automorphism with `m (v i k) = ϖ ^ (a i) • v (τ i) k`, for a uniformizer `ϖ` of
`𝔬_E`, a permutation `τ` of the blocks and integers `a i`. Then `φ(m h m⁻¹) (τ i) = φ(h) i` for
every `h ∈ U ∩ m⁻¹ U m`, so that both reductions are defined. Therefore `m` intertwines
`(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` for every representation `σ₀` of `GL_f(k_E)` on a nonzero space: the
permutation of the tensor factors is a nonzero intertwiner. (The period `e` is positive, and the
`e`-th tensor power of the zero space is zero, so then no element intertwines.)
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators TensorProduct

namespace Langlands.BushnellKutzko.LevelZeroIntertwining

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

variable {e f : ℕ}

section Basis

variable {B : Module.Basis (Fin e × Fin f) E V} (hB : RelativeSplitting.Splits E 𝓛 B)
  (he : e = (𝓛.subfieldChain E hL).period)
  (hBν : ∀ (i : Fin e) (k : Fin f), 𝓛.index hπ (B (i, k)) = ((i : ℕ) : ℤ))

include hB hBν in
/-- Let `B` be an `E`-basis of `V` indexed by `Fin e × Fin f` that splits `𝓛`, with `B (i, k)`
of index `i`. For an `E`-linear unit `u` of the order of `𝓛` and a block `i`, the diagonal block
`i` of the matrix of `u` in `B` has integral entries. -/
theorem exists_integral_block (u : (Module.End E V)ˣ)
    (hu : u ∈ (𝓛.subfieldChain E hL).unitFiltration 0) (i : Fin e) :
    ∃ Y : Matrix (Fin f) (Fin f) 𝔬E, ∀ k l,
      B.repr ((u : Module.End E V) (B (i, l))) (i, k) = ((Y k l : 𝔬E) : E) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝔬E
  have hint (k l : Fin f) : ∃ x : 𝔬E,
      (x : E) = B.repr ((u : Module.End E V) (B (i, l))) (i, k) := by
    apply RelativeSplitting.exists_integer_of_shift_nonneg 𝓛 hL hϖ
    by_cases h0 : B.repr ((u : Module.End E V) (B (i, l))) (i, k) = 0
    · rw [h0]
      simp [StratumEquivalence.shift]
    · have hmem : (u : Module.End E V) (B (i, l)) ∈ 𝓛.lattice ((i : ℕ) : ℤ) :=
        (RelativeSplitting.unit_apply_mem_iff 𝓛 hL hu _ _).mpr
          ((𝓛.mem_iff_le_index hπ (B.ne_zero (i, l)) _).2 (hBν i l).ge)
      have h1 := (RelativeSplitting.smul_mem_iff 𝓛 hL hπ h0 (B.ne_zero (i, k)) _).mp
        (RelativeSplitting.repr_smul_mem 𝓛 hB hmem (i, k))
      rw [hBν] at h1
      omega
  choose Y hY using hint
  exact ⟨Matrix.of Y, fun k l => (hY k l).symm⟩

include hB he hBν in
/-- **Layer reduction in a basis of lifts.** Let `e` be the period of `𝓛` over the integers of
`E`, `B` an `E`-basis of `V` indexed by `Fin e × Fin f` that splits `𝓛`, with `B (i, k)` of
index `i`, and `φ` the layer reduction of the `E`-linear units of the order in bases `b i` of
the layers `L_i / L_{i+1}`. If the class of every `B (i, k)` is `b i k`, and `Y` is the
diagonal block `i` of the matrix in `B` of a unit `u` of the order, with entries in `𝔬_E`, then
the `i`-th component of `φ u` is the residue of `Y`. -/
theorem layerReduction_eq_residue
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    (hBb : ∀ (i : Fin e) (k : Fin f) (h : B (i, k) ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ)),
      (𝓛.subfieldChain E hL).intervalMk _ _ (B (i, k)) h = b i k)
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (u : (𝓛.subfieldChain E hL).unitFiltration 0) (i : Fin e)
    (Y : Matrix (Fin f) (Fin f) 𝔬E)
    (hY : ∀ k l, B.repr (((u : (Module.End E V)ˣ) : Module.End E V) (B (i, l))) (i, k) =
      ((Y k l : 𝔬E) : E)) :
    ((φ u i : GeneralLinear f kE) : Matrix (Fin f) (Fin f) kE) = Y.map (residue 𝔬E) := by
  classical
  let w : Module.Basis (Fin f × Fin e) E V := B.reindex (Equiv.prodComm (Fin e) (Fin f))
  have hwB (k : Fin f) (i : Fin e) : w (k, i) = B (i, k) := by
    rw [Module.Basis.reindex_apply]
    rfl
  have hwf : (⇑w : Fin f × Fin e → V) = B ∘ (Equiv.prodComm (Fin e) (Fin f)).symm := by
    funext p
    rw [Module.Basis.reindex_apply]
    rfl
  have hw : RelativeSplitting.Splits E 𝓛 w := by
    rw [hwf]
    exact RelativeSplitting.Splits.reindex 𝓛 hB _
  have hν : ∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ) := fun a i => by rw [hwB, hBν]
  have h := RelativeSplitting.layerReduction_mul_transition 𝓛 hL hπ hw he hν hφ u
    (LinearMap.toMatrix w w ((u : (Module.End E V)ˣ) : Module.End E V))
    (Matrix.toLin_toMatrix w w _).symm i Y (fun a c => by
      rw [LinearMap.toMatrix_apply, Module.Basis.repr_reindex_apply, hwB]
      exact hY a c)
  have hT : (RelativeSplitting.transition 𝓛 hL hπ hw he hν b i :
      Matrix (Fin f) (Fin f) kE) = 1 := by
    change (b i).toMatrix (RelativeSplitting.adaptedLayerBasis 𝓛 hL hπ hw he hν i) = 1
    have h1 : (⇑(RelativeSplitting.adaptedLayerBasis 𝓛 hL hπ hw he hν i) :
        Fin f → (𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)) = ⇑(b i) := by
      funext a
      rw [RelativeSplitting.adaptedLayerBasis_apply]
      have h2 := hBb i a ((𝓛.mem_iff_le_index hπ (B.ne_zero (i, a)) _).2 (hBν i a).ge)
      rw [← h2]
      congr 1
      exact hwB a i
    rw [h1]
    exact (b i).toMatrix_self
  rw [hT, mul_one, one_mul] at h
  exact h

end Basis

section Tensor

variable {H : Type*} [Group H] {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀]

/-- The permutation of the tensor factors by `τ` carries the action of `g'` to the action of
`g` when `g' (τ i) = g i`. -/
theorem reindex_comp_tensorPower (σ₀ : Representation ℂ H W₀) (τ : Equiv.Perm (Fin e))
    (g g' : Fin e → H) (hg : ∀ i, g' (τ i) = g i) :
    (PiTensorProduct.reindex ℂ (fun _ : Fin e => W₀) τ.symm).toLinearMap ∘ₗ
        tensorPowerRepresentation σ₀ e g' =
      tensorPowerRepresentation σ₀ e g ∘ₗ
        (PiTensorProduct.reindex ℂ (fun _ : Fin e => W₀) τ.symm).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change PiTensorProduct.reindex ℂ (fun _ : Fin e => W₀) τ.symm
      (PiTensorProduct.map (fun j => σ₀ (g' j)) (PiTensorProduct.tprod ℂ x)) =
    PiTensorProduct.map (fun j => σ₀ (g j))
      (PiTensorProduct.reindex ℂ (fun _ : Fin e => W₀) τ.symm (PiTensorProduct.tprod ℂ x))
  rw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod]
  congr 1
  funext i
  change σ₀ (g' (τ.symm.symm i)) (x (τ.symm.symm i)) = σ₀ (g i) (x (τ.symm.symm i))
  rw [Equiv.symm_symm, hg]

end Tensor

set_option maxHeartbeats 1600000 in
/-- **Monomial automorphisms intertwine.** Let `e` be the period of `𝓛` over the integers of
`E`, `φ` the layer reduction of the `E`-linear units of the order in bases `b i` of the layers
`L_i / L_{i+1}`, `0 ≤ i < e`, let `v i k ∈ L_i` lift `b i k`, let `ϖ` be a uniformizer of
`𝔬_E`, `τ` a permutation of `Fin e` and `a i` integers. An `E`-linear automorphism `m` with
`m (v i k) = ϖ ^ (a i) • v (τ i) k` intertwines `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ`, for every
representation `σ₀` of `GL_f(k_E)` on a nonzero space. -/
theorem intertwines_of_monomial (he : e = (𝓛.subfieldChain E hL).period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀] [Nontrivial W₀]
    (σ₀ : Representation ℂ (GeneralLinear f kE) W₀)
    (v : Fin e → Fin f → V)
    (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ))
    (hvb : ∀ (i : Fin e) (k : Fin f),
      (𝓛.subfieldChain E hL).intervalMk _ _ (v i k) (hv i k) = b i k)
    {ϖ : 𝔬E} (hϖ : Irreducible ϖ) (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ)
    (m : (Module.End E V)ˣ)
    (hm : ∀ (i : Fin e) (k : Fin f), (m : Module.End E V) (v i k) = (ϖ : E) ^ a i • v (τ i) k) :
    Intertwines ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) m := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨B, hBv, hB, hBν⟩ := RelativeSplitting.exists_basis_of_lifts 𝓛 hL hπ he b v hv hvb
  have hϖ0 : (ϖ : E) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hBb : ∀ (i : Fin e) (k : Fin f)
      (h : B (i, k) ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ)),
      (𝓛.subfieldChain E hL).intervalMk _ _ (B (i, k)) h = b i k := by
    intro i k
    rw [hBv i k]
    intro h
    exact hvb i k
  have hmB (i : Fin e) (k : Fin f) :
      (m : Module.End E V) (B (i, k)) = (ϖ : E) ^ a i • B (τ i, k) := by
    rw [hBv, hBv, hm]
  -- coordinates of `m x`
  have hcoord (i : Fin e) (k : Fin f) (x : V) :
      B.repr ((m : Module.End E V) x) (τ i, k) = (ϖ : E) ^ a i * B.repr x (i, k) := by
    have h1 : (B.coord (τ i, k)) ∘ₗ (m : Module.End E V) = (ϖ : E) ^ a i • B.coord (i, k) := by
      apply B.ext
      rintro ⟨i', k'⟩
      rw [LinearMap.comp_apply, hmB, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.coord_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul,
        smul_eq_mul]
      by_cases hik : (i', k') = (i, k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hik
        simp
      · have hne : ¬ (τ i', k') = (τ i, k) := by
          intro h2
          obtain ⟨h3, h4⟩ := Prod.mk.inj h2
          exact hik (Prod.ext (τ.injective h3) h4)
        simp [hik, hne]
    exact LinearMap.congr_fun h1 x
  have hinv (i : Fin e) (l : Fin f) :
      ((m⁻¹ : (Module.End E V)ˣ) : Module.End E V) (B (τ i, l)) =
        (ϖ : E) ^ (-(a i)) • B (i, l) := by
    have h1 : (m : Module.End E V) ((ϖ : E) ^ (-(a i)) • B (i, l)) = B (τ i, l) := by
      rw [map_smul, hmB, smul_smul, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_smul]
    rw [← h1, ← Module.End.mul_apply, Units.inv_mul]
    rfl
  have hblock (h : (Module.End E V)ˣ) (i : Fin e) (k l : Fin f) :
      B.repr (((m * h * m⁻¹ : (Module.End E V)ˣ) : Module.End E V) (B (τ i, l))) (τ i, k) =
        B.repr ((h : Module.End E V) (B (i, l))) (i, k) := by
    rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, hcoord, hinv,
      map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hϖ0,
      add_neg_cancel, zpow_zero, one_mul]
  -- the layer reductions of `h` and `m h m⁻¹`
  have hred (d : intertwiningDomain ((𝓛.subfieldChain E hL).unitFiltration 0)
      ((𝓛.subfieldChain E hL).unitFiltration 0) m) (i : Fin e) :
      φ (intertwiningDomainConj _ _ m d) (τ i) = φ (intertwiningDomainIncl _ _ m d) i := by
    obtain ⟨Y, hY⟩ := exists_integral_block 𝓛 hL hπ hB hBν (d : (Module.End E V)ˣ) d.2.2 i
    have h1 := layerReduction_eq_residue 𝓛 hL hπ hB he hBν hBb hφ
      (intertwiningDomainIncl _ _ m d) i Y hY
    have h2 := layerReduction_eq_residue 𝓛 hL hπ hB he hBν hBb hφ
      (intertwiningDomainConj _ _ m d) (τ i) Y (fun k l => by
        rw [← hY k l]
        exact hblock (d : (Module.End E V)ˣ) i k l)
    exact Units.ext (h2.trans h1.symm)
  let P := PiTensorProduct.reindex ℂ (fun _ : Fin e => W₀) τ.symm
  let T : intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) m :=
    ⟨P.toLinearMap, fun d => reindex_comp_tensorPower σ₀ τ
      (φ (intertwiningDomainIncl _ _ m d)) (φ (intertwiningDomainConj _ _ m d)) (hred d)⟩
  refine ⟨T, fun hT => ?_⟩
  have : Nontrivial (PiTensorProduct ℂ fun _ : Fin e => W₀) :=
    FiniteTensor.nontrivial_piTensorProduct fun _ => inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : PiTensorProduct ℂ fun _ : Fin e => W₀)
  have h1 : P x = 0 := by
    have h2 := congrArg (fun S : intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) m => S x) hT
    exact h2
  exact hx (P.map_eq_zero_iff.mp h1)

end Langlands.BushnellKutzko.LevelZeroIntertwining
