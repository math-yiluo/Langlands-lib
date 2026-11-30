import Langlands.BushnellKutzko.LevelZeroIntertwiningDimension
import Langlands.BushnellKutzko.RelativeSplittingLifts

/-! # Normal form of the automorphisms intertwining an inflated cuspidal representation of
`U(𝔅)`

Let `𝓛` be a lattice chain normalized by `E`, of period `e` over `𝔬_E`, `U` the group of
`E`-linear units of its order, `φ : U → GL_f(k_E)^e` a layer reduction and `σ₀` a cuspidal
representation of `GL_f(k_E)`. An `E`-linear automorphism `y` intertwining
`(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` lies in `U m U`, where `m` permutes the blocks of a basis of lifts of the
layer bases and multiplies each block by a power of a uniformizer of `E`.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.LevelZeroIntertwining

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

omit [FiniteDimensional F E] in
/-- The index of `x` in `y⁻¹ 𝓛` is the index of `y x` in `𝓛`. -/
theorem index_translate_inv (y : (Module.End E V)ˣ) {x : V} (hx : x ≠ 0) :
    (translate 𝓛 y⁻¹).index hπ x = 𝓛.index hπ ((y : Module.End E V) x) := by
  have hyx : (y : Module.End E V) x ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (((y⁻¹ : (Module.End E V)ˣ) : Module.End E V)) h0
    rw [← Module.End.mul_apply, Units.inv_mul, map_zero] at h1
    exact h1
  refine (translate 𝓛 y⁻¹).index_eq_of_forall hπ hx fun t => ?_
  rw [mem_translate, inv_inv, 𝓛.mem_iff_le_index hπ hyx]

variable {e f : ℕ}

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.5.5), cuspidal elimination.** Let `e` be the period of `𝓛` over the integers of
`E` and `φ` the layer reduction of the `E`-linear units of the order in bases `b i` of the
layers `L_i / L_{i+1}`, `0 ≤ i < e`. If the `E`-linear automorphism `y` intertwines
`(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` for a cuspidal representation `σ₀` of `GL_f(k_E)`, there is an `E`-basis
`w` of `V` indexed by `Fin f × Fin e` that splits `𝓛` and `y⁻¹ 𝓛`, with `w (a, i)` of index
`i` in `𝓛`, and whose indices in `y⁻¹ 𝓛` are constant on every block `{w (a, i)}_a`. -/
theorem exists_constant_basis_of_intertwines (he : e = (𝓛.subfieldChain E hL).period)
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀]
    (σ₀ : Representation ℂ (GeneralLinear f kE) W₀)
    (hcusp : FiniteGeneralLinear.IsCuspidal σ₀) (y : (Module.End E V)ˣ)
    (hy : Intertwines ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) y) :
    ∃ w : Module.Basis (Fin f × Fin e) E V, RelativeSplitting.Splits E 𝓛 w ∧
      RelativeSplitting.Splits E (translate 𝓛 y⁻¹) w ∧
      (∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ)) ∧
      ∀ i a c, (translate 𝓛 y⁻¹).index hπ (w (c, i)) =
        (translate 𝓛 y⁻¹).index hπ (w (a, i)) := by
  classical
  have := subfieldIntegers_isLocalHom F E
  have : Finite kE := IsLocalRing.ResidueField.finite_of_finite (R := 𝒪[F]) inferInstance
  let := Fintype.ofFinite kE
  rcases RelativeSplitting.dichotomy 𝓛 hL hπ he (translate 𝓛 y⁻¹)
      (translate_normalized 𝓛 hL y⁻¹) hφ with
    ⟨i, r, g, hr0, hrf, hZ⟩ | h
  · exfalso
    obtain ⟨T, hT⟩ := hy
    apply hT
    have hcard : ((Fintype.card (Matrix (Fin f) (Fin f) kE) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ Z : Matrix (Fin f) (Fin f) kE,
        tensorPowerRepresentation σ₀ e (Pi.mulSingle i (g * LevelZero.cornerU r Z * g⁻¹)) =
          0 := by
      have h0 := LevelZero.sum_tensorPower_cornerU_eq_zero hcusp hr0 hrf (e := e) i
      have h1 : ∀ Z : Matrix (Fin f) (Fin f) kE,
          tensorPowerRepresentation σ₀ e (Pi.mulSingle i (g * LevelZero.cornerU r Z * g⁻¹)) =
            tensorPowerRepresentation σ₀ e (Pi.mulSingle i g) *
              tensorPowerRepresentation σ₀ e (Pi.mulSingle i (LevelZero.cornerU r Z)) *
              tensorPowerRepresentation σ₀ e (Pi.mulSingle i g⁻¹) := by
        intro Z
        rw [Pi.mulSingle_mul, Pi.mulSingle_mul, map_mul, map_mul]
      rw [Finset.sum_congr rfl (fun Z _ => h1 Z), ← Finset.sum_mul, ← Finset.mul_sum, h0,
        mul_zero, zero_mul]
    choose u hu1 hu2 using hZ
    have hconj (Z : Matrix (Fin f) (Fin f) kE) :
        y * (u Z : (Module.End E V)ˣ) * y⁻¹ ∈ (𝓛.subfieldChain E hL).unitFiltration 1 := by
      have h1 := conj_mem_unitFiltration_one 𝓛 hL y⁻¹ (u Z) (hu1 Z)
      rwa [inv_inv] at h1
    have hfix (Z : Matrix (Fin f) (Fin f) kE) (v : PiTensorProduct ℂ fun _ : Fin e => W₀) :
        T v = tensorPowerRepresentation σ₀ e
          (Pi.mulSingle i (g * LevelZero.cornerU r Z * g⁻¹)) (T v) := by
      have hmem0 : y * (u Z : (Module.End E V)ˣ) * y⁻¹ ∈
          (𝓛.subfieldChain E hL).unitFiltration 0 :=
        (𝓛.subfieldChain E hL).unitFiltration_antitone (Nat.zero_le 1) (hconj Z)
      let d : intertwiningDomain ((𝓛.subfieldChain E hL).unitFiltration 0)
          ((𝓛.subfieldChain E hL).unitFiltration 0) y := ⟨(u Z : (Module.End E V)ˣ), hmem0, (u Z).2⟩
      have hint : T (tensorPowerRepresentation σ₀ e (φ (intertwiningDomainConj _ _ y d)) v) =
          tensorPowerRepresentation σ₀ e (φ (intertwiningDomainIncl _ _ y d)) (T v) :=
        Representation.IntertwiningMap.isIntertwining _ _ T d v
      have h1 : φ (intertwiningDomainConj _ _ y d) = 1 :=
        layerReduction_eq_one 𝓛 hL hφ _ (by exact_mod_cast (hconj Z).2.2)
      have h2 : intertwiningDomainIncl _ _ y d = u Z := Subtype.ext rfl
      rw [h1, map_one, h2, hu2 Z] at hint
      exact hint
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change T v = 0
    have hs : ∑ _Z : Matrix (Fin f) (Fin f) kE, T v = 0 := by
      have h0 := congrArg (fun A : Module.End ℂ (PiTensorProduct ℂ fun _ : Fin e => W₀) =>
        A (T v)) hsum
      simp only [LinearMap.sum_apply, LinearMap.zero_apply] at h0
      rw [← h0]
      exact Finset.sum_congr rfl (fun Z _ => hfix Z v)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hs
    exact (smul_eq_zero.mp hs).resolve_left hcard
  · exact h

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.5.4) and (5.5.5): normal form.** Let `e` be the period of `𝓛` over the integers
of `E`, `φ` the layer reduction of the `E`-linear units of the order in bases `b i` of the
layers `L_i / L_{i+1}`, `0 ≤ i < e`, let `v i k ∈ L_i` lift `b i k` and let `ϖ` be a
uniformizer of `𝔬_E`. If the `E`-linear automorphism `y` intertwines `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` for
a cuspidal representation `σ₀` of `GL_f(k_E)`, then `y = g m g'` with `g, g'` `E`-linear units
of the order of `𝓛` and an `E`-linear automorphism `m` with `m (v i k) = ϖ ^ (a i) • v (τ i) k`
for a permutation `τ` of the blocks and integers `a i`. -/
theorem exists_normalForm (he : e = (𝓛.subfieldChain E hL).period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀]
    (σ₀ : Representation ℂ (GeneralLinear f kE) W₀)
    (hcusp : FiniteGeneralLinear.IsCuspidal σ₀)
    (v : Fin e → Fin f → V)
    (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ))
    (hvb : ∀ (i : Fin e) (k : Fin f),
      (𝓛.subfieldChain E hL).intervalMk _ _ (v i k) (hv i k) = b i k)
    {ϖ : 𝔬E} (hϖ : Irreducible ϖ) (y : (Module.End E V)ˣ)
    (hy : Intertwines ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) y) :
    ∃ (τ : Equiv.Perm (Fin e)) (a : Fin e → ℤ) (m g g' : (Module.End E V)ˣ),
      g ∈ (𝓛.subfieldChain E hL).unitFiltration 0 ∧
      g' ∈ (𝓛.subfieldChain E hL).unitFiltration 0 ∧ y = g * m * g' ∧
      ∀ (i : Fin e) (k : Fin f),
        (m : Module.End E V) (v i k) = (ϖ : E) ^ a i • v (τ i) k := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨w₁, hw₁, hw₁', hν₁, hconst⟩ :=
    exists_constant_basis_of_intertwines 𝓛 hL hπ he hφ σ₀ hcusp y hy
  have he0 : 0 < e := by
    rw [he]
    exact (𝓛.subfieldChain E hL).period_pos
  have hpos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he0
  have hper : ((𝓛.subfieldChain E hL).period : ℤ) = (e : ℤ) := by rw [he]
  have hϖ0 : (ϖ : E) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have : Nontrivial ((𝓛.subfieldChain E hL).Layer (((⟨0, he0⟩ : Fin e) : ℕ) : ℤ)) :=
    (𝓛.subfieldChain E hL).layer_nontrivial _
  obtain ⟨a₀⟩ : Nonempty (Fin f) := (b ⟨0, he0⟩).index_nonempty
  have hyne (x : V) (hx : x ≠ 0) : (y : Module.End E V) x ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (((y⁻¹ : (Module.End E V)ˣ) : Module.End E V)) h0
    rw [← Module.End.mul_apply, Units.inv_mul, map_zero] at h1
    exact h1
  -- the index of `y (w₁ (a, i))` depends only on the block
  let ψ : Fin e → ℤ := fun i => 𝓛.index hπ ((y : Module.End E V) (w₁ (a₀, i)))
  have hψ (c : Fin f) (i : Fin e) : 𝓛.index hπ ((y : Module.End E V) (w₁ (c, i))) = ψ i := by
    have h1 := hconst i a₀ c
    rw [index_translate_inv 𝓛 hπ y (w₁.ne_zero _),
      index_translate_inv 𝓛 hπ y (w₁.ne_zero _)] at h1
    exact h1
  let τ₀ : Fin e → Fin e := fun i => ⟨(ψ i % (e : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos (ψ i) hpos
    have h2 := Int.emod_nonneg (ψ i) hpos.ne'
    omega⟩
  have hτ₀ (i : Fin e) : ((τ₀ i : ℕ) : ℤ) = ψ i % (e : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  let a : Fin e → ℤ := fun i => ψ i / (e : ℤ)
  have hψa (i : Fin e) : ψ i = ((τ₀ i : ℕ) : ℤ) + (e : ℤ) * a i := by
    rw [hτ₀]
    exact (Int.emod_add_mul_ediv (ψ i) (e : ℤ)).symm
  -- the basis `w₃ (c, i) = ϖ ^ (-a i) • y (w₁ (c, i))`
  let yE : V ≃ₗ[E] V := LinearEquiv.ofLinearMap (y : Module.End E V)
    ((y⁻¹ : (Module.End E V)ˣ) : Module.End E V)
    (by rw [← Module.End.mul_eq_comp, Units.mul_inv]; rfl)
    (by rw [← Module.End.mul_eq_comp, Units.inv_mul]; rfl)
  let u₃ : Fin f × Fin e → Eˣ := fun j => subfieldIntegerUnit E hϖ.ne_zero ^ (-(a j.2))
  let w₃ := (w₁.map yE).unitsSMul u₃
  have hw₃f : (⇑w₃ : Fin f × Fin e → V) =
      fun j => ((u₃ j : Eˣ) : E) • (y : Module.End E V) (w₁ j) := by
    funext j
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]
    rfl
  have hu₃ (j : Fin f × Fin e) : ((u₃ j : Eˣ) : E) = (ϖ : E) ^ (-(a j.2)) := by
    simp only [u₃, Units.val_zpow_eq_zpow_val, subfieldIntegerUnit_val]
  have hw₂s : RelativeSplitting.Splits E 𝓛 (fun j => (y : Module.End E V) (w₁ j)) := by
    intro t c hc j
    have h1 : ∑ j, c j • (y : Module.End E V) (w₁ j) =
        (y : Module.End E V) (∑ j, c j • w₁ j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
    rw [h1] at hc
    have h2 : ∑ j, c j • w₁ j ∈ (translate 𝓛 y⁻¹).lattice t := by
      rw [mem_translate, inv_inv]
      exact hc
    have h3 := hw₁' t c h2 j
    rw [mem_translate, inv_inv, map_smul] at h3
    exact h3
  have hw₃s : RelativeSplitting.Splits E 𝓛 w₃ := by
    rw [hw₃f]
    exact RelativeSplitting.Splits.smul 𝓛 hw₂s _
  have hw₃ν (c : Fin f) (i : Fin e) : 𝓛.index hπ (w₃ (c, i)) = ((τ₀ i : ℕ) : ℤ) := by
    rw [congrFun hw₃f (c, i),
      RelativeSplitting.index_smul 𝓛 hL hπ (u₃ (c, i)).ne_zero (hyne _ (w₁.ne_zero _)), hψ,
      hu₃, RelativeSplitting.shift_zpow 𝓛 hL hϖ, hper, hψa]
    ring
  -- the block map `τ₀` is surjective, by counting in the layers
  have hsurj : Function.Surjective τ₀ := by
    intro j
    have hsep : ∀ p : Fin f × Fin e,
        (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w₃ p) - ((j : ℕ) : ℤ)) →
          𝓛.index hπ (w₃ p) = ((j : ℕ) : ℤ) := by
      rintro ⟨c, i⟩ hdvd
      rw [hw₃ν] at hdvd ⊢
      rw [hper] at hdvd
      have h1 : ((τ₀ i : ℕ) : ℤ) < (e : ℤ) := by exact_mod_cast (τ₀ i).2
      have h2 : ((j : ℕ) : ℤ) < (e : ℤ) := by exact_mod_cast j.2
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    have hcard := (Module.finrank_eq_card_basis
      (RelativeSplitting.layerBasis 𝓛 hL hπ hw₃s _ hsep)).symm.trans
      (Module.finrank_eq_card_basis (b j))
    have hne : Nonempty {p : Fin f × Fin e // 𝓛.index hπ (w₃ p) = ((j : ℕ) : ℤ)} := by
      rw [← Fintype.card_pos_iff, hcard, Fintype.card_fin]
      exact a₀.pos
    obtain ⟨⟨⟨c, i⟩, hp⟩⟩ := hne
    rw [hw₃ν] at hp
    exact ⟨i, Fin.ext (by exact_mod_cast hp)⟩
  let τp : Equiv.Perm (Fin e) :=
    Equiv.ofBijective τ₀ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hτp (i : Fin e) : τp i = τ₀ i := rfl
  -- the adapted basis `w₄ (c, τ i) = w₃ (c, i)`
  let w₄ := w₃.reindex (Equiv.prodCongr (Equiv.refl (Fin f)) τp)
  have hw₄ (c : Fin f) (j : Fin e) : w₄ (c, j) = w₃ (c, τp.symm j) := by
    rw [Module.Basis.reindex_apply]
    rfl
  have hw₄f : (⇑w₄ : Fin f × Fin e → V) =
      w₃ ∘ (Equiv.prodCongr (Equiv.refl (Fin f)) τp).symm := by
    funext p
    rw [Module.Basis.reindex_apply]
    rfl
  have hw₄s : RelativeSplitting.Splits E 𝓛 w₄ := by
    rw [hw₄f]
    exact RelativeSplitting.Splits.reindex 𝓛 hw₃s _
  have hw₄ν (c : Fin f) (j : Fin e) : 𝓛.index hπ (w₄ (c, j)) = ((j : ℕ) : ℤ) := by
    rw [hw₄, hw₃ν, ← hτp, Equiv.apply_symm_apply]
  obtain ⟨g₁, hg₁, hg₁w⟩ :=
    RelativeSplitting.exists_unit_of_lifts 𝓛 hL hπ hw₁ he hν₁ b v hv hvb
  obtain ⟨g₄, hg₄, hg₄w⟩ :=
    RelativeSplitting.exists_unit_of_lifts 𝓛 hL hπ hw₄s he hw₄ν b v hv hvb
  refine ⟨τp, a, g₄ * y * g₁⁻¹, g₄⁻¹, g₁,
    ((𝓛.subfieldChain E hL).unitFiltration 0).inv_mem hg₄, hg₁, by group, fun i k => ?_⟩
  have h1 : ((g₁⁻¹ : (Module.End E V)ˣ) : Module.End E V) (v i k) = w₁ (k, i) := by
    rw [← hg₁w k i, ← Module.End.mul_apply, Units.inv_mul]
    rfl
  have h2 : (y : Module.End E V) (w₁ (k, i)) = (ϖ : E) ^ a i • w₃ (k, i) := by
    rw [congrFun hw₃f (k, i), hu₃, smul_smul, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero,
      one_smul]
  have h3 : w₃ (k, i) = w₄ (k, τp i) := by
    rw [hw₄, Equiv.symm_apply_apply]
  rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2,
    map_smul, h3, hg₄w]

end Langlands.BushnellKutzko.LevelZeroIntertwining
