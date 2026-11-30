import Langlands.BushnellKutzko.LevelZeroIntertwiningTools
import Langlands.BushnellKutzko.MinimalSimpleStratumPolynomialProof
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

/-! # Intertwining spaces of an inflated cuspidal representation of `U(𝔅)` have dimension at
most one

Let `𝓛` be a lattice chain normalized by `E`, `U` the group of `E`-linear units of its order
and `φ : U → GL_f(k_E)^e` a layer reduction. For an irreducible cuspidal representation `σ₀`
of `GL_f(k_E)` and every `E`-linear automorphism `y`, the intertwining space
`I_y((σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ)` has dimension at most one.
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

local notation "kE" => ResidueField (subfieldIntegers F E)

/-- If `u ≡ 1` modulo the radical of the order of `g 𝓛`, then `g⁻¹ u g` lies in the first
unit subgroup of `𝓛`. -/
theorem conj_mem_unitFiltration_one (g u : (Module.End E V)ˣ)
    (h : ((u : Module.End E V) - 1).restrictScalars F ∈ (translate 𝓛 g).endFiltration 1) :
    g⁻¹ * u * g ∈ (𝓛.subfieldChain E hL).unitFiltration 1 := by
  have h1 := mem_endFiltration_subfieldChain 𝓛 hL ((mem_endFiltration_translate 𝓛 g _ 1).mp h)
  obtain ⟨k, hk, hkv⟩ := (𝓛.subfieldChain E hL).exists_mem_unitFiltration (n := 1) le_rfl
    (by exact_mod_cast h1)
  have hkg : k = g⁻¹ * u * g := by
    apply Units.ext
    rw [hkv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
    abel
  rw [← hkg]
  exact hk

/-- If `u` and `u⁻¹` preserve `g 𝓛`, then `g⁻¹ u g` is a unit of the order of `𝓛`. -/
theorem conj_mem_unitFiltration_zero (g u : (Module.End E V)ˣ)
    (h1 : (u : Module.End E V).restrictScalars F ∈ (translate 𝓛 g).endFiltration 0)
    (h2 : ((u⁻¹ : (Module.End E V)ˣ) : Module.End E V).restrictScalars F ∈
      (translate 𝓛 g).endFiltration 0) :
    g⁻¹ * u * g ∈ (𝓛.subfieldChain E hL).unitFiltration 0 := by
  rw [LatticeChain.mem_unitFiltration_zero]
  constructor
  · exact RelativeSplitting.mem_order_subfieldChain 𝓛 hL
      ((mem_endFiltration_translate 𝓛 g _ 0).mp h1)
  · have h3 : (g⁻¹ * u * g)⁻¹ = g⁻¹ * u⁻¹ * g := by group
    rw [h3]
    exact RelativeSplitting.mem_order_subfieldChain 𝓛 hL
      ((mem_endFiltration_translate 𝓛 g _ 0).mp h2)

variable {e f : ℕ}

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.5.5) with Schur's lemma, for the `E`-linear unit group.** For an irreducible
cuspidal representation `σ₀` of `GL_f(k_E)` and a layer reduction `φ` of the group `U` of
`E`-linear units of the order of `𝓛`, the intertwining space of `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` at every
`E`-linear automorphism `y` has dimension at most one. -/
theorem finrank_intertwiningSpace_le_one (he : e = (𝓛.subfieldChain E hL).period)
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀] [FiniteDimensional ℂ W₀]
    (σ₀ : Representation ℂ (GeneralLinear f kE) W₀) (hirr : σ₀.IsIrreducible)
    (hcusp : FiniteGeneralLinear.IsCuspidal σ₀) (y : (Module.End E V)ˣ) :
    Module.finrank ℂ (intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) y) ≤ 1 := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have := subfieldIntegers_isLocalHom F E
  have : Finite kE := IsLocalRing.ResidueField.finite_of_finite (R := 𝒪[F]) inferInstance
  let := Fintype.ofFinite kE
  have hzero_of : (∀ T : intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
      ((tensorPowerRepresentation σ₀ e).comp φ) y, T = 0) →
      Module.finrank ℂ (intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
        ((tensorPowerRepresentation σ₀ e).comp φ) y) ≤ 1 := by
    intro h
    have : Subsingleton (intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
        ((tensorPowerRepresentation σ₀ e).comp φ) y) := ⟨fun a c => (h a).trans (h c).symm⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  have hcard : ((Fintype.card (Matrix (Fin f) (Fin f) kE) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum (i : Fin e) (r : ℕ) (hr0 : 0 < r) (hrf : r < f) (g : GeneralLinear f kE) :
      ∑ Z : Matrix (Fin f) (Fin f) kE,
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
  rcases RelativeSplitting.dichotomy 𝓛 hL hπ he (translate 𝓛 y⁻¹)
      (translate_normalized 𝓛 hL y⁻¹) hφ with
    ⟨i, r, g, hr0, hrf, hZ⟩ | ⟨w₁, hw₁, hw₁', hν₁, hconst₁⟩
  · -- the image of every intertwiner is fixed by a unipotent radical
    apply hzero_of
    intro T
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
        A (T v)) (hsum i r hr0 hrf g)
      simp only [LinearMap.sum_apply, LinearMap.zero_apply] at h0
      rw [← h0]
      exact Finset.sum_congr rfl (fun Z _ => hfix Z v)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hs
    exact (smul_eq_zero.mp hs).resolve_left hcard
  · rcases RelativeSplitting.dichotomy 𝓛 hL hπ he (translate 𝓛 y)
        (translate_normalized 𝓛 hL y) hφ with
      ⟨i, r, g, hr0, hrf, hZ⟩ | ⟨w₂, hw₂, hw₂', hν₂, hconst₂⟩
    · -- every intertwiner kills the coinvariants of a unipotent radical
      apply hzero_of
      intro T
      choose u hu1 hu2 using hZ
      have hconj (Z : Matrix (Fin f) (Fin f) kE) :
          y⁻¹ * (u Z : (Module.End E V)ˣ) * y ∈ (𝓛.subfieldChain E hL).unitFiltration 1 :=
        conj_mem_unitFiltration_one 𝓛 hL y (u Z) (hu1 Z)
      have hfix (Z : Matrix (Fin f) (Fin f) kE) (v : PiTensorProduct ℂ fun _ : Fin e => W₀) :
          T (tensorPowerRepresentation σ₀ e
            (Pi.mulSingle i (g * LevelZero.cornerU r Z * g⁻¹)) v) = T v := by
        have hmem0 : y⁻¹ * (u Z : (Module.End E V)ˣ) * y ∈
            (𝓛.subfieldChain E hL).unitFiltration 0 :=
          (𝓛.subfieldChain E hL).unitFiltration_antitone (Nat.zero_le 1) (hconj Z)
        have hback : y * (y⁻¹ * (u Z : (Module.End E V)ˣ) * y) * y⁻¹ = u Z := by group
        let d : intertwiningDomain ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y :=
          ⟨y⁻¹ * (u Z : (Module.End E V)ˣ) * y, by
            rw [mem_intertwiningDomain, hback]
            exact ⟨(u Z).2, hmem0⟩⟩
        have hint : T (tensorPowerRepresentation σ₀ e (φ (intertwiningDomainConj _ _ y d)) v) =
            tensorPowerRepresentation σ₀ e (φ (intertwiningDomainIncl _ _ y d)) (T v) :=
          Representation.IntertwiningMap.isIntertwining _ _ T d v
        have h1 : intertwiningDomainConj _ _ y d = u Z := Subtype.ext hback
        have h2 : φ (intertwiningDomainIncl _ _ y d) = 1 :=
          layerReduction_eq_one 𝓛 hL hφ _ (by exact_mod_cast (hconj Z).2.2)
        rw [h1, h2, map_one, hu2 Z] at hint
        exact hint
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      change T v = 0
      have hs : ∑ _Z : Matrix (Fin f) (Fin f) kE, T v = 0 := by
        have h0 := congrArg (fun A : Module.End ℂ (PiTensorProduct ℂ fun _ : Fin e => W₀) =>
          T (A v)) (hsum i r hr0 hrf g)
        simp only [LinearMap.sum_apply, LinearMap.zero_apply, map_sum, map_zero] at h0
        rw [← h0]
        exact Finset.sum_congr rfl (fun Z _ => (hfix Z v).symm)
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hs
      exact (smul_eq_zero.mp hs).resolve_left hcard
    · -- both restrictions to the intertwining domain are irreducible
      have hsurj_incl : Function.Surjective
          (φ.comp (intertwiningDomainIncl ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y)) := by
        intro m
        obtain ⟨u, h1, h2, h3⟩ := RelativeSplitting.exists_layerReduction_eq 𝓛 hL hπ hw₁ he hν₁
          (translate 𝓛 y⁻¹) (translate_normalized 𝓛 hL y⁻¹) hw₁' hconst₁ hφ m
        have hc := conj_mem_unitFiltration_zero 𝓛 hL y⁻¹ u h1 h2
        rw [inv_inv] at hc
        refine ⟨⟨(u : (Module.End E V)ˣ), hc, u.2⟩, ?_⟩
        rw [MonoidHom.comp_apply]
        have h4 : intertwiningDomainIncl ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y ⟨(u : (Module.End E V)ˣ), hc, u.2⟩ = u :=
          Subtype.ext rfl
        rw [h4, h3]
      have hsurj_conj : Function.Surjective
          (φ.comp (intertwiningDomainConj ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y)) := by
        intro m
        obtain ⟨u, h1, h2, h3⟩ := RelativeSplitting.exists_layerReduction_eq 𝓛 hL hπ hw₂ he hν₂
          (translate 𝓛 y) (translate_normalized 𝓛 hL y) hw₂' hconst₂ hφ m
        have hc := conj_mem_unitFiltration_zero 𝓛 hL y u h1 h2
        have hback : y * (y⁻¹ * (u : (Module.End E V)ˣ) * y) * y⁻¹ = u := by group
        have hd : y⁻¹ * (u : (Module.End E V)ˣ) * y ∈
            intertwiningDomain ((𝓛.subfieldChain E hL).unitFiltration 0)
              ((𝓛.subfieldChain E hL).unitFiltration 0) y := by
          rw [mem_intertwiningDomain, hback]
          exact ⟨u.2, hc⟩
        refine ⟨⟨y⁻¹ * (u : (Module.End E V)ˣ) * y, hd⟩, ?_⟩
        rw [MonoidHom.comp_apply]
        have h4 : intertwiningDomainConj ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y
            ⟨y⁻¹ * (u : (Module.End E V)ˣ) * y, hd⟩ = u := Subtype.ext hback
        rw [h4, h3]
      have hirr' := isIrreducible_tensorPower σ₀ hirr e
      have h1 : Representation.IsIrreducible (((tensorPowerRepresentation σ₀ e).comp φ).comp
          (intertwiningDomainConj ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y)) := by
        rw [MonoidHom.comp_assoc]
        exact Induction.isIrreducible_comp_of_surjective (tensorPowerRepresentation σ₀ e) _
          hsurj_conj hirr'
      have h2 : Representation.IsIrreducible (((tensorPowerRepresentation σ₀ e).comp φ).comp
          (intertwiningDomainIncl ((𝓛.subfieldChain E hL).unitFiltration 0)
            ((𝓛.subfieldChain E hL).unitFiltration 0) y)) := by
        rw [MonoidHom.comp_assoc]
        exact Induction.isIrreducible_comp_of_surjective (tensorPowerRepresentation σ₀ e) _
          hsurj_incl hirr'
      exact finrank_intertwiningMap_le_one _ _

end Langlands.BushnellKutzko.LevelZeroIntertwining
