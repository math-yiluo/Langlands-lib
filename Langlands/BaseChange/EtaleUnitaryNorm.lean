import Langlands.BaseChange.QuadraticFactorNorm
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicAlgebraDeterminant

/-! # Norm-one units of an étale algebra with involution as norms from a cyclic extension

Let `F` be a characteristic-zero nonarchimedean local field and `A` a finite reduced
commutative `F`-algebra with an involution `τ` that preserves every maximal ideal and acts
nontrivially on each residue field through an abelian extension `E/F`. For a cyclic `F`-algebra
`L` from which the valuation-zero units of `F` are norms, every `γ ∈ Aˣ` with `γ · τ(γ) = 1` is
the product of the conjugates under `1 ⊗ σ` of a unit `u` of `A ⊗_F L` with
`u · (τ ⊗ 1)(u) = 1`. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange

universe u v w

section

variable {F : Type u} [Field F]

/-- The decomposition of `A ⊗_F L` along the residue fields of a reduced Artinian `A`. -/
def residueTensorEquiv (A : Type*) [CommRing A] [Algebra F A] [IsArtinianRing A] [IsReduced A]
    [Fintype (MaximalSpectrum A)] [DecidableEq (MaximalSpectrum A)]
    (L : Type*) [CommRing L] [Algebra F L] :
    A ⊗[F] L ≃ₐ[F] ∀ I : MaximalSpectrum A, (A ⧸ I.asIdeal) ⊗[F] L :=
  (Algebra.TensorProduct.congr ((IsArtinianRing.equivPi A).restrictScalars F)
    (AlgEquiv.refl : L ≃ₐ[F] L)).trans
    ((Algebra.TensorProduct.comm F _ L).trans
      ((Algebra.TensorProduct.piRight F F L (fun I : MaximalSpectrum A => A ⧸ I.asIdeal)).trans
        (AlgEquiv.piCongrRight fun I => Algebra.TensorProduct.comm F L (A ⧸ I.asIdeal))))

theorem residueTensorEquiv_tmul (A : Type*) [CommRing A] [Algebra F A] [IsArtinianRing A]
    [IsReduced A] [Fintype (MaximalSpectrum A)] [DecidableEq (MaximalSpectrum A)]
    (L : Type*) [CommRing L] [Algebra F L] (a : A) (l : L) :
    residueTensorEquiv (F := F) A L (a ⊗ₜ[F] l) =
      fun I : MaximalSpectrum A => (Ideal.Quotient.mk I.asIdeal a ⊗ₜ[F] l :
        (A ⧸ I.asIdeal) ⊗[F] L) := by
  funext I
  rfl

/-- The elements of `A ⊗_F L` fixed by `1 ⊗ σ` come from `A`, for a cyclic `F`-algebra `L`. -/
theorem tensorFactorAut_fixed_mem_range (A : Type*) [CommRing A] [Algebra F A]
    {L : Type*} [CommRing L] [Algebra F L] {σ : L ≃ₐ[F] L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (x : A ⊗[F] L) (hx : tensorFactorAut A σ x = x) :
    x ∈ (algebraMap A (A ⊗[F] L)).range := by
  let i := Algebra.linearMap F L
  let d : L →ₗ[F] L := σ.toLinearMap - LinearMap.id
  have he : Function.Exact i d := by
    intro y
    change σ y - y = 0 ↔ ∃ a, algebraMap F L a = y
    rw [sub_eq_zero]
    exact ⟨hσ.2.2.2.2 y, fun ⟨a, ha⟩ => by rw [← ha, σ.commutes]⟩
  have hd : d.lTensor A =
      ((tensorFactorAut A σ).restrictScalars F).toLinearMap - LinearMap.id := by
    apply TensorProduct.ext'
    intro b y
    simp [d]
  have hz : (d.lTensor A) x = 0 := by
    rw [hd]
    exact sub_eq_zero.mpr hx
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact A he x).mp hz
  let r := TensorProduct.rid F A
  have hr : i.lTensor A =
      (Algebra.linearMap A (A ⊗[F] L)).restrictScalars F ∘ₗ r.toLinearMap := by
    apply TensorProduct.ext'
    intro b a
    simp only [i, LinearMap.lTensor_tmul, Algebra.linearMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, r, TensorProduct.rid_tmul]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  exact ⟨r z, (DFunLike.congr_fun hr z).symm.trans hz⟩

/-- **Norm-one units of an étale algebra with involution are norms of norm-one units.** -/
theorem exists_unitary_norm_eq_of_etale
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {A : Type*} [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    (τ : A ≃ₐ[F] A) (hτ : ∀ x, τ (τ x) = x)
    (hmax : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I, τ x ∈ I)
    {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (ι : E →ₐ[F] A) (e₀ : E) (he₀ : IsUnit (τ (ι e₀) - ι e₀))
    (v : Additive Fˣ →+ ℤ)
    (hE : ∀ x : Fˣ, x ∈ (Units.map (Algebra.norm F : E →* F)).range ↔ Even (v (Additive.ofMul x)))
    {L : Type w} [CommRing L] [Algebra F L] {σ : L ≃ₐ[F] L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l)
    (hA : ∀ x : Fˣ, v (Additive.ofMul x) = 0 →
      x ∈ (Units.map (Algebra.norm F : L →* F)).range)
    (γ : Aˣ) (hγ : (γ : A) * τ γ = 1) :
    ∃ u : (A ⊗[F] L)ˣ,
      (u : A ⊗[F] L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L) u = 1 ∧
        ∏ k ∈ Finset.range l, (tensorFactorAut A σ ^ k) (u : A ⊗[F] L) =
          algebraMap A (A ⊗[F] L) γ := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  let : Algebra.FormallyEtale F L := hσ.formallyEtale
  -- the involution on each residue field
  have hI : ∀ I : MaximalSpectrum A, I.asIdeal = I.asIdeal.map (τ : A →+* A) := by
    intro I
    apply le_antisymm
    · intro x hx
      have h := Ideal.mem_map_of_mem (τ : A →+* A) (hmax I.asIdeal I.isMaximal x hx)
      change τ (τ x) ∈ _ at h
      rwa [hτ] at h
    · rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => hmax I.asIdeal I.isMaximal x hx
  let τI : ∀ I : MaximalSpectrum A, (A ⧸ I.asIdeal) ≃ₐ[F] (A ⧸ I.asIdeal) := fun I =>
    Ideal.quotientEquivAlg I.asIdeal I.asIdeal τ (hI I)
  have hτI : ∀ (I : MaximalSpectrum A) (a : A),
      τI I (Ideal.Quotient.mk I.asIdeal a) = Ideal.Quotient.mk I.asIdeal (τ a) := fun _ _ => rfl
  -- the factorwise solutions
  have key : ∀ I : MaximalSpectrum A, ∃ uI : ((A ⧸ I.asIdeal) ⊗[F] L)ˣ,
      (uI : (A ⧸ I.asIdeal) ⊗[F] L) *
          Algebra.TensorProduct.congr (τI I) (AlgEquiv.refl : L ≃ₐ[F] L) uI = 1 ∧
        ∏ k ∈ Finset.range l, (tensorFactorAut (A ⧸ I.asIdeal) σ ^ k) (uI : _) =
          algebraMap _ ((A ⧸ I.asIdeal) ⊗[F] L) (Ideal.Quotient.mk I.asIdeal (γ : A)) := by
    intro I
    let : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have : FiniteDimensional F (A ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ F I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have hτ' : ∀ x, τI I (τI I x) = x := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hτI, hτI, hτ]
    let ι' : E →ₐ[F] A ⧸ I.asIdeal := (Ideal.Quotient.mkₐ F I.asIdeal).comp ι
    have he₀' : τI I (ι' e₀) ≠ ι' e₀ := by
      intro h
      have hu := he₀.map (Ideal.Quotient.mk I.asIdeal)
      rw [map_sub] at hu
      change IsUnit (τI I (ι' e₀) - ι' e₀) at hu
      rw [h, sub_self] at hu
      exact not_isUnit_zero hu
    let γ' : (A ⧸ I.asIdeal)ˣ := Units.map (Ideal.Quotient.mk I.asIdeal).toMonoidHom γ
    have hγ' : (γ' : A ⧸ I.asIdeal) * τI I γ' = 1 := by
      change Ideal.Quotient.mk I.asIdeal (γ : A) * τI I (Ideal.Quotient.mk I.asIdeal (γ : A)) = 1
      rw [hτI, ← map_mul, hγ, map_one]
    obtain ⟨uI, h1, h2⟩ :=
      exists_unitary_norm_eq (F := F) (A ⧸ I.asIdeal) (τI I) hτ' ι' e₀ he₀' v hE hσ hA γ' hγ'
    refine ⟨uI, h1, ?_⟩
    rw [(hσ.scalarExtension (A ⧸ I.asIdeal)).prod_powers_eq_algebraMap_norm, h2]
    rfl
  choose uI huI1 huI2 using key
  let Φ := residueTensorEquiv (F := F) A L
  have hΦT : ∀ x : A ⊗[F] L,
      Φ (Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L) x) =
        fun I => Algebra.TensorProduct.congr (τI I) (AlgEquiv.refl : L ≃ₐ[F] L) (Φ x I) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      funext I
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        Φ, residueTensorEquiv_tmul]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      funext I
      simp only [Pi.add_apply, map_add]
  have hΦS : ∀ (k : ℕ) (x : A ⊗[F] L),
      Φ ((tensorFactorAut A σ ^ k) x) =
        fun I => (tensorFactorAut (A ⧸ I.asIdeal) σ ^ k) (Φ x I) := by
    intro k
    induction k with
    | zero =>
      intro x
      funext I
      rfl
    | succ k ih =>
      intro x
      have h1 : ∀ y : A ⊗[F] L, Φ (tensorFactorAut A σ y) =
          fun I => tensorFactorAut (A ⧸ I.asIdeal) σ (Φ y I) := by
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul a b =>
          funext I
          simp only [tensorFactorAut, Algebra.TensorProduct.congr_apply,
            Algebra.TensorProduct.map_tmul, Φ, residueTensorEquiv_tmul]
          rfl
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy, map_add]
          funext I
          simp only [Pi.add_apply, map_add]
      rw [pow_succ, AlgEquiv.mul_apply, ih, h1]
      funext I
      rw [pow_succ, AlgEquiv.mul_apply]
  let u : (A ⊗[F] L)ˣ := Units.map Φ.symm.toMonoidHom (MulEquiv.piUnits.symm uI)
  have hΦu : Φ (u : A ⊗[F] L) = fun I => (uI I : (A ⧸ I.asIdeal) ⊗[F] L) := by
    change Φ (Φ.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨u, ?_, ?_⟩
  · apply Φ.injective
    rw [map_mul, hΦT, hΦu, map_one]
    funext I
    exact huI1 I
  · apply Φ.injective
    rw [map_prod]
    simp only [hΦS, hΦu]
    funext I
    rw [Finset.prod_apply, huI2 I, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply]
    simp only [Φ, residueTensorEquiv_tmul]
    rfl

/-- **Solving `x · (τ ⊗ 1)(x) = 1 ⊗ c` with prescribed norm.** Let `γ ∈ A` with
`γ · τ(γ) = ν ∈ Fˣ`. If some unit `x₁` of `A ⊗_F L` has `x₁ · (τ ⊗ 1)(x₁) = 1 ⊗ c` with
`N_{L/F}(c) = ν`, then some unit `x` has `x · (τ ⊗ 1)(x) = 1 ⊗ c` and the product of its
conjugates under `1 ⊗ σ` equal to `γ`. -/
theorem exists_mul_eq_tmul_of_etale
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {A : Type*} [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    (τ : A ≃ₐ[F] A) (hτ : ∀ x, τ (τ x) = x)
    (hmax : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I, τ x ∈ I)
    {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    (ι : E →ₐ[F] A) (e₀ : E) (he₀ : IsUnit (τ (ι e₀) - ι e₀))
    (v : Additive Fˣ →+ ℤ)
    (hE : ∀ x : Fˣ, x ∈ (Units.map (Algebra.norm F : E →* F)).range ↔ Even (v (Additive.ofMul x)))
    {L : Type w} [CommRing L] [Algebra F L] {σ : L ≃ₐ[F] L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l)
    (hA : ∀ x : Fˣ, v (Additive.ofMul x) = 0 →
      x ∈ (Units.map (Algebra.norm F : L →* F)).range)
    (γ : A) (ν : Fˣ) (hγ : γ * τ γ = algebraMap F A ν)
    (x₁ : (A ⊗[F] L)ˣ) (c : Lˣ)
    (hx₁ : (x₁ : A ⊗[F] L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L) x₁ =
      1 ⊗ₜ[F] (c : L))
    (hc : Algebra.norm F (c : L) = ν) :
    ∃ x : (A ⊗[F] L)ˣ,
      (x : A ⊗[F] L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L) x =
          1 ⊗ₜ[F] (c : L) ∧
        ∏ k ∈ Finset.range l, (tensorFactorAut A σ ^ k) (x : A ⊗[F] L) =
          algebraMap A (A ⊗[F] L) γ := by
  classical
  let T := Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L)
  let S := tensorFactorAut A σ
  have : Module.Finite F L := hσ.1
  have : Nontrivial L := Module.finrank_pos_iff.mp (hσ.2.1.symm ▸ hσ.pos)
  have hTS : ∀ (k : ℕ) (y : A ⊗[F] L), T ((S ^ k) y) = (S ^ k) (T y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      induction (S ^ k) y using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add y z hy hz => simp only [map_add, hy, hz]
  have hTa : ∀ a : A, T (algebraMap A (A ⊗[F] L) a) = algebraMap A (A ⊗[F] L) (τ a) := by
    intro a
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
    change τ a ⊗ₜ[F] (1 : L) = _
    rfl
  have hSp : ∀ (k : ℕ) (b : A) (y : L), (S ^ k) (b ⊗ₜ[F] y) = b ⊗ₜ[F] (σ ^ k) y := by
    intro k
    induction k with
    | zero => intro b y; rfl
    | succ k ih =>
      intro b y
      rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply]
      rfl
  have hS1 : ∀ (k : ℕ) (y : L), (S ^ k) (1 ⊗ₜ[F] y) = 1 ⊗ₜ[F] (σ ^ k) y := fun k y => hSp k 1 y
  have hinj : Function.Injective (algebraMap A (A ⊗[F] L)) := by
    have h := Algebra.TensorProduct.includeLeft_injective (R := F) (A := A) (B := L) (S := A)
      (algebraMap F L).injective
    intro a b hab
    apply h
    simpa only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] using hab
  -- the norm of `x₁` comes from `A`
  set a := ∏ k ∈ Finset.range l, (S ^ k) (x₁ : A ⊗[F] L) with ha_def
  have hfix : S a = a := by
    obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := hσ.pos; omega⟩
    have hSl : (S ^ l) (x₁ : A ⊗[F] L) = x₁ := by
      have hp : S ^ l = 1 := by
        apply AlgEquiv.ext
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul b y =>
          change (S ^ l) (b ⊗ₜ[F] y) = b ⊗ₜ[F] y
          rw [hSp, hσ.pow_eq_one, AlgEquiv.one_apply]
        | add y z hy hz => simp only [map_add, hy, hz]
      rw [hp, AlgEquiv.one_apply]
    rw [ha_def, map_prod]
    have hshift : ∀ k, S ((S ^ k) (x₁ : A ⊗[F] L)) = (S ^ (k + 1)) (x₁ : A ⊗[F] L) := by
      intro k
      rw [pow_succ', AlgEquiv.mul_apply]
    simp only [hshift]
    rw [hm, Finset.prod_range_succ, Finset.prod_range_succ' (fun k => (S ^ k) (x₁ : A ⊗[F] L))]
    rw [← hm, hSl, pow_zero, AlgEquiv.one_apply]
  obtain ⟨a₁, ha₁⟩ := tensorFactorAut_fixed_mem_range A hσ a hfix
  have hnorm : a₁ * τ a₁ = algebraMap F A ν := by
    apply hinj
    rw [map_mul, ha₁, ← hTa, ha₁, ha_def, map_prod]
    simp only [hTS]
    rw [← Finset.prod_mul_distrib]
    simp only [← map_mul]
    change ∏ k ∈ Finset.range l, (S ^ k) ((x₁ : A ⊗[F] L) * T x₁) = _
    rw [hx₁]
    simp only [hS1]
    change ∏ k ∈ Finset.range l,
      (Algebra.TensorProduct.includeRight : L →ₐ[F] A ⊗[F] L) ((σ ^ k) (c : L)) = _
    rw [← map_prod (Algebra.TensorProduct.includeRight : L →ₐ[F] A ⊗[F] L),
      hσ.prod_powers_eq_algebraMap_norm, hc, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  -- units
  have hνu : IsUnit (algebraMap F A ν) := (Units.map (algebraMap F A).toMonoidHom ν).isUnit
  have hγu : IsUnit γ := isUnit_of_mul_isUnit_left (hγ ▸ hνu)
  have ha₁u : IsUnit a₁ := isUnit_of_mul_isUnit_left (hnorm ▸ hνu)
  let γ' : Aˣ := hγu.unit * ha₁u.unit⁻¹
  have h1 : (γ' : A) * a₁ = γ := by
    change ((hγu.unit * ha₁u.unit⁻¹ : Aˣ) : A) * (ha₁u.unit : A) = γ
    rw [← Units.val_mul, inv_mul_cancel_right]
    rfl
  have hγ' : (γ' : A) * τ γ' = 1 := by
    have h2 : (γ' : A) * τ γ' * algebraMap F A ν = algebraMap F A ν := by
      conv_lhs => rw [← hnorm]
      rw [mul_mul_mul_comm, h1, ← map_mul, h1, hγ]
    exact (hνu.mul_eq_right).mp h2
  obtain ⟨u, hu1, hu2⟩ :=
    exists_unitary_norm_eq_of_etale τ hτ hmax ι e₀ he₀ v hE hσ hA γ' hγ'
  refine ⟨x₁ * u, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, mul_mul_mul_comm, hx₁, hu1, mul_one]
  · rw [Units.val_mul]
    simp only [map_mul]
    rw [Finset.prod_mul_distrib, hu2]
    change a * _ = _
    rw [← ha₁, ← map_mul, mul_comm, h1]

end

end Langlands.BaseChange
