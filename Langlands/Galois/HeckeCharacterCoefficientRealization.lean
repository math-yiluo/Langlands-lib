import Langlands.Galois.LambdaAdicNormPullback
import Langlands.Galois.LambdaAdicHeckeRigidity
import Langlands.Galois.CoefficientIdentification
import Langlands.Galois.AlgebraicHeckeLambdaAdicRealizationProof
import Langlands.Galois.AbsoluteGeometricFrobeniusDensityProof
import Langlands.Automorphic.Unramified.InductionBaseChangeHeckeFamily

/-!
# Realizations of Hecke characters with coefficients in a topological field

A continuous character `ρ` of `Gal(K̄/K)` with values in a field `C` *realizes* a Hecke
character `χ` of `K` through a ring homomorphism `j : ℂ → C`
(`IsCoefficientRealization`) if at almost every finite place `v` both `χ` and `ρ` are
unramified at `v` and `ρ` sends every geometric Frobenius lift at `v` to the image under `j`
of the value of `χ_v` at a uniformizer.

A member of a compatible `λ`-adic realization, composed with a continuous embedding of
`L_λ` into `C` compatible with `j`, is such a realization (`of_lambdaAdic`), and so is its
composite with the restriction to a finite extension, for the norm pullback
(`of_lambdaAdic_normComp`). For `C = ℚ̄_ℓ` and an identification `ℂ ≅ ℚ̄_ℓ` every algebraic
Hecke character of a totally complex field has such realizations
(`exists_coefficientRealization`), and a Hecke character of finite order is algebraic
(`Harris.isAlgebraic_of_hasFiniteOrder`).

By the density of the conjugates of Frobenius lifts (Chebotarev), a continuous character
realizing the trivial Hecke character into a Hausdorff field is trivial
(`IsCoefficientRealization.eq_one`). Conversely, a Hecke character realized by the trivial
character through an injective `j` is trivial (`IsCoefficientRealization.heckeCharacter_eq_one`):
its values at the uniformizers outside a finite set are `1`, and a continuous character of the
idele classes is determined by these values (`ideleClass_hom_ext_of_uniformizers_t2`, module
`Langlands.Galois.LambdaAdicHeckeRigidity`, where the principal ideles together with the local
multiplicative groups at the places outside that set generate a dense subgroup of the ideles).
-/

noncomputable section

set_option autoImplicit false

universe u uL

namespace Langlands.Global.Harris

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A Hecke character of finite order of a totally complex field is algebraic, with
infinity type zero: its archimedean component has finite order, and every archimedean idele
of a totally complex field is a power of any given positive exponent. -/
theorem isAlgebraic_of_hasFiniteOrder [IsTotallyComplex K] {χ : HeckeCharacter K}
    (hχ : χ.HasFiniteOrder) : IsAlgebraic χ := by
  obtain ⟨m, hm, hχm⟩ := hχ
  refine ⟨0, ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  -- an `m`-th root of `x` at every complex place
  have hroot : ∀ w : InfinitePlace K, ∃ z : w.Completion, z ≠ 0 ∧ z ^ m = x.val w := by
    intro w
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex w)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (e (x.val w)) hm
    refine ⟨e.symm c, ?_, ?_⟩
    · intro h0
      have hx0 : x.val w ≠ 0 := by
        intro hx
        have hu := x.mul_inv
        have := congrFun hu w
        change x.val w * x.inv w = 1 at this
        rw [hx, zero_mul] at this
        exact zero_ne_one this
      have hc0 : c = 0 := by
        have := congrArg e h0
        simpa using this
      rw [hc0, zero_pow hm.ne'] at hc
      exact hx0 (e.injective (by rw [← hc, map_zero]))
    · apply e.injective
      rw [map_pow, RingEquiv.apply_symm_apply, hc]
  choose z hz0 hz using hroot
  let y : (InfiniteAdeles K)ˣ :=
    { val := fun w => z w
      inv := fun w => (z w)⁻¹
      val_inv := funext fun w => mul_inv_cancel₀ (hz0 w)
      inv_val := funext fun w => inv_mul_cancel₀ (hz0 w) }
  have hy : y ^ m = x := by
    apply Units.ext
    funext w
    change (y.val ^ m) w = x.val w
    rw [Pi.pow_apply]
    exact hz w
  have hpow : χ.atInfinity y ^ m = 1 := by
    have h := congrArg (fun η : HeckeCharacter K => η (infiniteIdelesInclusion K y |>
      ideleClassMap K)) hχm
    simp only [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.one_toFun] at h
    exact h
  have h1 : χ.atInfinity x = 1 := by
    rw [← hy, map_pow, hpow]
  rw [h1]
  apply Units.ext
  simp [InfinityType.toCharacter_apply]

end Langlands.Global.Harris

namespace Langlands.GaloisRepresentation

open Langlands.Global
open scoped Valued

section Definition

variable {K : Type*} [Field K] [NumberField K] {C : Type*} [Field C]

/-- The continuous character `ρ` of `Gal(K̄/K)` with values in `C` realizes the Hecke
character `χ` through `j`: at almost every finite place `v`, `χ` and `ρ` are unramified at
`v`, and `ρ` maps every geometric Frobenius lift at `v` to `j (χ_v(ϖ))` for every uniformizer
`ϖ` of `K_v`. -/
def IsCoefficientRealization [TopologicalSpace C] (j : ℂ →+* C) (χ : HeckeCharacter K)
    (ρ : Field.absoluteGaloisGroup K →ₜ* Cˣ) : Prop :=
  ∀ᶠ v : FinitePlace K in Filter.cofinite, χ.IsUnramifiedAt v ∧
    (∀ i : localInertia v,
      ρ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) i.val) = 1) ∧
    ∀ ϖ : (FiniteCompletion K v)ˣ,
      Valued.v (ϖ : FiniteCompletion K v) = WithZero.exp (-1 : ℤ) →
      ∀ g : LocalGroup v, IsGeometricFrobeniusLift v g →
        (ρ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g) : C) =
          j (χ.finiteComponent v ϖ)

end Definition

section LambdaAdic

variable {K : Type u} [Field K] [NumberField K] {C : Type*} [Field C] [TopologicalSpace C]
variable {L : Type uL} [Field L] [NumberField L]

/-- The continuous character obtained from a `λ`-adic character through a continuous ring
homomorphism of coefficients. -/
def mapCoefficients {lam : FinitePlace L} (f : FiniteCompletion L lam →+* C)
    (hf : Continuous f) (ψ : LambdaAdicCharacter K L lam) :
    Field.absoluteGaloisGroup K →ₜ* Cˣ where
  toMonoidHom := (Units.map f.toMonoidHom).comp ψ.toMonoidHom
  continuous_toFun := (hf.units_map f.toMonoidHom).comp ψ.continuous

omit [NumberField K] in
theorem mapCoefficients_apply {lam : FinitePlace L} (f : FiniteCompletion L lam →+* C)
    (hf : Continuous f) (ψ : LambdaAdicCharacter K L lam) (g : Field.absoluteGaloisGroup K) :
    (mapCoefficients f hf ψ g : C) = f (ψ g : FiniteCompletion L lam) := rfl

/-- A member of a compatible `λ`-adic realization, mapped to `C` by a continuous embedding
of `L_λ` compatible with `j`, realizes the Hecke character. -/
theorem IsCoefficientRealization.of_lambdaAdic (j : ℂ →+* C) (ι : L →+* ℂ)
    {χ : HeckeCharacter K} {ψ : (lam : FinitePlace L) → LambdaAdicCharacter K L lam}
    (h : IsCompatibleLambdaAdicRealization ι χ ψ) (lam : FinitePlace L)
    (f : FiniteCompletion L lam →+* C) (hf : Continuous f)
    (hfj : ∀ x : L, f (NumberField.FinitePlace.embedding lam x) = j (ι x)) :
    IsCoefficientRealization j χ (mapCoefficients f hf (ψ lam)) := by
  obtain ⟨S, hS⟩ := h
  have hlam := (residueCharacteristic_prime lam).ne_zero
  have h1 : ∀ᶠ v : FinitePlace K in Filter.cofinite, v ∉ S :=
    S.finite_toSet.eventually_cofinite_notMem
  have h2 : ∀ᶠ v : FinitePlace K in Filter.cofinite,
      residueCharacteristic v ≠ residueCharacteristic lam :=
    (finite_setOf_residueCharacteristic_eq K hlam).eventually_cofinite_notMem
  filter_upwards [h1, h2] with v hv hres
  obtain ⟨hχ, a, ⟨ϖ₀, hϖ₀, hval⟩, hψ⟩ := hS v hv
  obtain ⟨hunr, hfrob⟩ := hψ lam hres
  refine ⟨hχ, fun i => ?_, fun ϖ hϖ g hg => ?_⟩
  · apply Units.ext
    change f ((ψ lam (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v)
      i.val) : (FiniteCompletion L lam)ˣ) : FiniteCompletion L lam) = 1
    have := hunr i
    change ψ lam (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v)
      i.val) = 1 at this
    rw [this, Units.val_one, map_one]
  · have hg' := hfrob g hg
    change f ((ψ lam (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v)
      g) : (FiniteCompletion L lam)ˣ) : FiniteCompletion L lam) = _
    change ((ψ lam (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v)
      g) : (FiniteCompletion L lam)ˣ) : FiniteCompletion L lam) = _ at hg'
    rw [hg', hfj, ← hval, HeckeCharacter.finiteComponent_eq_of_valued_eq χ hχ
      (hϖ.trans hϖ₀.symm)]

/-- The composite with the restriction to a finite extension realizes the norm pullback. -/
theorem IsCoefficientRealization.of_lambdaAdic_normComp {F' : Type u} [Field F']
    [NumberField F'] [Algebra K F'] (j : ℂ →+* C) (ι : L →+* ℂ)
    {χ : HeckeCharacter K} {ψ : (lam : FinitePlace L) → LambdaAdicCharacter K L lam}
    (h : IsCompatibleLambdaAdicRealization ι χ ψ) (lam : FinitePlace L)
    (f : FiniteCompletion L lam →+* C) (hf : Continuous f)
    (hfj : ∀ x : L, f (NumberField.FinitePlace.embedding lam x) = j (ι x))
    (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure F') :
    IsCoefficientRealization j (HeckeCharacter.normComp (L := F') χ)
      ((mapCoefficients f hf (ψ lam)).comp (restrictionAlongClosure θ)) :=
  IsCoefficientRealization.of_lambdaAdic j ι
    (isCompatibleLambdaAdicRealization_normComp ι χ ψ h θ) lam f hf hfj

end LambdaAdic

section Existence

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

/-- An algebraic Hecke character of a totally complex field has a continuous realization
with coefficients in `ℚ̄_ℓ` through any identification `ℂ ≅ ℚ̄_ℓ`, whose composites with the
restrictions to finite extensions realize the norm pullbacks. -/
theorem exists_coefficientRealization (χ : HeckeCharacter K) (hχ : Harris.IsAlgebraic χ)
    (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ ρ : Field.absoluteGaloisGroup K →ₜ* (PadicAlgCl ℓ)ˣ,
      IsCoefficientRealization ιℓ.toRingHom χ ρ ∧
      ∀ (F' : Type u) [Field F'] [NumberField F'] [Algebra K F']
        (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure F'),
        IsCoefficientRealization ιℓ.toRingHom (HeckeCharacter.normComp (L := F') χ)
          (ρ.comp (restrictionAlongClosure θ)) := by
  obtain ⟨L, fieldL, numberFieldL, ι, ψ, hψ⟩ :=
    algebraicHeckeLambdaAdicRealization.{u, 0} K χ hχ
  let := fieldL
  let := numberFieldL
  obtain ⟨lam, f, -, hf, hfι⟩ :=
    exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm ι
  have hfj : ∀ x : L, f (NumberField.FinitePlace.embedding lam x) = ιℓ.toRingHom (ι x) := by
    intro x
    rw [← hfι x]
    exact (ιℓ.apply_symm_apply _).symm
  exact ⟨mapCoefficients f hf (ψ lam),
    IsCoefficientRealization.of_lambdaAdic _ ι hψ lam f hf hfj,
    fun F' _ _ _ θ => IsCoefficientRealization.of_lambdaAdic_normComp _ ι hψ lam f hf hfj θ⟩

end Existence

section Rigidity

variable {K : Type u} [Field K] [NumberField K] {C : Type*} [Field C] [TopologicalSpace C]

/-- **Chebotarev.** A continuous character realizing the trivial Hecke character into a
Hausdorff field is trivial. -/
theorem IsCoefficientRealization.eq_one [T2Space C] {j : ℂ →+* C}
    {ρ : Field.absoluteGaloisGroup K →ₜ* Cˣ} (h : IsCoefficientRealization j 1 ρ) :
    ρ = 1 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace K), ∀ v ∉ S,
      ∀ ϖ : (FiniteCompletion K v)ˣ,
        Valued.v (ϖ : FiniteCompletion K v) = WithZero.exp (-1 : ℤ) →
        ∀ g : LocalGroup v, IsGeometricFrobeniusLift v g →
          (ρ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g) : C) =
            j ((1 : HeckeCharacter K).finiteComponent v ϖ) := by
    refine ⟨(Filter.eventually_cofinite.mp h).toFinset, fun v hv => ?_⟩
    have hv' : ¬ ¬ _ := fun hn => hv ((Set.Finite.mem_toFinset _).mpr hn)
    exact (not_not.mp hv').2.2
  have hclosed : IsClosed {g : Field.absoluteGaloisGroup K | (ρ g : C) = 1} :=
    isClosed_eq (Units.continuous_val.comp ρ.continuous) continuous_const
  have hsub : {g : Field.absoluteGaloisGroup K |
      ∃ (v : FinitePlace K) (a : LocalGroup v) (s : Field.absoluteGaloisGroup K),
        v ∉ S ∧ IsGeometricFrobeniusLift v a ∧
          g = s * Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) a * s⁻¹} ⊆
      {g | (ρ g : C) = 1} := by
    rintro _ ⟨v, a, s, hv, ha, rfl⟩
    obtain ⟨ϖ, hϖ⟩ := Automorphic.Unramified.WeakInduction.exists_uniformizer v
    have h1 := hS v hv ϖ hϖ a ha
    change (ρ (s * Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) a *
      s⁻¹) : C) = 1
    rw [map_mul, map_mul, map_inv, mul_comm (ρ s), mul_inv_cancel_right, h1]
    change j (((1 : HeckeCharacter K) (finiteClassInclusion K v ϖ) : ℂˣ) : ℂ) = 1
    rw [ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one, map_one]
  have hall : ∀ g, (ρ g : C) = 1 := by
    intro g
    have hcl := hclosed.closure_subset_iff.mpr hsub
    rw [(absoluteGeometricFrobeniusDensity K S).closure_eq] at hcl
    exact hcl (Set.mem_univ g)
  ext g
  exact hall g

/-- A Hecke character realized by the trivial character through an injective `j` is
trivial. -/
theorem IsCoefficientRealization.heckeCharacter_eq_one {j : ℂ →+* C}
    (hj : Function.Injective j) {χ : HeckeCharacter K}
    (h : IsCoefficientRealization j χ 1) : χ = 1 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace K), ∀ v ∉ S,
      ∀ ϖ : (FiniteCompletion K v)ˣ,
        Valued.v (ϖ : FiniteCompletion K v) = WithZero.exp (-1 : ℤ) →
        ∀ g : LocalGroup v, IsGeometricFrobeniusLift v g →
          (((1 : Field.absoluteGaloisGroup K →ₜ* Cˣ)
            (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g)) : C) =
            j (χ.finiteComponent v ϖ) := by
    refine ⟨(Filter.eventually_cofinite.mp h).toFinset, fun v hv => ?_⟩
    have hv' : ¬ ¬ _ := fun hn => hv ((Set.Finite.mem_toFinset _).mpr hn)
    exact (not_not.mp hv').2.2
  apply ideleClass_hom_ext_of_uniformizers_t2 χ 1 S
  intro v hv π hπ
  have h1 := hS v hv π hπ (geometricFrobeniusLift v) (geometricFrobeniusLift_spec v)
  rw [ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one, ← map_one j] at h1
  have h2 := hj h1
  rw [ContinuousMonoidHom.coe_one, Pi.one_apply]
  apply Units.ext
  change ((χ.finiteComponent v π : ℂˣ) : ℂ) = 1
  exact h2.symm

end Rigidity

end Langlands.GaloisRepresentation
