import Langlands.Algebra.SemisimpleModuleCovariants
import Langlands.Representation.PolynomialRepresentation
import Langlands.Representation.CompactFiniteTensorRepresentation
import Langlands.Representation.Archimedean.AdmissibleTensorCovariants
import Langlands.Representation.Archimedean.GKModule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Admissibility from integral invariants of a polynomial module -/

open Function Langlands.Algebra Langlands.Algebra.CanonicalReynolds
  Langlands.Algebra.PolynomialRepresentation Langlands.Archimedean

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Representation

section FiniteOverIntegral

variable {B N : Type*} [CommRing B] [Algebra ℂ B] [AddCommGroup N] [Module ℂ N] [Module B N]
  [IsScalarTower ℂ B N]

/-- A finite module over a finitely generated commutative `ℂ`-algebra, every element of which
acts by an operator integral over `ℂ`, is finite-dimensional. -/
theorem finiteDimensional_of_isIntegral_lsmul [Algebra.FiniteType ℂ B] [Module.Finite B N]
    (hint : ∀ b : B, IsIntegral ℂ (Algebra.lsmul ℂ ℂ N b)) : FiniteDimensional ℂ N := by
  let φ : B →ₐ[ℂ] Module.End ℂ N := Algebra.lsmul ℂ ℂ N
  let C := B ⧸ RingHom.ker φ
  let ψ : C →ₐ[ℂ] Module.End ℂ N := Ideal.kerLiftAlg φ
  have hψ : Injective ψ := Ideal.kerLiftAlg_injective φ
  let : Module C N := Module.compHom N ψ.toRingHom
  have : IsScalarTower ℂ C N := ⟨fun z c n => by
    change ψ (z • c) n = z • ψ c n
    rw [map_smul, LinearMap.smul_apply]⟩
  have : IsScalarTower B C N := ⟨fun b c n => by
    change ψ (b • c) n = b • ψ c n
    rw [Algebra.smul_def, map_mul, Module.End.mul_apply]
    rfl⟩
  have : Algebra.FiniteType ℂ C :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (RingHom.ker φ))
      (Ideal.Quotient.mkₐ_surjective ℂ _)
  have : Algebra.IsIntegral ℂ C := ⟨fun c => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← isIntegral_algHom_iff ψ hψ]
    exact hint b⟩
  have : Module.Finite ℂ C := Algebra.IsIntegral.finite
  have : Module.Finite C N := Module.Finite.of_restrictScalars_finite B C N
  exact Module.Finite.trans C N

end FiniteOverIntegral

private theorem equivMvPolynomial_symm_induced' {J L κ : Type*} [Group J]
    [AddCommGroup L] [Module ℂ L] (c : Module.Basis κ ℂ L) (τ : Representation ℂ J L)
    (k : J) (p : MvPolynomial κ ℂ) :
    (SymmetricAlgebra.equivMvPolynomial c).symm (induced c τ k p) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k))
        ((SymmetricAlgebra.equivMvPolynomial c).symm p) := by
  let e := SymmetricAlgebra.equivMvPolynomial c
  have hg : e.symm.toLinearMap.comp (generator c) = SymmetricAlgebra.ι ℂ L :=
    c.ext fun i ↦ by
      simp only [e, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, generator_basis,
        SymmetricAlgebra.equivMvPolynomial_symm_X]
  have h : e.symm.toAlgHom.comp (algebraMapAt c τ k) =
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k))).comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, algebraMapAt, MvPolynomial.aeval_X,
      SymmetricAlgebra.equivMvPolynomial_symm_X, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    exact DFunLike.congr_fun hg (τ k (c i))
  exact DFunLike.congr_fun h p

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
  {P : Type*} [AddCommGroup P] [Module ℂ P]

local notation "S" => SymmetricAlgebra ℂ L

/-- **Admissibility from integral invariants.** Let a compact group `K` act on a
finite-dimensional space `L` with continuous coefficients, and on a module `P` over the
symmetric algebra `S(L)`, finite over `S(L)`, with continuous finite orbits and compatibly with
the induced action on `S(L)`. If every `K`-invariant element of `S(L)` acts on `P` by an operator
integral over `ℂ`, then `P` has finite `K`-multiplicities. -/
theorem isAdmissibleGKModule_of_isIntegral_invariants
    (τ : Representation ℂ K L) (hτ : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), Continuous fun k ↦ l (τ k v))
    (Φ : S →ₐ[ℂ] Module.End ℂ P)
    (hfin : let : Module S P := Module.compHom P Φ.toRingHom; Module.Finite S P)
    (γ : _root_.Representation ℂ K P) (hγ : HasContinuousFiniteOrbits γ)
    (hcov : ∀ (k : K) (p : S) (v : P),
      γ k (Φ p v) = Φ (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k)) p) (γ k v))
    (hint : ∀ f : S, (∀ k : K, SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k)) f = f) →
      IsIntegral ℂ (Φ f)) :
    IsAdmissibleGKModule γ := by
  classical
  intro d τm hτm
  let c := Module.finBasis ℂ L
  let e := SymmetricAlgebra.equivMvPolynomial c
  let ρQ := induced c τ
  have hρQ : IsMultiplicative ρQ := induced_multiplicative c τ
  have : ρQ.IsSemisimpleRepresentation := isSemisimple_induced c τ hτ
  let Ψ : MvPolynomial (Fin (Module.finrank ℂ L)) ℂ →ₐ[ℂ] Module.End ℂ P :=
    Φ.comp e.symm.toAlgHom
  let : Module (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ) P := Module.compHom P Ψ.toRingHom
  have : IsScalarTower ℂ (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ) P := ⟨fun z p v => by
    change Ψ (z • p) v = z • Ψ p v
    rw [map_smul, LinearMap.smul_apply]⟩
  have : SMulCommClass ℂ (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ) P := ⟨fun z p v => by
    change z • Ψ p v = Ψ p (z • v)
    rw [map_smul]⟩
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ) P := by
    let : Module S P := Module.compHom P Φ.toRingHom
    have : Module.Finite S P := hfin
    let f : P →ₛₗ[e.toRingHom] P :=
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r v ↦ by
          change Φ r v = Φ (e.symm (e r)) v
          rw [AlgEquiv.symm_apply_apply] }
    exact Module.Finite.of_surjective f (show Surjective id from surjective_id)
  -- the matrix representation and its double dual
  let θ : _root_.Representation ℂ K (Fin d → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp τm
  have hθ_apply (k : K) (x : Fin d → ℂ) : θ k x = τm k *ᵥ x := Matrix.toLin'_apply _ _
  have hθ : ∀ (v : Fin d → ℂ) (l : (Fin d → ℂ) →ₗ[ℂ] ℂ), Continuous fun k ↦ l (θ k v) := by
    intro v l
    simp only [hθ_apply]
    exact (LinearMap.continuous_of_finiteDimensional l).comp (hτm.matrix_mulVec continuous_const)
  have hθd : HasContinuousFiniteOrbits θ.dual :=
    ⟨fun v => Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective,
      Langlands.Archimedean.continuous_dual_coefficients θ hθ⟩
  let θ2 := θ.dual.dual
  let σ := _root_.Representation.linHom θ2 γ
  have hσ : HasContinuousFiniteOrbits σ :=
    (hθd.tprod hγ).of_equiv (Langlands.Archimedean.tensorContractionRepEquiv θ.dual γ)
  have : σ.IsSemisimpleRepresentation := hσ.isSemisimple
  have hcovM : ∀ (k : K) (a : MvPolynomial (Fin (Module.finrank ℂ L)) ℂ)
      (T : Module.Dual ℂ (Module.Dual ℂ (Fin d → ℂ)) →ₗ[ℂ] P), σ k (a • T) = (ρQ k a) • σ k T := by
    intro k a T
    apply LinearMap.ext
    intro x
    change γ k (Ψ a (T (θ2 k⁻¹ x))) = Ψ (ρQ k a) (γ k (T (θ2 k⁻¹ x)))
    change γ k (Φ (e.symm a) _) = Φ (e.symm (induced c τ k a)) _
    rw [equivMvPolynomial_symm_induced' c τ k a]
    exact hcov k _ _
  have : IsNoetherianRing (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ) := inferInstance
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ)
      (Module.Dual ℂ (Module.Dual ℂ (Fin d → ℂ)) →ₗ[ℂ] P) :=
    Module.Finite.linearMap ℂ _ _ P
  have : IsNoetherian (MvPolynomial (Fin (Module.finrank ℂ L)) ℂ)
      (Module.Dual ℂ (Module.Dual ℂ (Fin d → ℂ)) →ₗ[ℂ] P) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  let N := invariantSubmodule hρQ σ hcovM
  have : Module.Finite (invariantSubalgebra hρQ) N := moduleFinite_invariantSubmodule hρQ σ hcovM
  -- the invariant subalgebra is finitely generated
  have hBfg : (invariantSubalgebra hρQ).FG := by
    let J := MvPolynomial.homogeneousSubmodule (Fin (Module.finrank ℂ L)) ℂ
    let : GradedAlgebra J := MvPolynomial.gradedAlgebra
    exact invariantSubalgebra_fg J hρQ (fun _ g _ h ↦ induced_isHomogeneous _ _ g h)
      (fun a ha ↦ by
        change a ∈ MvPolynomial.homogeneousSubmodule _ ℂ 0 at ha
        rw [MvPolynomial.homogeneousSubmodule_zero] at ha
        exact Submodule.mem_one.mp ha)
  have : Algebra.FiniteType ℂ (invariantSubalgebra hρQ) :=
    (Subalgebra.fg_iff_finiteType _).mp hBfg
  have hNfin : FiniteDimensional ℂ N := by
    refine finiteDimensional_of_isIntegral_lsmul (B := invariantSubalgebra hρQ) fun b => ?_
    have hb : ∀ k : K, SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp (τ k))
        (e.symm (b : MvPolynomial _ ℂ)) = e.symm b := by
      intro k
      rw [← equivMvPolynomial_symm_induced' c τ k, apply_of_mem_invariants b.property]
    obtain ⟨p, hpm, hp⟩ := hint _ hb
    refine ⟨p, hpm, ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
    apply LinearMap.ext
    intro n
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change Ψ ((Polynomial.aeval b p : invariantSubalgebra hρQ) : MvPolynomial _ ℂ)
      ((n : _ →ₗ[ℂ] P) x) = 0
    rw [← Subalgebra.aeval_coe, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (Φ (e.symm b)) p _ = 0
    rw [Polynomial.aeval_def, hp, LinearMap.zero_apply]
  -- intertwiners from the matrix representation inject into the invariants
  let ev := Module.evalEquiv ℂ (Fin d → ℂ)
  have hev : ∀ (k : K) (x : Fin d → ℂ), θ2 k (ev x) = ev (θ k x) := by
    intro k x
    apply LinearMap.ext
    intro f
    change (θ.dual k⁻¹ f) x = f (θ k x)
    change f (θ k⁻¹⁻¹ x) = _
    rw [inv_inv]
  let F : Langlands.Archimedean.gkIntertwiners γ d τm →ₗ[ℂ] N :=
    { toFun := fun T => ⟨T.val.comp ev.symm.toLinearMap, by
        refine (_root_.Representation.mem_invariants σ _).mpr fun k => ?_
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := ev.surjective y
        change γ k (T.val (ev.symm (θ2 k⁻¹ (ev x)))) = T.val (ev.symm (ev x))
        rw [hev, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hθ_apply,
          ← T.property k, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
          Matrix.one_mulVec]⟩
      map_add' := fun T T' => Subtype.ext (LinearMap.add_comp _ _ _)
      map_smul' := fun z T => Subtype.ext (LinearMap.smul_comp _ _ _) }
  have : IsNoetherian ℂ N := isNoetherian_of_isNoetherianRing_of_finite ℂ N
  refine Module.Finite.of_injective F fun T T' h => Subtype.ext (LinearMap.ext fun x => ?_)
  have := congrArg (fun n : N => (n : _ →ₗ[ℂ] P) (ev x)) h
  simpa [F] using this

end Langlands.Representation
