import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockOrbitKernel
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Instances.GeneralLinear

/-!
# Blocks as `(𝔤_ℂ, K)`-modules of `glReal n` and `glComplex n`

For a real reductive group structure `R` on `GL_n(F)`, `F = ℝ` or `ℂ`, whose maximal compact
subgroup is the group of matrices with `g* g = 1` (`hK`) and whose map to units is the identity (`hU`),
the module identifies `R.maximalCompact` with `Matrix.unitaryGroup (Fin n) F`
(`toUnitaryMatrix`), written `U_n(F)` below (the orthogonal group `O(n)` for `F = ℝ`, the
unitary group `U(n)` for `F = ℂ`), and the complexified Lie algebra of `R` with a Lie subalgebra
of `ℂ ⊗ 𝔤𝔩_n(F)` (`complexInclusion`). Through these maps the `(𝔤𝔩_n(F), U_n(F))`-module of a block
is a `(𝔤_ℂ, K)`-module for `R` (`Block.isGKModule_comp`). It also proves `hK` for `glReal n`
and `glComplex n`. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

section Transfer

variable {F : Type} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (Langlands.GeneralLinear n F))

/-- The complexified inclusion `ℂ ⊗ 𝔤 → ℂ ⊗ 𝔤𝔩_n(F)` of the Lie algebra of `R`. -/
def complexInclusion : R.complexLieAlgebra →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) :=
  { LinearMap.baseChange ℂ R.lieAlgebra.incl.toLinearMap with
    map_lie' := fun {x y} =>
      (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) R.lieAlgebra.incl).map_lie x y }

theorem complexInclusion_tmul (z : ℂ) (Y : R.lieAlgebra) :
    complexInclusion R (z ⊗ₜ[ℝ] Y) = z ⊗ₜ[ℝ] (Y : Matrix (Fin n) (Fin n) F) :=
  rfl

variable (hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n)

/-- The maximal compact subgroup of `R`, identified with the unitary matrices. -/
def toUnitaryMatrix : R.maximalCompact →* Matrix.unitaryGroup (Fin n) F :=
  (unitaryCompactMatrix F n).comp
    ((R.maximalCompact.subtype).codRestrict _ fun k => (hK k).mp k.2)

theorem coe_toUnitaryMatrix (k : R.maximalCompact) :
    (toUnitaryMatrix R hK k : Matrix (Fin n) (Fin n) F) =
      ((k : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) :=
  rfl

theorem continuous_toUnitaryMatrix : Continuous (toUnitaryMatrix R hK) :=
  (continuous_unitaryCompactMatrix F n).comp (continuous_subtype_val.subtype_mk _)

variable (hU : ∀ g, R.toUnits g = g)

include hU in
/-- A `(𝔤𝔩_n(F), U_n(F))`-module, `U_n(F) = Matrix.unitaryGroup (Fin n) F` (`O(n)` for `F = ℝ`,
`U(n)` for `F = ℂ`), in the sense of the Library's `IsRealGKModule` and
`IsComplexGKModule` conditions is a `(𝔤_ℂ, K)`-module for `R`. -/
theorem isGKModule_comp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h1 : ∀ v : V, FiniteVectors.IsFiniteVector ρ v)
    (h2 : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (h3 : ∀ (γ : ℝ → Matrix.unitaryGroup (Fin n) F) (X : Matrix (Fin n) (Fin n) F), γ 0 = 1 →
      (∀ i j, HasDerivAt (fun t => (γ t : Matrix (Fin n) (Fin n) F) i j) (X i j) 0) →
        ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π (1 ⊗ₜ X) v)) 0)
    (h4 : ∀ (k : Matrix.unitaryGroup (Fin n) F) (X : Matrix (Fin n) (Fin n) F) (v : V),
      ρ k (π (1 ⊗ₜ X) v) =
        π (1 ⊗ₜ ((k : Matrix (Fin n) (Fin n) F) * X * (star k : Matrix (Fin n) (Fin n) F)))
          (ρ k v)) :
    R.IsGKModule (ρ.comp (toUnitaryMatrix R hK)) (π.comp (complexInclusion R)) := by
  refine ⟨fun v => ?_, fun v ℓ => (h2 v ℓ).comp (continuous_toUnitaryMatrix R hK), ?_, ?_⟩
  · have hfg : (FiniteVectors.orbitSpan ρ v).FG := Module.Finite.iff_fg.mp (h1 v)
    refine Module.Finite.iff_fg.mpr (hfg.of_le (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ _ v
  · rintro γ x ⟨h0, Y, rfl, hY⟩ v ℓ
    have hγ0 : toUnitaryMatrix R hK (γ 0) = 1 := by rw [h0, map_one]
    have hent : ∀ i j, HasDerivAt
        (fun t => (toUnitaryMatrix R hK (γ t) : Matrix (Fin n) (Fin n) F) i j)
        ((Y : Matrix (Fin n) (Fin n) F) i j) 0 := by
      intro i j
      let := moduleNormedRing (Matrix (Fin n) (Fin n) F)
      let := moduleNormedAlgebra (Matrix (Fin n) (Fin n) F)
      let e : Matrix (Fin n) (Fin n) F →ₗ[ℝ] F :=
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h := (LinearMap.toContinuousLinearMap e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hY
      simp only [hU] at h
      exact h
    exact h3 _ _ hγ0 hent v ℓ
  · intro k x v
    induction x using TensorProduct.inductionOn with
    | tmul z Y =>
      have hk : star ((k : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
          (((k : Langlands.GeneralLinear n F)⁻¹ : Langlands.GeneralLinear n F) :
            Matrix (Fin n) (Fin n) F) :=
        Units.eq_inv_of_mul_eq_one_right
          (Unitary.star_mul_self_of_mem (toUnitaryMatrix R hK k).2)
      have e1 : z ⊗ₜ[ℝ] (Y : Matrix (Fin n) (Fin n) F) =
          z • ((1 : ℂ) ⊗ₜ[ℝ] (Y : Matrix (Fin n) (Fin n) F)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [LieHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp,
        RealReductiveGroup.harishChandraPair_ad, RealReductiveGroup.pairAdjoint_tmul,
        complexInclusion_tmul, RealReductiveGroup.coe_maximalCompactAdjoint, hU]
      rw [e1, map_smul, LinearMap.smul_apply, map_smul, h4, coe_toUnitaryMatrix,
        ← hk, ← LinearMap.smul_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      simp only [LieHom.coe_comp, Function.comp_apply, map_add, LinearMap.add_apply] at hx hy ⊢
      rw [hx, hy]

include hU in
/-- The `(𝔤𝔩_n(F)_ℂ, U_n(F))`-module of a block is a `(𝔤_ℂ, K)`-module for `R`. -/
theorem Block.isGKModule_comp (b : Block F n) :
    R.IsGKModule (b.gkRep.comp (toUnitaryMatrix R hK)) (b.gkLie.comp (complexInclusion R)) :=
  Archimedean.isGKModule_comp R hK hU b.gkRep b.gkLie
    (kFiniteRep_isFiniteVector b.space _)
    (kFiniteRep_continuous b.space b.smooth _)
    (fun _ _ h0 hγ v ℓ => kFiniteRep_hasDerivAt b.space b.smooth _ b.derivative h0 hγ v ℓ)
    (kFiniteRep_kFiniteLie b.space b.smooth _ b.derivative)

end Transfer

theorem glReal_mem_maximalCompact_iff (n : ℕ) (g : Langlands.GeneralLinear n ℝ) :
    g ∈ (glReal n).maximalCompact ↔ g ∈ unitaryCompact ℝ n :=
  ((glReal n).mem_maximalCompact_iff_dagger_mul_self g).trans Matrix.mem_unitaryGroup_iff'.symm

theorem glComplex_mem_maximalCompact_iff (n : ℕ) (g : Langlands.GeneralLinear n ℂ) :
    g ∈ (glComplex n).maximalCompact ↔ g ∈ unitaryCompact ℂ n :=
  ((glComplex n).mem_maximalCompact_iff_dagger_mul_self g).trans Matrix.mem_unitaryGroup_iff'.symm

end Langlands.NormalizedIntertwining.Archimedean
