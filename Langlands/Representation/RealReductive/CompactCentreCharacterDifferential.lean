import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)

local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

/-- The exponential from the Lie centre to the connected central torus. -/
def centreExp (X : 𝔷) : centreIdentityComponent G :=
  ⟨R.exp (X : R.lieAlgebra), P.exp_center_mem _ X.property⟩

@[simp]
theorem centreExp_zero : P.centreExp 0 = 1 :=
  Subtype.ext R.exp_zero

theorem centreExp_add (X Y : 𝔷) :
    P.centreExp (X + Y) = P.centreExp X * P.centreExp Y :=
  Subtype.ext (R.exp_add_of_commute (R.commute_of_mem_center X.property _))

private def centreLieInclusion : 𝔷 →ₗ[ℝ] P.centralTorus.lieAlgebra where
  toFun X := ⟨(X : R.lieAlgebra), by
    let := moduleNormedRing 𝔸
    apply P.centralTorus.mem_lieAlgebra.mpr
    intro t
    refine ⟨P.centreExp (t • X), ?_⟩
    rw [P.central_toUnits, MonoidHom.comp_apply]
    exact R.coe_toUnits_exp (t • (X : R.lieAlgebra))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem centralTorus_exp_eq (X : 𝔷) :
    P.centralTorus.exp (P.centreLieInclusion X) = P.centreExp X := by
  let := moduleNormedRing 𝔸
  apply Subtype.ext
  apply R.isEmbedding.injective
  apply Units.ext
  have h := P.centralTorus.coe_toUnits_exp (P.centreLieInclusion X)
  rw [P.central_toUnits, MonoidHom.comp_apply] at h
  exact h.trans (R.coe_toUnits_exp (X : R.lieAlgebra)).symm

/-- The real-linear differential of a character on the connected central torus, expressed on
the centre of the ambient Lie algebra. -/
def IsCentreCharacterDifferential (χ : centreIdentityComponent G →* ℂˣ)
    (η : 𝔷 →ₗ[ℝ] ℂ) : Prop :=
  ∀ X : 𝔷, (χ (P.centreExp X) : ℂ) = Complex.exp (η X)

/-- A continuous character on the connected central torus has a real-linear differential. -/
theorem exists_centreCharacterDifferential (χ : centreIdentityComponent G →* ℂˣ)
    (hχ : Continuous χ) : ∃ η : 𝔷 →ₗ[ℝ] ℂ, P.IsCentreCharacterDifferential χ η := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := P.centralTorus.expChartedSpace
  let f : 𝔷 → ℂ := fun X => χ (P.centreExp X)
  have hS := (P.centralTorus.contMDiffAt_iff_contDiffAt_mul_exp.mp
    (P.smooth_torus_character χ hχ (1 : centreIdentityComponent G))).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ P.centreLieInclusion (0 : 𝔷) :=
    P.centreLieInclusion.toContinuousLinearMap.differentiableAt
  have hf : DifferentiableAt ℝ f 0 := by
    have h := hS.comp 0 hi
    simpa [f, Function.comp_def, P.centralTorus_exp_eq] using h
  let η := fderiv ℝ f 0
  refine ⟨η.toLinearMap, fun X => ?_⟩
  let g : ℝ → ℂ := fun t => f (t • X)
  have hAdd (s t : ℝ) : g (s + t) = g s * g t := by
    simp only [g, f, add_smul, P.centreExp_add, map_mul, Units.val_mul]
  have h0 : HasDerivAt g (η X) 0 := by
    have hSmul : HasDerivAt (fun t : ℝ => t • X) X 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSmul (zero_smul ℝ X).symm
  have hd (t : ℝ) : HasDerivAt g (g t * η X) t := by
    have h := (h0.const_mul (g t)).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    have he : (fun s => g t * g (s - t)) = g := by
      funext s
      rw [← hAdd, add_comm t, sub_add_cancel]
    simpa only [Function.comp_def, id_eq, he, one_smul] using h
  let H : ℝ → ℂ := fun t => g t * Complex.exp ((t : ℂ) * (-η X))
  have hH (t : ℝ) : HasDerivAt H 0 t := by
    have he := ((hasDerivAt_mul_const (x := (t : ℂ)) (-η X)).cexp.comp_ofReal (z := t))
    convert (hd t).mul he using 1
    ring
  have heq := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt)
    (fun t => (hH t).deriv) 1 0
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero (η X))).mp
    (by simpa [H, g, f, Complex.exp_neg] using heq)

end Langlands.RealReductive.CompactCentreDerivedProduct
