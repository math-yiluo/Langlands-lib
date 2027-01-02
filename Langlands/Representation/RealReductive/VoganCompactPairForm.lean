import Langlands.Representation.RealReductive.VoganLieCompact
import Langlands.Representation.Unitary.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Invariant positive forms on the compact part of algebraic pair modules -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Archimedean HarishChandraPair RealReductiveGroup FiniteVectors MeasureTheory
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (X : ModuleRep.{v,u,w} R.harishChandraPair)
  {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (j : X.Space →ₗ[ℂ] E)

private theorem embedding (V : Type w) [AddCommGroup V] [Module ℂ V] :
    ∃ j : V →ₗ[ℂ] lp (fun _ : Module.Free.ChooseBasisIndex ℂ V => ℂ) 2, Function.Injective j := by
  let b := Module.Free.chooseBasis ℂ V
  let j : V →ₗ[ℂ] lp (fun _ : Module.Free.ChooseBasisIndex ℂ V => ℂ) 2 := {
    toFun v := ⟨fun i => b.repr v i, by
      apply Memℓp.of_exponent_ge _ (show 0 ≤ (2 : ENNReal) from bot_le)
      exact memℓp_zero_iff.mpr (b.repr v).hasFiniteSupport⟩
    map_add' v w := by ext i; simp; rfl
    map_smul' c v := by ext i; simp }
  refine ⟨j,fun x y h => b.repr.injective (Finsupp.ext fun i => ?_)⟩
  exact congrArg (fun f : lp (fun _ : Module.Free.ChooseBasisIndex ℂ V => ℂ) 2 => f i) h

private theorem continuous_embedded_orbit (x : X.Space) :
    Continuous fun k => j (X.groupAction k x) := by
  let S := orbitSpan X.groupAction x
  let _ : FiniteDimensional ℂ S := X.isGKModule.1 x
  let b := Module.finBasis ℂ S
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have he (k : R.maximalCompact) : j (X.groupAction k x) =
      ∑ i, (b.coord i).comp p (X.groupAction k x) • j (b i).val := by
    let y : S := ⟨_,action_mem_orbitSpan X.groupAction k x⟩
    have hy : p (X.groupAction k x) = y := LinearMap.congr_fun hp y
    simp only [LinearMap.comp_apply,hy,Module.Basis.coord_apply]
    exact (congrArg (j.comp S.subtype) (b.sum_repr y)).symm.trans (by
      simp only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply])
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (X.isGKModule.2.1 x ((b.coord i).comp p)).smul continuous_const

private theorem integrable_embedded (x y : X.Space) :
    Integrable (fun k => ⟪j (X.groupAction k x),j (X.groupAction k y)⟫_ℂ) R.maximalCompactHaar :=
  ((continuous_embedded_orbit X j x).inner (continuous_embedded_orbit X j y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Average the inner product pulled back along any injective linear map. -/
def compactPairForm (hj : Function.Injective j) : InvariantPositiveForm X.groupAction where
  inner x y := ∫ k, ⟪j (X.groupAction k x),j (X.groupAction k y)⟫_ℂ ∂R.maximalCompactHaar
  conj_inner_symm x y := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => inner_conj_symm _ _)
  re_inner_nonneg x := by
    rw [← integral_re (integrable_embedded X j x x)]
    exact integral_nonneg fun k => inner_self_nonneg
  add_left x y z := by
    simp only [map_add,inner_add_left]
    exact integral_add (integrable_embedded X j x z) (integrable_embedded X j y z)
  smul_left x y c := by simp only [map_smul,inner_smul_left,integral_const_mul]
  definite x hx := by
    by_contra hn
    have hp : 0 < ∫ k, ‖j (X.groupAction k x)‖ ^ 2 ∂R.maximalCompactHaar := by
      refine ((continuous_embedded_orbit X j x).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (x := 1) (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) ?_
      simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr (show j x ≠ 0 from fun h => hn
        (hj (h.trans (map_zero j).symm))))
    simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at hp
    rw [integral_re (integrable_embedded X j x x),hx,map_zero] at hp
    exact lt_irrefl _ hp
  invariant g x y := by
    simpa only [map_mul,Module.End.mul_apply] using integral_mul_right_eq_self
      (μ := R.maximalCompactHaar) (fun k => ⟪j (X.groupAction k x),j (X.groupAction k y)⟫_ℂ) g

theorem compact_isUnitarizable : IsUnitarizable X.groupAction := by
  obtain ⟨j,hj⟩ := embedding X.Space
  exact ⟨compactPairForm X j hj⟩

end Langlands.RealReductive.VoganLieResolution
