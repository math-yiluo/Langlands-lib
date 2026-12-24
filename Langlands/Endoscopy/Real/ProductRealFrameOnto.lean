import Langlands.Endoscopy.Real.ProductRealOrbitLabels
import Langlands.Representation.RealReductive.CartanSubgroupExponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Prescribing all angles in a compact Cartan frame -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

private theorem prescribe {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : ι → V →ₗ[ℝ] ℝ} (h : LinearIndependent ℝ f) (a : ι → ℝ) :
    ∃ X : V, ∀ j, f j X = a j := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℝ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(Module.evalEquiv ℝ V).symm ((Finsupp.linearCombination ℝ a).comp g), fun j => ?_⟩
  have hj := LinearMap.congr_fun hg (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at hj
  rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, hj,
    Finsupp.linearCombination_single, one_smul]

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} (F : Frame R 𝔥 P s)
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

include hc ht in
theorem exists_toTorus_exp (X : 𝔥) : ∃ b : R.cartanSubgroup 𝔥, ∀ j,
    (F.toTorus hc ht b j : ℂ) = Complex.exp (F.form j X) := by
  have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
    fun _ => exists_cartanZeroToCartan_eq (fun _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
        (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
  obtain ⟨Y,rfl⟩ := hs X
  exact ⟨R.cartanZeroExpToSubgroup hc ht.1 Y,fun j => F.exponential j Y _ rfl⟩

include hc ht in
theorem imaginary_independent (hind : LinearIndependent ℝ F.form) :
    LinearIndependent ℝ (fun j => Complex.imLm.comp (F.form j)) := by
  apply LinearIndependent.of_comp (LinearMap.compRight ℝ (LinearMap.toSpanSingleton ℝ ℂ Complex.I))
  convert hind using 1
  funext j
  apply LinearMap.ext
  intro X
  change (F.form j X).im • Complex.I = F.form j X
  rw [Complex.real_smul, ← zero_add (((F.form j X).im : ℂ) * Complex.I)]
  simpa only [F.form_imaginary hc ht, Complex.ofReal_zero] using Complex.re_add_im (F.form j X)

/-- Real angular velocities of the circle coordinates of a frame. -/
def angleMap : 𝔥 →ₗ[ℝ] (Index s → ℝ) :=
  LinearMap.pi fun j => Complex.imLm.comp (F.form j)

include hc ht in
theorem angleMap_surjective (hind : LinearIndependent ℝ F.form) :
    Function.Surjective F.angleMap := by
  intro a
  obtain ⟨X,hX⟩ := prescribe (F.imaginary_independent hc ht hind) a
  exact ⟨X,funext hX⟩

include hc ht in
theorem exists_angles (hind : LinearIndependent ℝ F.form) (a : Index s → ℝ) :
    ∃ X : 𝔥, ∀ j, F.form j X = (a j : ℂ) * Complex.I := by
  obtain ⟨X,hX⟩ := F.angleMap_surjective hc ht hind a
  refine ⟨X,fun j => ?_⟩
  have hj : (F.form j X).im = a j := congrFun hX j
  simpa only [F.form_imaginary hc ht, Complex.ofReal_zero, zero_add, hj] using
    (Complex.re_add_im (F.form j X)).symm

theorem toTorus_surjective (hind : LinearIndependent ℝ F.form) :
    Function.Surjective (F.toTorus hc ht) := by
  intro t
  obtain ⟨X,hX⟩ := F.exists_angles hc ht hind (fun j => Complex.arg (t j))
  obtain ⟨b,hb⟩ := F.exists_toTorus_exp hc ht X
  refine ⟨b,funext fun j => Circle.ext ?_⟩
  rw [hb, hX]
  exact congrArg Subtype.val (Circle.exp_arg (t j))

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
