import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit
import Langlands.Representation.Archimedean.RealSwapLandingAlgebra

/-! # Compact rotations on smooth induced sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

open Langlands.RealReductive Langlands.Archimedean
open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealBlockJacquet
open Langlands.Archimedean.RealSwapLandingAlgebra
open scoped Real

universe u v b

private theorem two_pi_ne : 2 * (π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem support_finite {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (X : ℝ → Module.Dual ℂ V)
    (hc : ∀ v, Continuous fun t => X t v) {f : ℝ → ℂ}
    (hp : Function.Periodic f (2 * π)) (ht : ∀ s, ∃ v, ∀ t, X t v = f (t + s)) :
    {i : ℤ | coeff i f ≠ 0}.Finite := by
  let C : ℤ → Module.Dual ℂ V := fun i =>
    { toFun := fun v => coeff i (fun t => X t v)
      map_add' := by
        intro v w
        simp only [map_add]
        exact coeff_add (hc v) (hc w) i
      map_smul' := by
        intro a v
        simp only [map_smul, RingHom.id_apply]
        exact coeff_smul a (fun t => X t v) i }
  have hi : LinearIndepOn ℂ C {i : ℤ | coeff i f ≠ 0} := by
    rw [linearIndepOn_iff']
    intro S a hS ha k hk
    have he : (fun s => ∑ i ∈ S, a i * coeff i f * expMode i s) = 0 := by
      funext s
      obtain ⟨v, hv⟩ := ht s
      have heval (i : ℤ) : C i v = expMode i s * coeff i f := by
        change coeff i (fun t => X t v) = _
        simp only [hv, coeff_comp_add hp]
      have h := DFunLike.congr_fun ha v
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, heval, smul_eq_mul,
        LinearMap.zero_apply] at h
      rw [Pi.zero_apply, ← h]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hh := congrArg (coeff k) he
    rw [coeff_finset_sum_expMode S (fun i => a i * coeff i f), ite_eq_left hk, coeff_zero_fun] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right two_pi_ne)).resolve_right (hS hk)
  exact Set.finite_coe_iff.mp (LinearIndependent.finite hi)

private theorem finite_expansion {f : ℝ → ℂ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * π)) (hs : {i : ℤ | coeff i f ≠ 0}.Finite) :
    ∃ N, f ∈ trigPoly N := by
  classical
  let S := hs.toFinset
  let a := fun i => coeff i f / (2 * (π : ℂ))
  let p := fun t => ∑ i ∈ S, a i * expMode i t
  have pc : Continuous p := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_expMode i)
  have pp : Function.Periodic p (2 * π) := by
    intro t
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (by
      simpa [expMode] using periodic_exp_neg (-i) t)
  have pe (k : ℤ) : coeff k p = coeff k f := by
    unfold p
    rw [coeff_finset_sum_expMode]
    split_ifs with hk
    · exact div_mul_cancel₀ _ two_pi_ne
    · symm
      simpa [S] using hk
  have he : f = p := by
    funext s
    have hz := eq_zero_of_coeff_eq_zero (F := fun t => (f - p) (t + s))
      ((hc.sub pc).comp (continuous_id.add continuous_const))
      (fun t => by simpa only [add_right_comm t (2 * π) s] using (hp.sub pp) (t + s))
      (fun i => by
        rw [coeff_comp_add (hp.sub pp)]
        change expMode i s * coeff i (fun t => f t - p t) = _
        rw [coeff_sub hc pc, pe, sub_self, mul_zero])
    simpa [sub_eq_zero] using hz
  refine ⟨S.sup Int.natAbs, ?_⟩
  rw [he, show p = ∑ i ∈ S, a i • expMode i by ext t; simp [p]]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (expMode_mem_trigPoly ?_)
  rw [← Int.natCast_natAbs]
  exact_mod_cast Finset.le_sup (f := Int.natAbs) hi

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

/-- A continuous circle in the maximal compact, with angular period `2π`. -/
structure Rotation (R : RealReductiveGroup 𝔸 G) where
  rot : ℝ → R.maximalCompact
  cont : Continuous rot
  add : ∀ t s, rot (t + s) = rot t * rot s
  periodic : Function.Periodic rot (2 * π)

namespace Rotation

variable (r : Rotation R)

theorem zero : r.rot 0 = 1 := by
  apply mul_left_cancel (a := r.rot 0)
  rw [← r.add, zero_add, mul_one]

/-- Evaluate on the right rotation orbit of a compact base point. -/
def test (x : P.ComplexDual) (k : R.maximalCompact) (L : StrongDual ℂ σ.Space) (t : ℝ) :
    Module.Dual ℂ (P.normalizedInductionSmooth σ x) where
  toFun F := L (F.val (k * r.rot t : R.maximalCompact))
  map_add' _ _ := map_add L _ _
  map_smul' c _ := map_smul L c _

theorem separate (F V : P.normalizedInductionSmooth σ x)
    (h : ∀ k L, r.test x k L 0 F = r.test x k L 0 V) : F = V := by
  apply ext_compact σ x
  intro k
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr (fun L => ?_)
  simpa [test, r.zero] using h k L

set_option maxHeartbeats 800000 in
theorem finite (k : R.maximalCompact) (L : StrongDual ℂ σ.Space)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    ∃ N, (fun t => r.test x k L t F) ∈ trigPoly N := by
  let V := Submodule.span ℂ (Set.range fun l : R.maximalCompact => Ind P σ x l F)
  let : FiniteDimensional ℂ V := (mem_kFiniteVectors_iff _ _ _).mp hF
  have hc (U : P.normalizedInductionSmooth σ x) : Continuous fun t => r.test x k L t U :=
    L.continuous.comp ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth U.property).comp
      (continuous_subtype_val.comp (continuous_const.mul r.cont)))
  have hp : Function.Periodic (fun t => r.test x k L t F) (2 * π) := by
    intro t
    simp only [test, LinearMap.coe_mk, AddHom.coe_mk, r.periodic t]
  refine finite_expansion (hc F) hp (support_finite (V := V) (fun t => (r.test x k L t).comp V.subtype)
    (fun v : V => hc v.val) hp ?_)
  intro s
  let l := (k * r.rot s * k⁻¹)⁻¹
  refine ⟨⟨Ind P σ x l F, Submodule.subset_span ⟨l, rfl⟩⟩, fun t => ?_⟩
  change L (F.val ((l : G)⁻¹ * ↑(k * r.rot t))) = L (F.val ↑(k * r.rot (t + s)))
  rw [add_comm t s, r.add]
  have h : l⁻¹ * (k * r.rot t) = k * (r.rot s * r.rot t) := by
    simp [l, mul_assoc]
  exact congrArg (fun u : R.maximalCompact => L (F.val u)) h

end Rotation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
