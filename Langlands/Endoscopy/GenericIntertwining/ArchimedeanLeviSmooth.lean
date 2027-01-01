import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentExponent
import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv

/-! # Smooth vectors of the Levi and of the inducing representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth

open Langlands.RealReductive Langlands.Archimedean Filter
open HilbertSmooth

universe u v b u' v' b' j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  (π : HilbertRepresentation.{v,b} G)

/-- A family of Hilbert vectors lifts continuously to the smooth vectors if the
first derivative in each direction is a finite sum in the same family with
continuous changes of argument. -/
theorem lift_family {E : Type*} [TopologicalSpace E] {ι : Type j} [Fintype ι]
    (F : E → π.Space) (hc : Continuous F)
    (h : ∀ X : R.lieAlgebra, ∃ D : ι → C(E, E), ∀ z,
      HasDerivAt (fun t : ℝ => π.action (R.exp (t • X)) (F z)) (∑ i, F (D i z)) 0) :
    ∃ f : C(E, HilbertSmooth R π), ∀ z, derivative R π [] (f z) = F z := by
  classical
  have step (κ : Type j) [Fintype κ] (a : κ → C(E, E)) (X : R.lieAlgebra) :
      ∃ b : κ × ι → C(E, E), ∀ z, HasLieDerivativeFrechet R π.toFrechet X
        (∑ i, F (a i z)) (∑ i, F (b i z)) := by
    obtain ⟨D, hD⟩ := h X
    refine ⟨fun i => (D i.2).comp (a i.1), fun z => ?_⟩
    have hd : HasDerivAt (fun t : ℝ => π.action (R.exp (t • X)) (∑ i, F (a i z)))
        (∑ i : κ × ι, F (D i.2 (a i.1 z))) 0 := by
      simp only [map_sum, Fintype.sum_prod_type]
      exact HasDerivAt.fun_sum (fun i _ => hD (a i z))
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr'
      (eventually_nhdsWithin_of_forall fun t _ => ?_)
    rw [slope_def_module, sub_zero, zero_smul, R.exp_zero, map_one, one_apply_eq_self]
    rfl
  have rep (w : List R.lieAlgebra) : ∃ (κ : Type j) (_ : Fintype κ) (a : κ → C(E, E)),
      ∀ z, iteratedLieDerivativeFrechet R π.toFrechet w (F z) = ∑ i, F (a i z) := by
    induction w with
    | nil => exact ⟨PUnit, inferInstance, fun _ => .id E, fun z => by simp; rfl⟩
    | cons X w ih =>
      obtain ⟨κ, _, a, ha⟩ := ih
      obtain ⟨b, hb⟩ := step κ a X
      refine ⟨κ × ι, inferInstance, b, fun z => ?_⟩
      erw [iteratedLieDerivativeFrechet_cons, ha]
      exact (hb z).lieDerivativeFrechet_eq
  have hs (z : E) : F z ∈ smoothVectorsFrechet R π.toFrechet := by
    intro w
    refine ⟨fun X => ?_, π.continuous_action.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨κ, _, a, ha⟩ := rep w
    obtain ⟨b, hb⟩ := step κ a X
    erw [iteratedLieDerivativeFrechet_cons, ha, (hb z).lieDerivativeFrechet_eq]
    exact hb z
  refine ⟨⟨fun z => (toSmooth R π).symm ⟨F z, hs z⟩, ?_⟩, fun _ => rfl⟩
  rw [HilbertSmooth.continuous_iff]
  intro w
  change Continuous fun z => coordinates R π _ w
  simp only [coordinates_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨κ, _, a, ha⟩ := rep w
  simp_rw [ha]
  exact continuous_finsetSum _ fun i _ => hc.comp (a i).continuous

variable {B : Type u'} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v'} [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (S : RealReductiveGroup B H)
  (σ : HilbertRepresentation.{v',b'} H)

/-- Every continuous group homomorphism transports exponential paths. -/
theorem map_path (p : H →* G) (hc : Continuous p) (X : S.lieAlgebra) :
    ∃ Y : R.lieAlgebra, ∀ t : ℝ, p (S.exp (t • X)) = R.exp (t • Y) :=
  R.exists_generator _ (hc.comp (S.continuous_exp.comp (continuous_id.smul continuous_const)))
    (by simp [S.exp_zero]) (fun s t => by rw [S.exp_add_smul, map_mul])

/-- An intertwiner along exponential paths, allowing a scalar exponential on each path,
induces a continuous map in the topology of all word derivatives. -/
theorem transport (L : π.Space →L[ℂ] σ.Space)
    (h : ∀ X : S.lieAlgebra, ∃ (Y : R.lieAlgebra) (c : ℂ), ∀ (t : ℝ) (v : π.Space),
      σ.action (S.exp (t • X)) (L v) = Complex.exp (t • c) • L (π.action (R.exp (t • Y)) v)) :
    ∃ M : HilbertSmooth R π →L[ℂ] HilbertSmooth S σ, ∀ x,
      derivative S σ [] (M x) = L (derivative R π [] x) := by
  have he := lift_family S σ (ι := Unit) (fun x => L (derivative R π [] x))
    (L.continuous.comp (derivative R π []).continuous) (by
      intro X
      obtain ⟨Y, c, hy⟩ := h X
      refine ⟨fun _ => ⟨fun x => operator R π Y x + c • x,
        (continuous_operator R π Y).add (continuous_id.const_smul c)⟩, fun x => ?_⟩
      have hd := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem (toSmooth R π x).2 Y) 0)
      have hcx : HasDerivAt (fun t : ℝ => Complex.exp (t • c)) c 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const c).cexp
      simp only [hy, Fintype.sum_unique, ContinuousMap.coe_mk, map_add, map_smul]
      have hw := hcx.smul hd
      simp only [Function.comp_apply, zero_smul, R.exp_zero, map_one, Complex.exp_zero, one_smul] at hw
      exact hw)
  exact ⟨{
          toFun := he.choose
          map_add' := fun x y => (toSmooth S σ).injective (Subtype.ext (by
            change derivative S σ [] (he.choose (x + y)) =
              derivative S σ [] (he.choose x) + derivative S σ [] (he.choose y)
            rw [he.choose_spec, he.choose_spec, he.choose_spec, map_add, map_add]))
          map_smul' := fun c x => (toSmooth S σ).injective (Subtype.ext (by
            change derivative S σ [] (he.choose (c • x)) = c • derivative S σ [] (he.choose x)
            rw [he.choose_spec, he.choose_spec, map_smul, map_smul]))
          cont := he.choose.continuous }, he.choose_spec⟩

open SmoothModel.Component

variable {R} {P : ParabolicPair R} (ρ : HilbertRepresentation.{v,b} P.leviSubgroup)

/-- The split character contributes a scalar exponential along every Levi path. -/
theorem split_path (P : ParabolicPair R) (X : P.leviGroup.lieAlgebra) (t : ℝ) :
    P.splitCoord (P.leviGroup.exp (t • X)) = t • P.splitCoord (P.leviGroup.exp X) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let f : ℝ →+ P.splitPart :=
    { toFun := fun s => P.splitCoord (P.leviGroup.exp (s • X))
      map_zero' := by
        rw [zero_smul, P.leviGroup.exp_zero]
        exact P.splitCoord_of_mem P.zeroLeviSubgroup.one_mem
      map_add' := fun s t => by rw [P.leviGroup.exp_add_smul, P.splitCoord_mul] }
  have hf : Continuous f := P.continuous_splitCoord.comp
    (P.leviGroup.continuous_exp.comp (continuous_id.smul continuous_const))
  simpa [f] using map_real_smul f hf t 1

local notation "V" => HilbertSmooth P.leviGroup ρ
local notation "W" => HilbertSmooth P.zeroLevi (onZero ρ)
local notation "iV" => derivative P.leviGroup ρ []
local notation "iW" => derivative P.zeroLevi (onZero ρ) []

variable {ρ} {ξ : P.ComplexDual}

/-- Restricting or restoring the central action leaves the topology of the
smooth vectors unchanged. -/
theorem exists_restriction (hl : SplitAction ρ ξ) :
    ∃ e : V ≃L[ℂ] W, ∀ x, iW (e x) = iV x := by
  let p : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion (fun _ h => h.1)
  have hp : Continuous p := continuous_subtype_val.subtype_mk _
  obtain ⟨a, ha⟩ := transport P.leviGroup ρ P.zeroLevi (onZero ρ)
    (ContinuousLinearMap.id ℂ ρ.Space) (by
      intro X
      obtain ⟨Y, hY⟩ := map_path P.leviGroup P.zeroLevi p hp X
      refine ⟨Y, 0, fun t v => ?_⟩
      rw [smul_zero, Complex.exp_zero, one_smul, ← hY]
      rfl)
  obtain ⟨b, hb⟩ := transport P.zeroLevi (onZero ρ) P.leviGroup ρ
    (ContinuousLinearMap.id ℂ ρ.Space) (by
      intro X
      obtain ⟨Y, hY⟩ := map_path P.zeroLevi P.leviGroup P.zeroLeviPart P.continuous_zeroLeviPart X
      refine ⟨Y, ξ (P.splitCoord (P.leviGroup.exp X)), fun t v => ?_⟩
      rw [hl.action, split_path, map_smul, hY]
      rfl)
  have hab (x : V) : b (a x) = x := by
    apply (toSmooth P.leviGroup ρ).injective
    apply Subtype.ext
    exact (hb (a x)).trans (ha x)
  have hba (x : W) : a (b x) = x := by
    apply (toSmooth P.zeroLevi (onZero ρ)).injective
    apply Subtype.ext
    exact (ha (b x)).trans (hb x)
  exact ⟨{ toLinearEquiv := { a.toLinearMap with invFun := b, left_inv := hab, right_inv := hba }
           continuous_toFun := a.continuous
           continuous_invFun := b.continuous }, ha⟩

/-- Identity on Hilbert vectors from the full Levi to the inducing smooth space. -/
def restriction (hl : SplitAction ρ ξ) : V ≃L[ℂ] W := (exists_restriction hl).choose

theorem restriction_val (hl : SplitAction ρ ξ) (x : V) : iW (restriction hl x) = iV x :=
  (exists_restriction hl).choose_spec x

theorem restriction_action (hl : SplitAction ρ ξ) (m : P.leviSubgroup) (x : V) :
    restriction hl (action P.leviGroup ρ m x) = Complex.exp (ξ (P.splitCoord m)) •
      action P.zeroLevi (onZero ρ) (P.zeroLeviPart m) (restriction hl x) := by
  apply (toSmooth P.zeroLevi (onZero ρ)).injective
  apply Subtype.ext
  change iW (restriction hl _) = iW ((_ : ℂ) • _)
  rw [restriction_val, map_smul, derivative_nil_action, derivative_nil_action, restriction_val]
  exact hl.action _ _

/-- The normalized inducing operator at the shifted argument on the very same vectors. -/
theorem restriction_inducing (hl : SplitAction ρ ξ) (ν : P.ComplexDual)
    (s : P.inducingSubgroup) (x : V) :
    P.inducingRep (onZero ρ) (ν + ξ) s (iW (restriction hl x)) =
      Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
        (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) • iV (action P.leviGroup ρ (P.inducingLevi s) x) := by
  rw [restriction_val, derivative_nil_action]
  exact hl.inducing _ _ _

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LeviSmooth
