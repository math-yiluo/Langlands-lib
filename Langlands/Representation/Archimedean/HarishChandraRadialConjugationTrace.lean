import Langlands.Algebra.LieCasimir
import Langlands.Geometry.Manifold.ProductGroupDirectional
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.Archimedean.ManifoldTestEnvelopingAction

/-! # Twisted enveloping evaluation of conjugation-invariant germs -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold Set
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, ℂ)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)
local notation "Test" => ManifoldTestFunction I G

private def inversionTest : Test ≃ₗ[ℂ] Test where
  toFun f := by
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    exact ⟨(f : G → ℂ) ∘ Inv.inv, f.contMDiff.comp (contMDiff_inv I ∞),
      f.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)⟩
  invFun f := by
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    exact ⟨(f : G → ℂ) ∘ Inv.inv, f.contMDiff.comp (contMDiff_inv I ∞),
      f.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)⟩
  left_inv f := Subtype.ext (funext fun g => congrArg (f : G → ℂ) (inv_inv g))
  right_inv f := Subtype.ext (funext fun g => congrArg (f : G → ℂ) (inv_inv g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- Inversion transports the left regular action to the right regular action
with positive differentiation on the orbits `g * y`. -/
def rightRegularTestEnvelopingAction : U →ₐ[ℂ] Module.End ℂ Test :=
  ((inversionTest (G := G)).conjAlgEquiv ℂ).toAlgHom.comp (leftRegularTestEnvelopingAction I)

theorem rightRegularTestEnvelopingAction_ι_tmul (c : ℂ) (X : 𝔤) (f : Test) (g : G) :
    (rightRegularTestEnvelopingAction (ι (c ⊗ₜ[ℝ] X)) f : G → ℂ) g =
      c • groupDirectionalValue I X f g := by
  change ((leftRegularTestEnvelopingAction I (ι (c ⊗ₜ[ℝ] X)) (inversionTest f) : Test) :
    G → ℂ) g⁻¹ = _
  rw [leftRegularTestEnvelopingAction_ι_tmul]
  change c • groupDirectionalValue I X (fun x => (f : G → ℂ) x⁻¹⁻¹) g⁻¹⁻¹ = _
  simp only [inv_inv]

private def inversionTangent : 𝔤 →L[ℝ] 𝔤 :=
  mfderiv I I (Inv.inv : G → G) 1

private def leftOrbitTestDerivative (Y : 𝔤) : Module.End ℂ Test :=
  leftRegularTestDerivative I (inversionTangent Y)

omit [FiniteDimensional ℝ E] in
private theorem leftOrbitTestDerivative_apply (Y : 𝔤) (f : Test) (g : G) :
    (leftOrbitTestDerivative Y f : G → ℂ) g = mvfderiv I (fun y => (f : G → ℂ) (y * g)) 1 Y := by
  have h : ContMDiff I J ∞ (fun y => (f : G → ℂ) (y * g)) :=
    f.contMDiff.comp (contMDiff_id.mul contMDiff_const)
  have hinv : MDifferentiableAt I I (Inv.inv : G → G) 1 :=
    (contMDiff_inv I ∞).mdifferentiableAt (by simp)
  rw [leftOrbitTestDerivative, leftRegularTestDerivative_apply, leftRegularDirectionalValue_eq]
  change mvfderiv I (fun y => (f : G → ℂ) (y⁻¹ * g)) 1 (inversionTangent Y) = _
  have hchain := mvfderiv_comp_apply_of_eq (1 : G)
    ((h.comp (contMDiff_inv I ∞)).mdifferentiableAt (x := (1 : G)) (by simp)) hinv inv_one Y
  change mvfderiv I ((fun y : G => (f : G → ℂ) (y⁻¹ * g)) ∘ Inv.inv) 1 Y =
    mvfderiv I (fun y => (f : G → ℂ) (y⁻¹ * g)) 1 (inversionTangent Y) at hchain
  have heq : (fun y : G => (f : G → ℂ) (y⁻¹ * g)) ∘ Inv.inv =
      fun y => (f : G → ℂ) (y * g) := by
    funext y
    simp only [comp_def, inv_inv]
  rw [heq] at hchain
  exact hchain.symm

variable [T2Space G]

private theorem leftOrbit_commute_rightOrbit (X Y : 𝔤) :
    Commute (rightRegularTestEnvelopingAction (ι ((1 : ℂ) ⊗ₜ[ℝ] X))) (leftOrbitTestDerivative Y) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  let F : G × G → ℂ := fun p => (f : G → ℂ) ((p.1 * g) * p.2)
  have hF : ContMDiff ((I).prod I) J ∞ F :=
    f.contMDiff.comp ((contMDiff_fst.mul contMDiff_const).mul contMDiff_snd)
  have h₂ (x : G) : groupDirectionalValue ((I).prod I) (0, X) F (x, 1) =
      groupDirectionalValue I X f (x * g) := by
    rw [groupDirectionalValue_prod_snd X hF]
    simp only [F, groupDirectionalValue, one_mul]
  have h₁ (x : G) : groupDirectionalValue ((I).prod I) (Y, 0) F (1, x) =
      (leftOrbitTestDerivative Y f : G → ℂ) (g * x) := by
    rw [groupDirectionalValue_prod_fst Y hF, leftOrbitTestDerivative_apply]
    simp only [F, groupDirectionalValue, one_mul, mul_assoc]
  have h := congrFun (groupDirectionalValue_prod_commute Y X hF) ((1 : G), (1 : G))
  rw [groupDirectionalValue_prod_fst Y (contMDiff_groupDirectionalValue ((I).prod I) (0, X) hF),
    groupDirectionalValue_prod_snd X (contMDiff_groupDirectionalValue ((I).prod I) (Y, 0) hF),
    funext h₂, funext h₁] at h
  change (rightRegularTestEnvelopingAction (ι ((1 : ℂ) ⊗ₜ[ℝ] X))
      (leftOrbitTestDerivative Y f) : G → ℂ) g =
    (leftOrbitTestDerivative Y (rightRegularTestEnvelopingAction (ι ((1 : ℂ) ⊗ₜ[ℝ] X)) f) :
      G → ℂ) g
  rw [rightRegularTestEnvelopingAction_ι_tmul, one_smul, leftOrbitTestDerivative_apply]
  simp_rw [rightRegularTestEnvelopingAction_ι_tmul, one_smul]
  simpa only [groupDirectionalValue, one_mul] using h.symm

private theorem leftOrbit_commute_enveloping (Y : 𝔤) (u : U) :
    Commute (rightRegularTestEnvelopingAction u) (leftOrbitTestDerivative Y) := by
  have hu : u ∈ Algebra.adjoin ℂ (range (ι : 𝔤ℂ → U)) := by
    rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨Z, rfl⟩ := hu
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      have he : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, map_smul]
      exact (leftOrbit_commute_rightOrbit X Y).smul_left c
    | add Z W hZ hW => simpa only [map_add] using hZ.add_left hW
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | add u v _ _ hu hv => simpa only [map_add] using hu.add_left hv
  | mul u v _ _ hu hv => simpa only [map_mul] using hu.mul_left hv

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem groupDirectionalValue_eventuallyEq {a : G} {f q : G → ℂ}
    (h : f =ᶠ[𝓝 a] q) (X : 𝔤) :
    groupDirectionalValue I X f =ᶠ[𝓝 a] groupDirectionalValue I X q := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨s, hs, hsOpen, ha⟩ := mem_nhds_iff.mp h
  filter_upwards [hsOpen.mem_nhds ha] with x hx
  have ht : Tendsto (fun y : G => x * y) (𝓝 1) (𝓝 x) := by
    have hc : Continuous (fun y : G => x * y) := continuous_const.mul continuous_id
    simpa only [mul_one] using hc.tendsto 1
  have he : (fun y : G => f (x * y)) =ᶠ[𝓝 1] fun y => q (x * y) :=
    (ht.eventually (hsOpen.mem_nhds hx)).mono fun _ hy => hs hy
  exact congrArg (fun D : 𝔤 →L[ℝ] ℂ => D X) he.mfderiv_eq

omit [T2Space G] in
/-- Right enveloping differentiation preserves equality of germs. -/
theorem rightRegularTestEnvelopingAction_eventuallyEq {a : G} (u : U) {f q : Test}
    (h : (f : G → ℂ) =ᶠ[𝓝 a] (q : G → ℂ)) :
    (rightRegularTestEnvelopingAction u f : G → ℂ) =ᶠ[𝓝 a] rightRegularTestEnvelopingAction u q := by
  have hu : u ∈ Algebra.adjoin ℂ (range (ι : 𝔤ℂ → U)) := by
    rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
    trivial
  induction hu using Algebra.adjoin_induction generalizing f q with
  | mem u hu =>
    obtain ⟨Z, rfl⟩ := hu
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      filter_upwards [groupDirectionalValue_eventuallyEq h X] with x hx
      simp only [rightRegularTestEnvelopingAction_ι_tmul, hx]
    | add Z W hZ hW =>
      filter_upwards [hZ, hW] with x hx hy
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hx, hy]
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact h.mono fun _ hx => congrArg (c • ·) hx
  | add u v _ _ hu hv =>
    filter_upwards [hu h, hv h] with x hx hy
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hx, hy]
  | mul u v _ _ hu hv =>
    simpa only [map_mul, Module.End.mul_apply] using hu (hv h)

/-- The function is conjugation invariant among points of some open neighborhood. -/
def IsConjugationInvariantNear (f : G → ℂ) (a : G) : Prop :=
  ∃ s : Set G, IsOpen s ∧ a ∈ s ∧
    ∀ x y : G, x ∈ s → y * x * y⁻¹ ∈ s → f (y * x * y⁻¹) = f x

omit [T2Space G] in
private theorem leftOrbit_eq_rightOrbit_near_of_invariant (a : G) (f : Test)
    (h : IsConjugationInvariantNear (f : G → ℂ) a) (Y : 𝔤) :
    (leftOrbitTestDerivative Y f : G → ℂ) =ᶠ[𝓝 a]
      rightRegularTestEnvelopingAction (ι ((1 : ℂ) ⊗ₜ[ℝ] Y)) f := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨s, hs, ha, hinv⟩ := h
  filter_upwards [hs.mem_nhds ha] with x hx
  have h₁ : Tendsto (fun y : G => y * x) (𝓝 1) (𝓝 x) := by
    have hc : Continuous (fun y : G => y * x) := continuous_id.mul continuous_const
    simpa only [one_mul] using hc.tendsto 1
  have h₂ : Tendsto (fun y : G => x * y) (𝓝 1) (𝓝 x) := by
    have hc : Continuous (fun y : G => x * y) := continuous_const.mul continuous_id
    simpa only [mul_one] using hc.tendsto 1
  have he : (fun y => (f : G → ℂ) (y * x)) =ᶠ[𝓝 1] fun y => (f : G → ℂ) (x * y) := by
    filter_upwards [h₁.eventually (hs.mem_nhds hx), h₂.eventually (hs.mem_nhds hx)] with y hy hz
    have heq : y * (x * y) * y⁻¹ = y * x := by group
    simpa only [heq] using hinv (x * y) y hz (heq ▸ hy)
  rw [leftOrbitTestDerivative_apply, rightRegularTestEnvelopingAction_ι_tmul, one_smul]
  exact congrArg (fun D : 𝔤 →L[ℝ] ℂ => D Y) he.mfderiv_eq

/-- Evaluate right enveloping derivatives of a test at `a`. -/
def rightEnvelopingEvaluation (a : G) (f : Test) : U →ₗ[ℂ] ℂ where
  toFun u := (rightRegularTestEnvelopingAction u f : G → ℂ) a
  map_add' u v := by
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  map_smul' c u := by
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]

/-- Evaluation at `a` on a conjugation-invariant germ satisfies the twisted
trace relation with the twist `Ad(a)`. -/
def HarishChandraRadialConjugationTraceStatement : Prop :=
  have := ‹T2Space G›;
  ∀ (a : G) (f : Test), IsConjugationInvariantNear (f : G → ℂ) a →
    ∀ (Z : 𝔤ℂ) (u : U),
      rightEnvelopingEvaluation a f (ι Z * u) =
        rightEnvelopingEvaluation a f (u * ι (complexGroupAdjoint I a Z))

theorem harishChandraRadialConjugationTrace :
    HarishChandraRadialConjugationTraceStatement (E := E) (G := G) := by
  intro a f hf Z u
  induction Z using TensorProduct.inductionOn with
  | add Z W hZ hW => simp only [map_add, add_mul, mul_add, hZ, hW]
  | tmul c X =>
    let Y : 𝔤 := groupTangentConjugation I a X
    have hmove (q : Test) :
        groupDirectionalValue I X q a = (leftOrbitTestDerivative Y q : G → ℂ) a := by
      have he := groupDirectionalValue_rightTranslation I a X q.contMDiff (1 : G)
      rw [leftOrbitTestDerivative_apply]
      simpa only [one_mul, groupDirectionalValue, Y] using he
    have hcomm := LinearMap.congr_fun (leftOrbit_commute_enveloping Y u).eq.symm f
    have hloc := (rightRegularTestEnvelopingAction_eventuallyEq u
      (leftOrbit_eq_rightOrbit_near_of_invariant a f hf Y)).eq_of_nhds
    change rightEnvelopingEvaluation a f (ι (c ⊗ₜ[ℝ] X) * u) =
      rightEnvelopingEvaluation a f (u * ι (c ⊗ₜ[ℝ] Y))
    have he : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, mul_smul_comm, map_smul]
    simp only [rightEnvelopingEvaluation, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply,
      rightRegularTestEnvelopingAction_ι_tmul, hmove]
    exact congrArg (c • ·) ((congrArg (fun q : Test => (q : G → ℂ) a) hcomm).trans hloc)

end Langlands.Archimedean
