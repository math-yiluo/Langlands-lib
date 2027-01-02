import Langlands.Endoscopy.GeometricTransfer.KDirectDetection
import Langlands.Endoscopy.GeometricTransfer.KContinuousTransfer

/-! # Fréchet families and inversion of simultaneous transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Langlands.GroupScheme Langlands.Analysis
open scoped CategoryTheory.MonObj Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace RealStable
variable (Y : RealStable)

theorem continuous_eval (p : Regular Y.φ) : Continuous (Y.orbital.tests.eval p) := by
  let _ := rationalPoint_locallyCompactSpace ℝ Y.J
  let _ := rationalPoint_locallyCompactSpace ℝ Y.H
  let _ := rationalPoint_t2Space ℝ Y.H
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints Y.J) 𝓘(ℝ, Y.W)
  have hc := ArchTest.auxiliary_complete Y.W Y.E.includeCenter Y.S.χ Y.E.continuous_project
  apply (Y.orbital.continuous_iff _).mpr
  exact ArchIntegrals.continuous_stable Y.S Y.W Y.k hc Y.T p

theorem hausdorff : T2Space Y.SI := by
  let f : Y.SI → Regular Y.φ → ℂ := fun y p => Y.orbital.tests.eval p y
  apply T2Space.of_injective_continuous (f := f) _ (continuous_pi fun p => Y.continuous_eval p)
  intro y z he
  obtain ⟨a, rfl⟩ := Y.orbital.proj_surjective y
  obtain ⟨b, rfl⟩ := Y.orbital.proj_surjective z
  exact (Y.orbital.tests.classOf_eq_iff a b).mpr (congrFun he)

end RealStable

namespace KOrbital
attribute [local instance] indexFintype
variable {K : MW.KSpace} (C : Data K)

/-- Independent stage choices for the finitely many source components. -/
def stages : FrechetStages.{0,0} (I C) := by
  let n := (exists_surjective_nat (K.family.Index → ℕ)).choose
  have hn : Function.Surjective n := (exists_surjective_nat (K.family.Index → ℕ)).choose_spec
  let V (k : ℕ) (i : K.family.Index) := (C i).stages.E (n k i)
  refine {
    E := fun k => ∀ i, V k i
    map := fun k => (equiv C).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => ((C i).stages.quotient.map (n k i)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := V k) i)))
    covers := ?_ }
  intro x
  choose a f hf using fun i => (C i).stages.quotient.covers (equiv C x i)
  obtain ⟨k, rfl⟩ := hn a
  refine ⟨k, f, (equiv C).symm_apply_eq.mpr ?_⟩
  exact funext hf

end KOrbital

namespace KDiagram
open KOrbital
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {L : ∀ e, I C →L[ℂ] (Z.upper e).SI}

theorem rowSpan_continuous {f : Z.EllipticTests →ₗ[ℂ] ℂ} (hf : f ∈ Z.rowSpan) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, a, p, rfl⟩ := hx
    exact ((Z.stable i).continuous_eval p).comp (Z.occurrenceMap a).continuous
  | zero => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | smul c _ _ h => exact h.const_smul c

/-- The recovered evaluation is a transpose of a continuous form in the
span of evaluations through occurrences. -/
theorem ParabolicRows.transpose_eval {R : ∀ e i, (C i).Rows (Z.upper e).E} {G : Layers Z.diagram}
    {A : Z.ParabolicRows G R} {D : Z.SourceRows} {q : Column K}
    (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) (hq : q ∈ A.detectable D) :
    ∃ f : Z.EllipticTests →L[ℂ] ℂ, f.toLinearMap ∈ Z.rowSpan ∧
      (KOrbital.invariant C).tests.eval q = (f.comp (Z.tests L)).toLinearMap := by
  obtain ⟨f, hf, he⟩ := ParabolicRows.formula ht hq
  exact ⟨⟨f, rowSpan_continuous hf⟩, hf, LinearMap.ext he⟩

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [FirstCountableTopology X] [CompleteSpace X]
  [T2Space X] [LocallyConvexSpace ℝ X] [ContinuousSMul ℝ X]

/-- The inverse is continuous on every Fréchet family in the image. All
members of the family lift to one product of raw test stages. -/
theorem continuous_of_transfer (hi : Function.Injective (Z.tests L)) (T : X →ₗ[ℂ] I C)
    (h : Continuous (Z.tests L ∘ T)) :
    Continuous T ∧ ∃ n, ∀ x, ∃ y, (stages C).map n y = T x := by
  let _ : ∀ e, T2Space (Z.upper e).SI := fun e => (Z.upper e).hausdorff
  apply (stages C).continuous_of_closed T
  intro n
  simp_rw [← hi.eq_iff]
  exact isClosed_eq (h.comp continuous_fst)
    (((Z.tests L).continuous.comp ((stages C).map n).continuous).comp continuous_snd)

/-- A continuous family in the projected image has a unique linear lift,
which is continuous and takes values in the image of a single stage. -/
theorem lift_projected (im : Z.diagram.Image (Z.tests L).toLinearMap)
    (F : X →L[ℂ] Z.EllipticTests) (hf : ∀ x, F x ∈ Z.projectedTests) :
    ∃ T : X →L[ℂ] I C, (Z.tests L).comp T = F ∧
      (∃ n, ∀ x, ∃ y, (stages C).map n y = T x) ∧
      ∀ U : X →ₗ[ℂ] I C, (Z.tests L).toLinearMap.comp U = F.toLinearMap → U = T.toLinearMap := by
  let e := LinearEquiv.ofInjective (Z.tests L).toLinearMap im.1
  have hm : ∀ x, F x ∈ LinearMap.range (Z.tests L).toLinearMap := by
    rw [im.2.1]
    exact hf
  let T := e.symm.toLinearMap.comp (F.toLinearMap.codRestrict _ hm)
  have he (x : X) : Z.tests L (T x) = F x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨F x, hm x⟩)
  obtain ⟨hc, hn⟩ := continuous_of_transfer (Z := Z) (L := L) im.1 T
    (F.continuous.congr fun x => (he x).symm)
  refine ⟨⟨T, hc⟩, ContinuousLinearMap.ext he, hn, fun U hu => ?_⟩
  exact LinearMap.ext fun x => im.1 ((LinearMap.congr_fun hu x).trans (he x).symm)

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
