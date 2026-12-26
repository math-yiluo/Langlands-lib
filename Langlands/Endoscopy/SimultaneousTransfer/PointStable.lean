import Langlands.Endoscopy.SimultaneousTransfer.TrivialAuxiliary
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.InversionMeasures

/-! # Stable orbital integration for the point target -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.PointTarget
open MeasureTheory QuotientIntegration Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000

universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance countHaar {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [T2Space G] [Subsingleton G] :
    (Measure.count : Measure G).IsHaarMeasure :=
  { lt_top_of_isCompact := fun S _ => Measure.count_apply_lt_top.mpr S.toFinite
    open_pos := fun _ _ hS => Measure.count_ne_zero hS }

/-- The quotient and the neutral subgroup each have mass one. -/
def masses (H : Subgroup (rationalPoints (group F))) :
    OrbitMeasure (Measure.count : Measure (rationalPoints (group F))) H where
  closed := Set.Finite.isClosed (Set.toFinite _)
  dh := Measure.count
  ν := Measure.dirac (Quotient.mk _ 1)
  compat := by
    have h : H = ⊥ := eq_bot_iff.mpr (fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim _ _))
    subst H
    let dg : Measure (rationalPoints (group F)) := Measure.count
    have he : trivialQuotientMeasure dg = Measure.dirac (Quotient.mk _ 1) := by
      unfold trivialQuotientMeasure dg
      rw [Subsingleton.count_eq_dirac (1 : rationalPoints (group F)),
        Measure.map_dirac' trivialQuotientHomeomorph.symm.measurable]
      rfl
    rw [← he]
    exact (OrbitMeasure.trivial dg).compat

/-- Stable data on the identity extension, with trivial character and counting measure. -/
def stable : Stable (extension F) where
  χ := 1
  continuous := continuous_const
  action := (extension F).action
  projection := projection
  dg := Measure.count
  measures p := masses F (neutralPoints (projection p).i)
  representatives := representatives

theorem converges : (stable F).Converges := by
  intro p f
  change Integrable _ (Measure.dirac (Quotient.mk _ (1 : rationalPoints (group F))))
  exact integrable_dirac (by simp)

theorem coherent : (stable F).Coherent := by
  intro p q c x _
  obtain rfl : q = p := Subtype.ext (Subsingleton.elim _ _)
  exact ⟨ContinuousMulEquiv.refl _, fun _ => Subsingleton.elim _ _, MeasurePreserving.id _⟩

theorem central : (stable F).CentralMeasures := by
  intro p q z _
  obtain rfl : q = p := Subtype.ext (Subsingleton.elim _ _)
  exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl, MeasurePreserving.id _⟩

theorem tori : (stable F).TorusMeasures := by
  intro p q e _ _
  obtain rfl : q = p := Subtype.ext (Subsingleton.elim _ _)
  have he : e = ContinuousMulEquiv.refl _ := by
    exact ContinuousMulEquiv.ext fun a => Subtype.ext (Subsingleton.elim _ _)
  rw [he]
  exact MeasurePreserving.id _

/-- Stable target in the local coordinates of simultaneous transfer. -/
def space : StableSpace F where
  H := group F
  J := group F
  θ := twist F
  φ := twist F
  E := extension F
  S := stable F
  s := converges F
  coherent := coherent F
  central := central F
  tori := tori F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem differential (p : rationalPoints (group F)) :
    adjointDifferential (twist F) p = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  exact CategoryTheory.CartesianMonoidalCategory.toUnit_unique _ _

private theorem moving_id {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : movingDet (LinearMap.id : V →ₗ[K] V) = 1 := by
  have : Subsingleton (V ⧸ LinearMap.ker (LinearMap.id - LinearMap.id : V →ₗ[K] V)) := by
    simp
  exact LinearMap.det_eq_one_of_subsingleton _

theorem discriminant (p : rationalPoints (group F)) : sqrtDiscriminant (twist F) p = 1 := by
  unfold sqrtDiscriminant sqrtMovingDet
  rw [differential, moving_id, map_one, Real.sqrt_one, Complex.ofReal_one]

/-- Auxiliary tests satisfy the stable orbital formula by point evaluation. -/
theorem normalized (p : Regular (twist F)) (f : (extension F).testSpace (stable F).χ) :
    (stable F).normalized (converges F) p f = f.val 1 := by
  change sqrtDiscriminant (twist F) _ * (∫ q, ((extension F).restriction _ _ p _ f) q
    ∂Measure.dirac (Quotient.mk _ 1)) = _
  rw [discriminant, one_mul, integral_dirac]
  exact congrArg f.val (Subsingleton.elim _ _)

theorem orbital (p : Regular (twist F)) (f : (extension F).testSpace (stable F).χ) :
    (space F).tests.orbital p f = f.val 1 := by
  change (∑ q ∈ ({p} : Finset _), (stable F).normalized (converges F) q) f = _
  rw [Finset.sum_singleton, normalized]

/-- Constant functions are admissible tests for the trivial auxiliary character. -/
def constant (z : ℂ) : (extension F).testSpace (stable F).χ :=
  ⟨fun _ => z, IsLocallyConstant.const _, by
      intro c x
      change z = ((1 : ℂˣ)⁻¹ : ℂˣ).val * z
      rw [inv_one, Units.val_one, one_mul],
    {1}, isCompact_singleton, fun _ _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩

/-- Stable evaluation identifies the orbital quotient with scalar point tests. -/
def evaluate : (space F).tests.Q ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective ((space F).tests.eval (regular F)) (by
    constructor
    · intro x y h
      apply (orbitalQuotient (space F).tests).2
      intro p
      change Regular (twist F) at p
      rw [show p = regular F from Subtype.ext (Subsingleton.elim _ _)]
      exact h
    · intro z
      exact ⟨(space F).tests.classOf (constant F z), orbital F (regular F) (constant F z)⟩)

theorem evaluate_classOf (f : (extension F).testSpace (stable F).χ) :
    evaluate F ((space F).tests.classOf f) = f.val 1 := orbital F (regular F) f

theorem evaluate_symm (z : ℂ) : (evaluate F).symm z = (space F).tests.classOf (constant F z) :=
  (evaluate F).symm_apply_eq.mpr (evaluate_classOf F (constant F z)).symm

end Langlands.Endoscopy.SimultaneousTransfer.PointTarget
