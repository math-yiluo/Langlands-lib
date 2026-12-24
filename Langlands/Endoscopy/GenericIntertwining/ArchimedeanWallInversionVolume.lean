import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCartanVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReverseDilation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementTopology
import Langlands.Representation.RealReductive.ParabolicRefinementNilradical

/-! # Wall quotient volume in inversion-space coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.Shimura
open _root_.MeasureTheory _root_.MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)

include h in
theorem inner_le : T.nilradical ≤ Q.nilradical := by
  rw [← h.nil, L.refinement_nilradical]
  exact le_sup_left

include h h' hw in
theorem inner_le_reverse : T.nilradical ≤ w.reverseSpace := by
  intro X hX
  refine ⟨h.inner_le hX, ?_⟩
  change R.ad w.rep⁻¹ X ∈ P.oppositeNilradical
  rw [hw, inv_one, R.ad_one, ← P.nilradical_oppositePair]
  let Y : P.nilradical := ⟨_, h'.inner_le (cartanLinear T ⟨X, hX⟩).property⟩
  have he : (cartanLinear P Y : 𝔸) = X := by
    change -R.dagger (-L.zeroLevi.dagger X) = X
    rw [L.zeroLevi_dagger, show R.dagger (-R.dagger X) = -R.dagger (R.dagger X) from
      R.dagger.linear.map_neg _, R.dagger.apply_apply, neg_neg]
  exact he ▸ (cartanLinear P Y).property

private theorem exp_inclusion (X : T.nilradical) :
    (w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives))
      (Submodule.inclusion (h.inner_le_reverse h' hw) X) =
      h.quotientHomeo h' hw (T.nilradicalExpHomeomorph X) := by
  let Y := Submodule.inclusion (h.inner_le_reverse h' hw) X
  change (Quotient.mk _ (w.reverseExpHomeomorph Y).val : w.domain) = Quotient.mk _
    (⟨(T.nilradicalExpHomeomorph X).val.val, h.inner (T.nilradicalExpHomeomorph X).property⟩ : radical Q)
  apply congrArg (fun n : radical Q => (Quotient.mk _ n : w.domain))
  apply Subtype.ext
  apply R.toUnits_injective
  rw [w.toUnits_reverseExpHomeomorph, ← L.zeroLevi_toUnits_apply,
    T.toUnits_nilradicalExpHomeomorph]
  rfl

include h h' hw in
theorem inner_eq_reverse : T.nilradical = w.reverseSpace := by
  refine le_antisymm (h.inner_le_reverse h' hw) ?_
  intro Y hY
  let f := w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives)
  obtain ⟨X, hX⟩ := (T.nilradicalExpHomeomorph.trans (h.quotientHomeo h' hw)).surjective (f ⟨Y, hY⟩)
  have he : Submodule.inclusion (h.inner_le_reverse h' hw) X = ⟨Y, hY⟩ :=
    f.injective ((h.exp_inclusion h' hw X).trans hX)
  exact (show (X : 𝔸) = Y from congrArg Subtype.val he) ▸ X.property

/-- The inner basis on the Lie algebra of the inversion subgroup. -/
def inversionBasis (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
    {d : ℕ} (b : Module.Basis (Fin d) ℝ T.nilradical) : Module.Basis (Fin d) ℝ w.reverseSpace :=
  b.map (LinearEquiv.ofEq _ _ (h.inner_eq_reverse h' hw))

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ T.nilradical)

theorem inversionBasis_coe (j : Fin d) : (h.inversionBasis h' hw b j : 𝔸) = b j := by
  rw [inversionBasis, Module.Basis.map_apply]
  rfl

theorem exp_inversionBasis (x : Fin d → ℝ) :
    (w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives))
      ((h.inversionBasis h' hw b).equivFun.symm x) = h.quotientHomeo h' hw (expChart T b x) := by
  rw [inversionBasis, Module.Basis.map_equivFun]
  exact h.exp_inclusion h' hw (b.equivFun.symm x)

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace w.reverseSpace] [BorelSpace w.reverseSpace]

theorem quotient_expVolume (r : ENNReal) :
    h.quotientMeasure h' hw (r • expVolume T b) =
      (r • volume.map (h.inversionBasis h' hw b).equivFun.symm).map
        (w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives)) := by
  let f := w.reverseExpHomeomorph.trans (w.complementHomeomorph w.hasOppositeRepresentatives)
  have hf : Measurable (h.inversionBasis h' hw b).equivFun.symm :=
    (h.inversionBasis h' hw b).equivFun.symm.toContinuousLinearEquiv.continuous.measurable
  rw [quotientMeasure, expVolume, Measure.map_smul _ (h.quotientHomeo h' hw).measurable.aemeasurable,
    Measure.map_smul _ f.measurable.aemeasurable,
    Measure.map_map (h.quotientHomeo h' hw).measurable (expChart T b).measurable,
    Measure.map_map f.measurable hf]
  exact congrArg (fun g : (Fin d → ℝ) → w.domain => r • volume.map g)
    (funext fun x => (h.exp_inversionBasis h' hw b x).symm)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines
