import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Hilbert induction from a normal subgroup of finite index -/

noncomputable section

open Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piAssemble)

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) [H.Normal] (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "qmap" => QuotientGroup.mk' H

/-- The subgroup element taking the new coset representative to the translated
old representative. -/
def finiteIndexInductionCocycle (q : Q) (g : G) : H :=
  ⟨q.out * g * (q * qmap g).out⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change qmap (q.out * g * (q * qmap g).out⁻¹) = 1
    have hout (r : Q) : qmap r.out = r := QuotientGroup.out_eq' r
    simp only [map_mul, map_inv, hout, mul_inv_cancel]⟩

private theorem finiteIndexInductionCocycle_one (q : Q) : finiteIndexInductionCocycle H q 1 = 1 := by
  apply Subtype.ext
  change q.out * 1 * (q * qmap 1).out⁻¹ = 1
  simp

private theorem finiteIndexInductionCocycle_mul (q : Q) (g h : G) :
    finiteIndexInductionCocycle H q (g * h) = finiteIndexInductionCocycle H q g * finiteIndexInductionCocycle H (q * qmap g) h := by
  apply Subtype.ext
  change q.out * (g * h) * (q * qmap (g * h)).out⁻¹ =
    (q.out * g * (q * qmap g).out⁻¹) *
      ((q * qmap g).out * h * ((q * qmap g) * qmap h).out⁻¹)
  simp only [map_mul, mul_assoc, inv_mul_cancel_left]

private theorem quotientMap_subgroup (h : H) : qmap (h : G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr h.property

theorem coe_finiteIndexInductionCocycle_subgroup (q : Q) (h : H) :
    (finiteIndexInductionCocycle H q (h : G) : G) = q.out * (h : G) * q.out⁻¹ := by
  change q.out * (h : G) * (q * qmap (h : G)).out⁻¹ = _
  rw [quotientMap_subgroup, mul_one]

variable [Fintype (G ⧸ H)]

private def finiteIndexInducedOperator (π : H →* (E →L[ℂ] E)) (g : G) : P →L[ℂ] P := by
  classical
  let L (q : Q) : P →L[ℂ] E :=
    (π (finiteIndexInductionCocycle H q g)).comp
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Q => E) (q * qmap g))
  exact piAssemble (Fib := fun _ : Q => E) L

@[simp] private theorem finiteIndexInducedOperator_apply (g : G) (x : P) (q : Q) :
    finiteIndexInducedOperator H π g x q = π (finiteIndexInductionCocycle H q g) (x (q * qmap g)) :=
  rfl

/-- Induction along a normal subgroup of finite index in coordinates indexed by
the quotient. Evaluation is at the chosen representatives `Quotient.out`. -/
def finiteIndexInducedAction : G →* (P →L[ℂ] P) where
  toFun := finiteIndexInducedOperator H π
  map_one' := ContinuousLinearMap.ext fun x => PiLp.ext fun q => by
    simp only [finiteIndexInducedOperator_apply, finiteIndexInductionCocycle_one, map_one, mul_one,
      one_apply_eq_self]
  map_mul' g h := ContinuousLinearMap.ext fun x => PiLp.ext fun q => by
    simp only [mul_apply_eq_comp, finiteIndexInducedOperator_apply,
      finiteIndexInductionCocycle_mul, map_mul, mul_assoc]

/-- In the quotient coordinates, the induced action is a permutation composed
with the inducing operators of the subgroup. -/
theorem finiteIndexInducedAction_apply (g : G) (x : P) (q : Q) :
    finiteIndexInducedAction H π g x q = π (finiteIndexInductionCocycle H q g) (x (q * qmap g)) :=
  rfl

theorem inner_finiteIndexInducedAction
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x y : P) :
    ⟪finiteIndexInducedAction H π g x, finiteIndexInducedAction H π g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, finiteIndexInducedAction_apply, hunit]
  exact Equiv.sum_comp (Equiv.mulRight (qmap g)) (fun q => ⟪x q, y q⟫_ℂ)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- When the subgroup is open, induction preserves joint continuity. -/
theorem isContinuousRepresentation_finiteIndexInducedAction (hopen : IsOpen (H : Set G))
    (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (finiteIndexInducedAction H π) := by
  have hsub : Continuous fun p : H × P => finiteIndexInducedAction H π (p.1 : G) p.2 := by
    apply continuous_induced_rng.2
    refine continuous_pi fun q => ?_
    have hc : Continuous fun h : H => finiteIndexInductionCocycle H q (h : G) :=
      continuous_induced_rng.2 <| by
        simp only [Function.comp_def, coe_finiteIndexInductionCocycle_subgroup]
        exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    refine (hπ.comp ((hc.comp continuous_fst).prodMk
      ((PiLp.continuous_apply 2 _ q).comp continuous_snd))).congr fun p => ?_
    change π (finiteIndexInductionCocycle H q (p.1 : G)) (p.2 q) =
      finiteIndexInducedAction H π (p.1 : G) p.2 q
    rw [finiteIndexInducedAction_apply, quotientMap_subgroup, mul_one]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨g, x⟩ := p
  let e : H × P → G × P := Prod.map (fun h => g * (h : G)) id
  have he : IsOpenEmbedding e := ((Homeomorph.mulLeft g).isOpenEmbedding.comp
    hopen.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  have hcont : Continuous ((fun p : G × P => finiteIndexInducedAction H π p.1 p.2) ∘ e) := by
    have heq : ((fun p : G × P => finiteIndexInducedAction H π p.1 p.2) ∘ e) =
        fun p : H × P =>
          finiteIndexInducedAction H π g (finiteIndexInducedAction H π (p.1 : G) p.2) := by
      funext p
      simp only [Function.comp_apply, e, Prod.map_fst, Prod.map_snd, id, map_mul,
        mul_apply_eq_comp]
    rw [heq]
    exact (finiteIndexInducedAction H π g).continuous.comp hsub
  simpa [e] using he.continuousAt_iff.mp (hcont.continuousAt (x := ((1 : H), x)))

end Langlands.Archimedean
