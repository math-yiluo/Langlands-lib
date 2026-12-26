import Langlands.Endoscopy.SimultaneousTransfer.InversionSource

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion
open MeasureTheory HarmonicAnalysis Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000

variable {F : Type} [Field F] [CharZero F]

/-- A regular representative on the group scheme for each rational class. -/
def rationalRep (a : Classes F) : Regular (twist F) := regularPoint (scalar.symm (rep a))

@[simp] theorem scalar_rep (a : Classes F) : scalar (rationalRep a).val = rep a :=
  scalar.apply_symm_apply _

theorem unique_rep (p : Regular (twist F)) :
    ∃! a, (rationalTwist (twist F)).IsConjugate ⊤ p.val (rationalRep a).val := by
  simp only [rational_conjugate_iff, scalar_rep, cls_rep]
  exact ⟨_, rfl, fun _ e => e.symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

abbrev rationalTests := (rationalSource dg).tests (converges dg)

theorem eval_rep (f : SchwartzBruhat (rationalPoints (torus F))) (a : Classes F) :
    (rationalTests dg).eval (rationalRep a) ((rationalTests dg).classOf f) =
      orbital dg (rep a) (scalarTests f) := by
  change (rationalSource dg).normalized _ _ _ = _
  rw [normalized_eq, scalar_rep]

/-- Evaluation of rational-point orbital classes at the square-class representatives. -/
def rationalValues : (rationalTests dg).Q ≃ₗ[ℂ] (Classes F → ℂ) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun a => (rationalTests dg).eval (rationalRep a))) (by
    constructor
    · intro x y h
      obtain ⟨f, rfl⟩ := (rationalTests dg).kernel.mkQ_surjective x
      obtain ⟨g, rfl⟩ := (rationalTests dg).kernel.mkQ_surjective y
      apply ((rationalTests dg).classOf_eq_iff _ _).mpr
      intro p
      change Regular (twist F) at p
      change SchwartzBruhat (rationalPoints (torus F)) at f g
      change (rationalSource dg).normalized _ p f = (rationalSource dg).normalized _ p g
      rw [normalized_eq, normalized_eq, (orbit F dg).2.2.1 (scalar p.val),
        ← eval_rep, ← eval_rep]
      exact congrFun h _
    · intro v
      obtain ⟨f, hf⟩ := (orbit F dg).2.2.2.2 v
      refine ⟨(rationalTests dg).classOf (scalarTests.symm f), ?_⟩
      funext a
      rw [LinearMap.pi_apply, eval_rep, LinearEquiv.apply_symm_apply]
      exact congrFun hf a)

/-- Change from the quotient by all rational orbital tests to the quotient in scalar coordinates. -/
def scalarQuotient : (rationalTests dg).Q ≃ₗ[ℂ] (source dg).Q :=
  (rationalValues dg).trans (values dg).symm

theorem scalarQuotient_classOf (f : SchwartzBruhat (rationalPoints (torus F))) :
    scalarQuotient dg ((rationalTests dg).classOf f) = (source dg).classOf (scalarTests f) := by
  apply (values dg).injective
  rw [scalarQuotient, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext a
  exact eval_rep dg f a

/-- Keep the point endoscopic tests and use the full rational source. -/
def rationalDiagram : Diagram.{0,0,0} :=
  { diagram dg with source := rationalTests dg, constant := fun i => nomatch i }

/-- The coefficient at a representative uses the actual component index. -/
def rationalRows : (rationalDiagram dg).Rows := fun χ =>
  { regular := Set.univ
    coeff := fun _ => ∑ᶠ a : Classes F, Finsupp.single (rationalRep a)
      (sqrtDiscriminant (twist F) 1 * factor χ (scalar (rationalRep a).val) *
        ((rationalSource dg).index (rationalRep a) : ℂ)⁻¹) }

theorem rational_row (χ : Datum F) (j : (rationalRows dg χ).regular)
    (f : SchwartzBruhat (rationalPoints (torus F))) :
    (rationalRows dg χ).row j f = root F * ∑ᶠ a : Classes F,
      factor χ (rep a) * (rationalSource dg).fullIntegral (rationalRep a) f := by
  let := finiteClasses (F := F)
  let := Fintype.ofFinite (Classes F)
  unfold Matching.row rationalRows
  dsimp only
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
    LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul,
    discriminant, scalar_rep, ← Source.inv_index_mul_normalized _ centralizerIndex (converges dg),
    mul_assoc, mul_assoc]
  rfl

/-- Simultaneous transfer on the rational source quotient. -/
def rationalTransform : (rationalDiagram dg).source.Q ≃ₗ[ℂ] (rationalDiagram dg).Elliptic :=
  (scalarQuotient dg).trans (transform dg)

theorem rational_transfers :
    (rationalDiagram dg).Transfers (rationalRows dg) (rationalTransform dg).toLinearMap := by
  intro χ f j
  change Datum F at χ
  change SchwartzBruhat (rationalPoints (torus F)) at f
  change point.eval j.val (transform dg (scalarQuotient dg ((rationalTests dg).classOf f)) χ) = _
  rw [scalarQuotient_classOf, transform_full, rational_row]
  simp_rw [fullIntegral_eq, scalar_rep]
  rfl

theorem rational_unique (S : (rationalDiagram dg).source.Q →ₗ[ℂ] (rationalDiagram dg).Elliptic)
    (h : (rationalDiagram dg).Transfers (rationalRows dg) S) :
    S = (rationalTransform dg).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (rationalDiagram dg).source.kernel.mkQ_surjective x
  funext χ
  apply (orbitalQuotient point).2
  rintro ⟨⟩
  let j : (rationalRows dg χ).regular := ⟨(), Set.mem_univ _⟩
  exact (h χ f j).trans (rational_transfers dg χ f j).symm

theorem rational_transfer : NonarchimedeanStatement (rationalDiagram dg) (rationalRows dg) := by
  refine ⟨(rationalTransform dg).toLinearMap, rational_transfers dg, rational_unique dg,
    (rationalTransform dg).injective, ?_, ?_⟩
  · have hp : (rationalDiagram dg).projected = ⊤ := projected_eq_top dg
    rw [hp]
    exact LinearMap.range_eq_top.mpr (rationalTransform dg).surjective
  · have hc : (rationalDiagram dg).cuspidal = ⊤ := by
      apply top_unique
      intro x _
      rw [Diagram.cuspidal, Submodule.mem_iInf]
      exact fun i => Empty.elim i
    have ht : (rationalDiagram dg).cuspidalTarget = ⊤ := cuspidalTarget_eq_top dg
    rw [hc, Submodule.map_top, ht]
    exact LinearMap.range_eq_top.mpr (rationalTransform dg).surjective

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
