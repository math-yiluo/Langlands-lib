import Langlands.Endoscopy.SimultaneousTransfer.InversionOrbit
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Fourier inversion on the twisted torus orbital quotient -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Inversion

open MeasureTheory HarmonicAnalysis

/-- Evaluation at each element of a finite group gives a basis on its dual. -/
def synthesis (A : Type) [AddCommGroup A] [Finite A] :
    (A → ℂ) ≃ₗ[ℂ] (AddChar A ℂ → ℂ) :=
  ((AddChar.complexBasis (AddChar A ℂ)).reindex
    (AddChar.doubleDualEquiv (α := A)).symm.toEquiv).equivFun.symm

theorem synthesis_apply {A : Type} [AddCommGroup A] [Fintype A] (v : A → ℂ) (χ : AddChar A ℂ) :
    synthesis A v χ = ∑ a, v a * χ a := by
  rw [synthesis, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, Module.Basis.reindex_apply, AddChar.complexBasis_apply]
  rfl

/-- The value at the unique stable point parametrizes the stable quotient. -/
def pointEquiv : ℂ ≃ₗ[ℂ] point.Q := LinearEquiv.ofBijective point.classOf
  ⟨fun _ _ h => congrArg (point.eval ()) h, point.kernel.mkQ_surjective⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  (dg : Measure Fˣ) [dg.IsHaarMeasure]

/-- The source quotient in normalized orbital coordinates. -/
def values : (source dg).Q ≃ₗ[ℂ] (Classes F → ℂ) :=
  LinearEquiv.ofBijective (LinearMap.pi (source dg).eval) (by
    constructor
    · intro x y h
      exact (orbitalQuotient (source dg)).2 x y (congrFun h)
    · intro v
      obtain ⟨f, hf⟩ := (orbit F dg).2.2.2.2 v
      exact ⟨(source dg).classOf f, hf⟩)

/-- Transfer in orbital coordinates is Fourier synthesis scaled by `root F / 2`. -/
def transform : (diagram dg).source.Q ≃ₗ[ℂ] (diagram dg).Elliptic := by
  let := finiteClasses (F := F)
  exact (values dg).trans ((synthesis (Classes F)).trans
    ((LinearEquiv.smulOfNeZero ℂ (Datum F → ℂ) (root F / 2)
      (div_ne_zero (root_ne_zero F) (by norm_num))).trans
      (LinearEquiv.piCongrRight (fun _ : Datum F => pointEquiv))))

theorem transform_transfers : (diagram dg).Transfers (rows dg) (transform dg).toLinearMap := by
  let := finiteClasses (F := F)
  let := Fintype.ofFinite (Classes F)
  intro χ f j
  change Datum F at χ
  change SchwartzBruhat Fˣ at f
  change root F / 2 * synthesis (Classes F) (fun a => orbital dg (rep a) f) χ =
    Finsupp.linearCombination ℂ (fun a => orbital dg (rep a))
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Classes F)).symm
        (fun a => root F * factor χ (rep a) / 2)) f
  rw [synthesis_apply, Finset.mul_sum,
    Finsupp.linearCombination_eq_fintype_linearCombination_apply,
    Fintype.linearCombination_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, factor, cls_rep]
  ring

theorem transform_unique (S : (diagram dg).source.Q →ₗ[ℂ] (diagram dg).Elliptic)
    (hS : (diagram dg).Transfers (rows dg) S) : S = (transform dg).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (diagram dg).source.kernel.mkQ_surjective x
  funext χ
  apply (orbitalQuotient point).2
  rintro ⟨⟩
  let j : (rows dg χ).regular := ⟨(), Set.mem_univ _⟩
  exact (hS χ f j).trans (transform_transfers dg χ f j).symm

theorem projected_eq_top : (diagram dg).projected = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨⟨x, ?_⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i a ha
    change a = 1 at ha
    subst a
    rfl
  · intro _ i
    exact Empty.elim i
  · intro _ i
    exact Empty.elim i

theorem cuspidalTarget_eq_top : (diagram dg).cuspidalTarget = ⊤ := by
  apply top_unique
  intro x _ e _
  constructor
  · constructor <;> exact (Submodule.mem_iInf _).mpr (fun i => Empty.elim i)
  · intro a ha
    change a = 1 at ha
    subst a
    rfl

/-- The normalized finite Fourier equivalence gives simultaneous transfer in this example. -/
theorem transfer : TransferStatement := by
  intro K _ _ _ _ _ _ _ μ _
  have := finiteClasses (F := K)
  have := classes_nontrivial K
  constructor
  · obtain ⟨a, ha⟩ := exists_ne (0 : Classes K)
    obtain ⟨χ, hχ⟩ := (AddChar.exists_apply_ne_zero (a := a)).mpr ha
    exact ⟨χ, 0, fun h => hχ (by rw [h]; rfl)⟩
  refine ⟨(transform μ).toLinearMap, transform_transfers μ, transform_unique μ,
    (transform μ).injective, ?_, ?_⟩
  · rw [projected_eq_top]
    exact LinearMap.range_eq_top.mpr (transform μ).surjective
  · have h : (diagram μ).cuspidal = ⊤ := by
      apply top_unique
      intro x _
      rw [Diagram.cuspidal, Submodule.mem_iInf]
      exact fun i => Empty.elim i
    rw [h, Submodule.map_top, cuspidalTarget_eq_top]
    exact LinearMap.range_eq_top.mpr (transform μ).surjective

end Langlands.Endoscopy.SimultaneousTransfer.Inversion
