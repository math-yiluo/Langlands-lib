import Langlands.Endoscopy.LieTrace.UnfoldedWeyl

/-! # Two orbital variables and the volume of the intermediate quotient -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open MeasureTheory QuotientIntegration SimultaneousTransfer
open scoped LieKernel.Instances CompactlySupported
universe u

section
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {A T : Subgroup Γ}

/-- Pull both orbital variables back along `A \ Γ → T \ Γ`. -/
def pullPair (h : A ≤ T) (f : LeftQuotient T × LeftQuotient T → ℂ) :
    LeftQuotient A × LeftQuotient A → ℂ :=
  f ∘ Prod.map (leftQuotientProjection h) (leftQuotientProjection h)

/-- Arthur's relative cutoff, evaluated on a representative of the intermediate quotient. -/
def relativeCutoff (A T : Subgroup Γ) (U : Set (LeftQuotient A)) (x y : Γ)
    (q : LeftQuotient (A.subgroupOf T)) : ℝ :=
  U.indicator (fun _ => (1 : ℝ)) (leftQuotientMap A (x⁻¹ * q.out.val * y))

/-- Multiply by the subgroup average of a compactly supported lift. -/
def withOrbitWeight (T : Subgroup Γ) [MeasurableSpace T] (dt : Measure T)
    (b : C_c(Γ, ℝ)) (f : LeftQuotient T × LeftQuotient T → ℂ)
    (p : LeftQuotient T × LeftQuotient T) : ℂ := f p * torusWeight T dt b p
end

/-- With a compact intermediate quotient, an unweighted double integral scales
by its squared mass. The double integral with the truncation average scales by
its mass, since one integration is already present in the weight. -/
def OrbitStagesStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dg : Measure Γ} [dg.IsHaarMeasure] {A T : Subgroup Γ} [SecondCountableTopology T]
    (h : A ≤ T) (m : OrbitMeasure dg A) (n : OrbitMeasure dg T)
    (r : OrbitMeasure n.dh (A.subgroupOf T)),
    MeasurePreserving (Subgroup.subgroupOfEquivOfLe h) r.dh m.dh →
      (∀ b : C_c(Γ, ℝ), ∀ U : Set (LeftQuotient A), IsCutoffLift A m.dh U b →
        A ≤ Subgroup.center Γ → ∀ x y : Γ,
          Integrable (relativeCutoff A T U x y) r.ν ∧
          torusWeight T n.dh b (Quotient.mk _ x, Quotient.mk _ y) =
            ∫ q, relativeCutoff A T U x y q ∂r.ν) ∧
      (IsCompact (Set.univ : Set (LeftQuotient (A.subgroupOf T))) →
        let c := (r.ν.real Set.univ : ℂ)
        let μ₁ := m.ν.prod m.ν
        let μ₂ := n.ν.prod n.ν
        (∀ f : LeftQuotient T × LeftQuotient T → ℂ, Integrable f μ₂ →
          Integrable (pullPair h f) μ₁ ∧ (∫ p, pullPair h f p ∂μ₁) = c ^ 2 * ∫ p, f p ∂μ₂) ∧
        ∀ (b : C_c(Γ, ℝ)) (f : LeftQuotient T × LeftQuotient T → ℂ), Continuous f →
          HasCompactSupport f →
          Integrable (withOrbitWeight A m.dh b (pullPair h f)) μ₁ ∧
          Integrable (withOrbitWeight T n.dh b f) μ₂ ∧
          (∫ p, withOrbitWeight A m.dh b (pullPair h f) p ∂μ₁) =
            c * ∫ p, withOrbitWeight T n.dh b f p ∂μ₂)

end Langlands.Endoscopy.LieTrace
