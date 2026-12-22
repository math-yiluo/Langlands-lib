import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChartDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylComponents

/-! # Smooth Whittaker comparison from the full and connected Weyl integrals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive MeasureTheory Filter _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G} {U : Subgroup H} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}
  {p : ℂ → P.ComplexDual} {r C : ℂ → ℂ} {V : Set ℂ} {s : ℂ} {x : P.ComplexDual}

/-- The unnormalized family evaluated on the actual quotient of the two
ambient radicals. The output is recorded pointwise in the inducing space. -/
def IntegralOn (c : Component H G) (P Q : ParabolicPair R)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual)
    (D : Option (σ.Space →L[ℂ] σ.Space)) (a : G)
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) a)]
    (μ : Measure (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) a))
    (T : c.induced P σ x D → G → σ.Space) : Prop :=
  ∀ F g, IntegralAt ((radical P).map c.inc) ((radical Q).map c.inc) a μ F.val g (T F g)

omit [TopologicalSpace G] in
private theorem IntegralAt.value_map {M N : Subgroup G} {a g : G}
    [MeasurableSpace (WeylQuotient M N a)] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : G → E} {y : E}
    (e : X ≃ᵐ WeylQuotient M N a) (h : IntegralAt M N a (μ.map e) F g y)
    (f : X → E) (hf : ∀ k : WeylQuotient M N a → E,
      (∀ n : N, k (Quotient.mk _ n) = F (g * (n : G)⁻¹ * a)) → ∀ t, k (e t) = f t) :
    y = ∫ t, f t ∂μ := by
  obtain ⟨k,hk,_,hy⟩ := h
  rw [← hy, integral_map_equiv]
  exact integral_congr_ae (Eventually.of_forall (hf k hk))

variable [MeasurableSpace H] {a a' : JacquetCell U} {hp : ∀ z, c.FlatAt σ D (p z)}

section Ordinary
variable {w : WeylLift P Q} {E : Option ((w.act σ).Space →L[ℂ] (w.act σ).Space)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep))]
    {μ : Measure w.domain}

theorem IntegralOn.restrict {T : w.Operator σ x}
    {T' : (c.induction P σ x D).IntertwiningMap (c.induction Q (w.act σ) (w.parameter x) E)}
    (h : c.IntegralOn P Q σ x D (c.inc w.rep) (μ.map (c.domainInc w)) (fun F => (T' F).val))
    (hT : w.Realizes μ T) (F : c.induced P σ x D) :
    c.res _ E false (T' F) = T (c.res _ D false F) := by
  apply Subtype.ext
  funext g
  refine (IntegralAt.value_map (μ := μ) (c.domainInc w).toMeasurableEquiv
    (h F (c.chart false g)) (w.kernel (c.res _ D false F) g) ?_).trans (hT _ g).2
  intro k hk q
  induction q using Quotient.inductionOn with
  | _ n =>
    change k (Quotient.mk _ (c.onRadical (radical Q) n)) = _
    rw [hk, WeylLift.kernel_mk, res_apply, chart_mul, chart_mul, map_inv]
    rfl

variable {ω : Module.Dual ℂ σ.Space} {ω' : Module.Dual ℂ (w.act σ).Space}
    {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)}
    {Φ' : ∀ y, Whittaker.functionals U χ (Ind Q (w.act σ) y)}
    {Ψ : c.FullForms χ σ D} {Ψ' : c.FullForms χ (w.act σ) E}
    {ht : ∀ z, c.FlatAt (w.act σ) E (w.parameter (p z))}
    {J N : ∀ z, w.Operator σ (p z)}
    {J' N' : ∀ z, (c.induction P σ (p z) D).IntertwiningMap
      (c.induction Q (w.act σ) (w.parameter (p z)) E)}

theorem JacquetPair.whittaker_of_integrals (h : c.JacquetPair a χ σ ω D Φ Ψ)
    (h' : c.JacquetPair a' χ (w.act σ) ω' E Φ' Ψ') (hl : ParameterLine p) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hc : w.Chamber σ p J N (fun z => Φ (p z)) (fun z => Φ' (w.parameter (p z))) C r s V)
    (hh : w.HilbertTests σ p J N V) (hv : IsPreconnected V) (hz : 0 ∈ V)
    (hr : ChartRegularity hp ht J' N' r V)
    (hn : Continuous[c.topology σ (p 0) D, inferInstance] (fun F =>
      Q.normalizedInductionEmbed (w.act σ) (w.parameter (p 0)) (c.res _ E false (N' 0 F))))
    (hi : ∀ᶠ z in 𝓝[≠] s, w.Realizes μ (J z) ∧ c.IntegralOn P Q σ (p z) D
      (c.inc w.rep) (μ.map (c.domainInc w)) (fun F => (J' z F).val)) :
    (Ψ' (w.parameter (p 0))).val.comp (N' 0).toLinearMap = (Ψ (p 0)).val := by
  have hw := hc.line_whittaker hh hv hz hσ ha (h.connected.line_of_smooth hl hσ h.inducing)
    (h'.connected.line_of_smooth (hl.weyl w) (w.act_unitary hσ) h'.inducing)
  rw [h.eq_pull, h'.eq_pull]
  apply c.pull_whittaker D E hw (N' 0)
  exact hr.restrict_smooth hc hh hv hz hσ (SourceChart.ordinary hp false) false hn
    (hi.mono fun _ hi' => hi'.2.restrict hi'.1)

end Ordinary

section Exceptional
variable [IsTopologicalGroup G] {e : c.Outer P S} {w : WeylLift S Q}
    {E : Option ((w.act (e.act σ)).Space →L[ℂ] (w.act (e.act σ)).Space)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    [BorelSpace (WeylQuotient ((radical P).map c.inc) ((radical Q).map c.inc) (c.inc w.rep * c.ε))]
    {μ : Measure w.domain}

theorem IntegralOn.restrict_outer {T : w.Operator (e.act σ) (e.parameter x)}
    {T' : (c.induction P σ x D).IntertwiningMap
      (c.induction Q (w.act (e.act σ)) (w.parameter (e.parameter x)) E)}
    (h : c.IntegralOn P Q σ x D (c.inc w.rep * c.ε) (μ.map (domainOuter e w)) (fun F => (T' F).val))
    (hT : w.Realizes μ T) (F : c.induced P σ x D) :
    c.res _ E false (T' F) = T (e.translated σ x D F) := by
  apply Subtype.ext
  funext g
  refine (IntegralAt.value_map (μ := μ) (domainOuter e w).toMeasurableEquiv
    (h F (c.chart false g)) (w.kernel (e.translated σ x D F) g) ?_).trans (hT _ g).2
  intro k hk q
  induction q using Quotient.inductionOn with
  | _ n =>
    change k (Quotient.mk _ (c.onRadical (radical Q) n)) = _
    rw [hk, WeylLift.kernel_mk]
    change _ = F.val (c.chart false (g * (n : H)⁻¹ * w.rep) * c.ε)
    rw [chart_mul, chart_mul, map_inv, mul_assoc _ _ c.ε]
    rfl

variable
    {ωε : Module.Dual ℂ (e.act σ).Space} {ωw : Module.Dual ℂ (w.act (e.act σ)).Space}
    {Φε : ∀ x, Whittaker.functionals U χ (Ind S (e.act σ) x)}
    {Φw : ∀ x, Whittaker.functionals U χ (Ind Q (w.act (e.act σ)) x)}
    {Ψε : c.FullForms χ (e.act σ) D} {Ψw : c.FullForms χ (w.act (e.act σ)) E}
    {ht : ∀ z, c.FlatAt (w.act (e.act σ)) E (w.parameter (e.parameter (p z)))}
    {J N : ∀ z, w.Operator (e.act σ) (e.parameter (p z))}
    {J' N' : ∀ z, (c.induction P σ (p z) D).IntertwiningMap
      (c.induction Q (w.act (e.act σ)) (w.parameter (e.parameter (p z))) E)}

theorem JacquetPair.exceptional_of_integrals (h : c.JacquetPair a χ (e.act σ) ωε D Φε Ψε)
    (h' : c.JacquetPair a' χ (w.act (e.act σ)) ωw E Φw Ψw) (hl : ParameterLine p) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act (e.act σ)).action Q.zeroLevi.maximalCompact)
    (hc : w.Chamber (e.act σ) (fun z => e.parameter (p z)) J N
      (fun z => Φε (e.parameter (p z))) (fun z => Φw (w.parameter (e.parameter (p z)))) C r s V)
    (hh : w.HilbertTests (e.act σ) (fun z => e.parameter (p z)) J N V)
    (hv : IsPreconnected V) (hz : 0 ∈ V) (hr : ChartRegularity hp ht J' N' r V)
    (hn : Continuous[c.topology σ (p 0) D, inferInstance] (fun F =>
      Q.normalizedInductionEmbed (w.act (e.act σ)) (w.parameter (e.parameter (p 0)))
        (c.res _ E false (N' 0 F))))
    (hi : ∀ᶠ z in 𝓝[≠] s, w.Realizes μ (J z) ∧ c.IntegralOn P Q σ (p z) D
      (c.inc w.rep * c.ε) (μ.map (domainOuter e w)) (fun F => (J' z F).val)) :
    (Ψw (w.parameter (e.parameter (p 0)))).val.comp (N' 0).toLinearMap =
      (Ψε (e.parameter (p 0))).val.comp (e.left σ (p 0) D).toLinearMap := by
  have hu : (e.act σ).IsUnitary := fun m => hσ (e.levi m)
  have hp' := e.parameterLine hl
  have hw := hc.line_whittaker hh hv hz hu ha (h.connected.line_of_smooth hp' hu h.inducing)
    (h'.connected.line_of_smooth (hp'.weyl w) (w.act_unitary hu) h'.inducing)
  rw [h.eq_pull, h'.eq_pull]
  apply e.exceptional D E hw (N' 0)
  intro F
  rw [← e.translated_eq]
  exact hr.restrict_smooth hc hh hv hz hσ (SourceChart.outer hp e hσ) false hn
    (hi.mono fun _ hi' => hi'.2.restrict_outer hi'.1) F

end Exceptional
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
