import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFullJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

/-! # Comparing the Jacquet families on the orthogonal inductions -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G} {U : Subgroup H} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}
  {p : ℂ → P.ComplexDual} {ν : P.ComplexDual}

theorem Reflects.onto (hr : c.Reflects σ D) (x : P.ComplexDual) :
    Function.Surjective (c.res (P.normalizedInductionSmooth σ x) D false) := by
  cases D with
  | none =>
    intro f
    obtain ⟨F, hF⟩ := (c.independent _).surjective (fun _ => f)
    exact ⟨F, congrFun hF false⟩
  | some A => exact (c.stable ((hr A rfl).2 x)).surjective

abbrev FullForms (c : Component H G) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (D : Option (σ.Space →L[ℂ] σ.Space)) :=
  ∀ x, Whittaker.functionals (U.map c.inc) (c.imageCharacter χ) (c.induction P σ x D)

variable [MeasurableSpace H] {a a' : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)} {Ψ : c.FullForms χ σ D}

/-- The two Jacquet families have the same inducing distribution and integral
coordinates. Their relationship is a consequence of the continuation properties. -/
structure JacquetPair (c : Component H G) (a : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
    (D : Option (σ.Space →L[ℂ] σ.Space))
    (Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)) (Ψ : c.FullForms χ σ D) : Prop where
  charts : c.Reflects σ D
  inducing : SmoothWhittaker a χ σ ω
  connected : EntireJacquet a χ σ ω Φ
  full : c.FullJacquet a χ σ ω D Ψ

theorem JacquetPair.eq_pull (h : c.JacquetPair a χ σ ω D Φ Ψ) : Ψ = fun x => c.pull D (Φ x) :=
  h.full.eq_pull h.charts h.connected

theorem JacquetPair.nonzero (h : c.JacquetPair a χ σ ω D Φ Ψ) (x : P.ComplexDual)
    (hx : Φ x ≠ 0) : Ψ x ≠ 0 := by
  rw [h.eq_pull]
  intro he
  apply hx
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨F, rfl⟩ := h.charts.onto x f
  exact LinearMap.congr_fun (congrArg Subtype.val he) F

theorem exists_jacquetPair [BorelSpace H] {B : ParabolicPair R}
    (h : CuspidalJacquetExistence.{u,v,b}) (hc : GenericCell B P a χ)
    (hP : P.IsCuspidal) (hσ : σ.IsUnitary) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hω : SmoothWhittaker a χ σ ω) (hr : c.Reflects σ D) :
    ∃ Φ Ψ, c.JacquetPair a χ σ ω D Φ Ψ ∧ ∀ x, Ψ x ≠ 0 := by
  obtain ⟨Φ, hΦ, hn⟩ := h B P a χ σ ω hc hP hσ hd hω
  have hp : c.JacquetPair a χ σ ω D Φ (fun x => c.pull D (Φ x)) :=
    ⟨hr, hω, hΦ, c.fullJacquet_pull D hΦ⟩
  exact ⟨_, _, hp, fun x => hp.nonzero x (hn x)⟩

variable {C r : ℂ → ℂ} {s : ℂ} {V : Set ℂ}

section Ordinary
variable {w : WeylLift P Q} {D' : Option ((w.act σ).Space →L[ℂ] (w.act σ).Space)}
  {ω' : Module.Dual ℂ (w.act σ).Space} {Φ' : ∀ x, Whittaker.functionals U χ (Ind Q (w.act σ) x)}
  {Ψ' : c.FullForms χ (w.act σ) D'}

theorem JacquetPair.lift_iff (h : c.JacquetPair a χ σ ω D Φ Ψ)
    (h' : c.JacquetPair a' χ (w.act σ) ω' D' Φ' Ψ')
    (T : w.Operator σ ν) (ht : c.Compatible D D' T.toLinearMap) :
    (Ψ' (w.parameter ν)).val.comp (lift T ht).toLinearMap = (Ψ ν).val ↔
      w.WhittakerEquation σ ν T (Φ ν) (Φ' (w.parameter ν)) := by
  rw [h.eq_pull, h'.eq_pull]
  refine ⟨fun he => ?_, fun he => c.pull_whittaker D D' he _ (fun F => res_lift T ht F false)⟩
  apply LinearMap.ext
  intro f
  obtain ⟨F, rfl⟩ := h.charts.onto ν f
  have hf := LinearMap.congr_fun he F
  change (Φ' (w.parameter ν)).val (c.res _ D' false (lift T ht F)) = (Φ ν).val _ at hf
  rw [res_lift] at hf
  exact hf

theorem JacquetPair.whittaker {J N : ∀ z, w.Operator σ (p z)}
    (h : c.JacquetPair a χ σ ω D Φ Ψ) (h' : c.JacquetPair a' χ (w.act σ) ω' D' Φ' Ψ')
    (hp : ParameterLine p) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hc : w.Chamber σ p J N (fun z => Φ (p z)) (fun z => Φ' (w.parameter (p z))) C r s V)
    (ht : w.HilbertTests σ p J N V) (hv : IsPreconnected V) (hz : 0 ∈ V)
    (hn : c.Compatible D D' (N 0).toLinearMap) :
    (Ψ' (w.parameter (p 0))).val.comp (lift (N 0) hn).toLinearMap = (Ψ (p 0)).val :=
  (h.lift_iff h' (N 0) hn).mpr (hc.line_whittaker ht hv hz hσ ha
    (h.connected.line_of_smooth hp hσ h.inducing)
    (h'.connected.line_of_smooth (hp.weyl w) (w.act_unitary hσ) h'.inducing))

end Ordinary

section Exceptional
variable [IsTopologicalGroup G] {e : c.Outer P S} {w : WeylLift S Q}
  {ωε : Module.Dual ℂ (e.act σ).Space} {ωw : Module.Dual ℂ (w.act (e.act σ)).Space}
  {Φε : ∀ x, Whittaker.functionals U χ (Ind S (e.act σ) x)}
  {Φw : ∀ x, Whittaker.functionals U χ (Ind Q (w.act (e.act σ)) x)}
  {Ψε : c.FullForms χ (e.act σ) none} {Ψw : c.FullForms χ (w.act (e.act σ)) none}

omit [IsTopologicalGroup G] [MeasurableSpace H] in
theorem Outer.parameterLine (e : c.Outer P S) (hp : ParameterLine p) :
    ParameterLine (fun z => e.parameter (p z)) := by
  obtain ⟨x, d, rfl⟩ := hp
  exact ⟨e.parameter x, e.parameter d, rfl⟩

theorem JacquetPair.liftOuter_iff (h : c.JacquetPair a χ (e.act σ) ωε none Φε Ψε)
    (h' : c.JacquetPair a' χ (w.act (e.act σ)) ωw none Φw Ψw)
    (T : w.Operator (e.act σ) (e.parameter ν)) :
    (Ψw (w.parameter (e.parameter ν))).val.comp
        (liftOuter e T (c.compatible_none none T.toLinearMap)).toLinearMap =
      (Ψε (e.parameter ν)).val.comp (e.left σ ν none).toLinearMap ↔
        w.WhittakerEquation (e.act σ) (e.parameter ν) T (Φε (e.parameter ν))
          (Φw (w.parameter (e.parameter ν))) := by
  rw [h.eq_pull, h'.eq_pull]
  exact e.liftOuter_iff

/-- The full representative is the product of the residual connected lift and
`ε`. The source functional acts on the translated model. -/
theorem JacquetPair.exceptional {J N : ∀ z, w.Operator (e.act σ) (e.parameter (p z))}
    (h : c.JacquetPair a χ (e.act σ) ωε none Φε Ψε)
    (h' : c.JacquetPair a' χ (w.act (e.act σ)) ωw none Φw Ψw)
    (hp : ParameterLine p) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act (e.act σ)).action Q.zeroLevi.maximalCompact)
    (hc : w.Chamber (e.act σ) (fun z => e.parameter (p z)) J N
      (fun z => Φε (e.parameter (p z))) (fun z => Φw (w.parameter (e.parameter (p z)))) C r s V)
    (ht : w.HilbertTests (e.act σ) (fun z => e.parameter (p z)) J N V)
    (hv : IsPreconnected V) (hz : 0 ∈ V) :
    (Ψw (w.parameter (e.parameter (p 0)))).val.comp
        (liftOuter e (N 0) (c.compatible_none none (N 0).toLinearMap)).toLinearMap =
      (Ψε (e.parameter (p 0))).val.comp (e.left σ (p 0) none).toLinearMap := by
  have hu : (e.act σ).IsUnitary := fun m => hσ (e.levi m)
  have hl := e.parameterLine hp
  exact (h.liftOuter_iff h' (N 0)).mpr (hc.line_whittaker ht hv hz hu ha
    (h.connected.line_of_smooth hl hu h.inducing)
    (h'.connected.line_of_smooth (hl.weyl w) (w.act_unitary hu) h'.inducing))

end Exceptional
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
