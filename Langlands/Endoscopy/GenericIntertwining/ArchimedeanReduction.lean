import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAlignment
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLine

/-! # Ordered local coefficients for smooth Weyl operators -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory Filter InversionProduct ClassicalTable ArchimedeanFactors
open scoped _root_.Topology

universe u v b k

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {U : Subgroup G} {ι : Type*}

/-- An ordered reduction on the absolute convergence region. Each letter
carries one local coefficient. A parabolic translation carries none. -/
inductive Reduction (χ : U →* ℂˣ) (C : ι → ℂ) :
    {P Q : ParabolicPair R} → (w : WeylLift P Q) →
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) → (ν : P.ComplexDual) →
    w.Operator σ ν → Whittaker.functionals U χ (Ind P σ ν) →
    Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν)) → List ι → Prop where
  | translate {P Q : ParabolicPair R} (w : WeylLift P Q) (hw : w.Carries)
      (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
      (Ω : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))) :
      Reduction χ C w σ ν (w.left σ ν hw) (Whittaker.functionalsComap (w.left σ ν hw) Ω) Ω []
  | single {P Q : ParabolicPair R} {w : WeylLift P Q}
      {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
      {J : w.Operator σ ν} {Ω : Whittaker.functionals U χ (Ind P σ ν)}
      {Ωw : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))}
      (i : ι) [MeasurableSpace w.domain] (μ : Measure w.domain) (hJ : w.Realizes μ J)
      (hC : ∀ F, C i * Ωw.val (J F) = Ω.val F) : Reduction χ C w σ ν J Ω Ωw [i]
  | mul {P Q S : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
      (p : Product a b w) {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
      [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
      (μ : Measure a.domain) (η : Measure b.domain) (ξ : Measure w.domain)
      [SFinite μ] [SFinite η] (hc : MeasurePreserving p.chart (μ.prod η) ξ)
      {J₁ : a.Operator σ ν} {J₂ : b.Operator (a.act σ) (a.parameter ν)} {J : w.Operator σ ν}
      (h₁ : a.Realizes μ J₁) (h₂ : b.Realizes η J₂) (h : w.Realizes ξ J)
      {Ω : Whittaker.functionals U χ (Ind P σ ν)}
      {Ω₁ : Whittaker.functionals U χ (Ind Q (a.act σ) (a.parameter ν))}
      {Ω₂ : Whittaker.functionals U χ (Ind S (w.act σ) (w.parameter ν))}
      {l r : List ι}
      (left : Reduction χ C a σ ν J₁ Ω Ω₁ l)
      (right : Reduction χ C b (a.act σ) (a.parameter ν) J₂ Ω₁
        (Whittaker.functionalsComap (p.align σ ν) Ω₂) r) :
      Reduction χ C w σ ν J Ω Ω₂ (l ++ r)

variable {P Q S : ParabolicPair R} {w : WeylLift P Q}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {χ : U →* ℂˣ}

theorem Reduction.coefficient {C : ι → ℂ} {ν : P.ComplexDual} {J : w.Operator σ ν}
    {Ω : Whittaker.functionals U χ (Ind P σ ν)}
    {Ωw : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))} {l : List ι}
    (h : Reduction χ C w σ ν J Ω Ωw l) (F : P.normalizedInductionSmooth σ ν) :
    (l.map C).prod * Ωw.val (J F) = Ω.val F := by
  induction h with
  | translate => rw [List.map_nil, List.prod_nil, one_mul]; rfl
  | single i μ hJ hC => simpa using hC F
  | mul p μ η ξ hc h₁ h₂ h left right ih₁ ih₂ =>
    rw [List.map_append, List.prod_append, mul_assoc, p.eq_align_comp hc h₁ h₂ h]
    exact (congrArg (_ * ·) (ih₂ _)).trans (ih₁ F)

namespace WeylLift

variable {ν : ℂ → P.ComplexDual} {J N : ∀ z, w.Operator σ (ν z)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}
    {s : ℂ} {D A : Set ℂ} {m : ℕ} {κ : Type k} {lam : κ → ℂˣ}
    {x : Assembly lam m} {d : Direction m} {l : List (Root m)}
    {τ : SignedPermutation m} {B : ArthurLine κ}

/-- The chamber reduction uses the Shahidi factors of the individual roots.
The normalization near zero uses the full Arthur scalar. -/
structure Ordered (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : ℂ → P.ComplexDual) (J N : ∀ z, w.Operator σ (ν z))
    (Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z)))
    (Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z))))
    (x : Assembly lam m) (d : Direction m) (τ : SignedPermutation m) (l : List (Root m))
    (B : ArthurLine κ) (s : ℂ) (D : Set ℂ) : Prop where
  decompose : B.Decomposes l (x.line d)
  stable : x.table.Stable τ
  nodup : l.Nodup
  roots : l.toFinset = inversions τ
  start : s ∈ D
  steps : ∀ᶠ z in 𝓝[≠] s, Reduction χ
    (fun r => (x.line d r).shahidi lam (x.grades r) (Assembly.slope d r) z)
    w σ (ν z) (J z) (Ω z) (Ωw z) l
  meroJ : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
    MeromorphicOn (fun z => (Ωw z).val (J z (f z))) D
  normalization : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, N z F = (B.scalar lam z)⁻¹ • J z F
  regular : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
    ContinuousAt (fun z => (Ωw z).val (N z (f z))) 0

theorem Ordered.comparison (h : w.Ordered σ ν J N Ω Ωw x d τ l B s D) :
    w.Comparison σ ν J N (fun z => (Ω z).val) Ωw
      (fun z => (x.table.coefficients d l z).prod) (x.table.normalizer d l) s D := by
  refine Comparison.ofArthur (x.reduction d h.decompose) h.stable h.nodup h.roots
    h.start ?_ h.meroJ h.normalization h.regular
  filter_upwards [h.steps] with z hz
  rw [← x.coefficients_eq]
  exact hz.coefficient

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}

theorem Ordered.whittaker (h : w.Ordered σ ν J N Ω Ωw x d τ l B s D)
    (hf : HasFlatLifts σ ν) (hΩ : Continues c χ σ ν ω Ω D A) :
    w.WhittakerEquation σ (ν 0) (N 0) (Ω 0) (Ωw 0) :=
  h.comparison.whittaker hf hΩ

theorem Ordered.exceptional {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (ν z)))}
    (h : w.Ordered σ ν J N
      (fun z => Whittaker.functionalsComap (ε.left σ (ν z) hε) (Ωε z)) Ωw x d τ l B s D)
    (hk : ε.rep ∈ R.maximalCompact) (hf : HasFlatLifts σ ν)
    (hΩ : Continues c χ (ε.act σ) (fun z => ε.parameter (ν z)) ω Ωε D A) :
    w.ExceptionalEquation σ (ν 0) ε hε (N 0) (Ωε 0) (Ωw 0) :=
  Comparison.exceptional (ε := ε) (hε := hε) h.comparison hk hf hΩ

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
