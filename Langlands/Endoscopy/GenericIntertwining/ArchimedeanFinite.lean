import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! # Specialization on compact-finite sections and extension by density -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean MeasureTheory Filter
open InversionProduct ClassicalTable ArchimedeanFactors
open scoped _root_.Topology

universe u v b k a

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {U : Subgroup G} {χ : U →* ℂˣ}

/-- A Fréchet model mapping onto the smooth sections, used only at the
specialization point. Equivariance on the maximal compact suffices. -/
structure Presentation (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual) where
  ρ : FrechetRepresentation.{v,a} G
  project : ρ.Space →ₗ[ℂ] P.normalizedInductionSmooth σ x
  onto : Function.Surjective project
  compact : ∀ (k : R.maximalCompact) v, project (ρ.linearRepresentation k v) =
    Ind P σ x k (project v)

theorem Presentation.ext_of_kFinite {x : P.ComplexDual} (p : Presentation σ x)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {L M : P.normalizedInductionSmooth σ x → Y}
    (hL : Continuous (fun v => L (p.project v))) (hM : Continuous (fun v => M (p.project v)))
    (h : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, L F = M F) : L = M := by
  have hd := topologicalClosure_inf_kFiniteVectors R p.ρ ⊤ isClosed_univ fun _ _ _ => trivial
  rw [top_inf_eq] at hd
  have he : (kFiniteVectors p.ρ.linearRepresentation R.maximalCompact : Set p.ρ.Space) ⊆
      {v | L (p.project v) = M (p.project v)} := fun _ hv =>
    h _ (map_mem_kFiniteVectors_of_intertwines_subgroup p.project _ p.compact hv)
  have hc := closure_minimal he (isClosed_eq hL hM)
  rw [← Submodule.topologicalClosure_coe, hd] at hc
  funext F
  obtain ⟨v, rfl⟩ := p.onto F
  exact hc (show v ∈ (⊤ : Submodule ℂ p.ρ.Space) from trivial)

theorem flatTransport_flat (ν : ℂ → P.ComplexDual)
    (F : P.normalizedInductionSmooth σ (ν 0)) :
    Flat σ ν (fun z => flatTransport σ (ν 0) (ν z) F) := by
  intro z k hk
  exact (flatTransport_compact σ _ (ν z) F ⟨k, hk⟩).trans
    (flatTransport_compact σ _ (ν 0) F ⟨k, hk⟩).symm

namespace WeylLift

variable {ν : ℂ → P.ComplexDual} {J N : ∀ z, w.Operator σ (ν z)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}
    {s : ℂ} {D A : Set ℂ} {C r : ℂ → ℂ}

/-- The tests involving operator values can be confined to compact-finite input. -/
structure FiniteTests (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : ℂ → P.ComplexDual) (J N : ∀ z, w.Operator σ (ν z))
    (Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z))))
    (D : Set ℂ) : Prop where
  mero : ∀ F ∈ kFiniteVectors (Ind P σ (ν 0)) R.maximalCompact,
    MeromorphicOn (fun z => (Ωw z).val (J z (flatTransport σ (ν 0) (ν z) F))) D
  regular : ∀ F ∈ kFiniteVectors (Ind P σ (ν 0)) R.maximalCompact,
    ContinuousAt (fun z => (Ωw z).val (N z (flatTransport σ (ν 0) (ν z) F))) 0

/-- The scalar and geometric input to specialization, independent of the
topology on smooth sections. -/
structure Chamber (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : ℂ → P.ComplexDual) (J N : ∀ z, w.Operator σ (ν z))
    (Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z)))
    (Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z))))
    (C r : ℂ → ℂ) (s : ℂ) (D : Set ℂ) : Prop where
  start : s ∈ D
  coefficient : ∀ᶠ z in 𝓝[≠] s, ∀ F, C z * (Ωw z).val (J z F) = (Ω z).val F
  mero : MeromorphicOn C D
  normalization : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, J z F = r z • N z F
  limit : Tendsto (C * r) (𝓝[≠] 0) (𝓝 1)

theorem Chamber.of_steps {m : ℕ} {κ : Type k} {lam : κ → ℂˣ}
    (x : Assembly lam m) (d : Direction m) {l : List (Root m)}
    {τ : SignedPermutation m} {B : ArthurLine κ}
    (hb : B.Decomposes l (x.line d)) (ht : x.table.Stable τ)
    (hl : l.Nodup) (he : l.toFinset = inversions τ) (hs : s ∈ D)
    (steps : ∀ᶠ z in 𝓝[≠] s, Reduction χ
      (fun i => (x.line d i).shahidi lam (x.grades i) (Assembly.slope d i) z)
      w σ (ν z) (J z) (Ω z) (Ωw z) l)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, N z F = (B.scalar lam z)⁻¹ • J z F) :
    w.Chamber σ ν J N Ω Ωw (fun z => (x.table.coefficients d l z).prod)
      (x.table.normalizer d l) s D := by
  refine ⟨hs, ?_, ?_, (x.reduction d hb).rescale (J := fun z F => J z F)
    (R := fun z F => N z F) hn, x.table.limit d ht hl he⟩
  · filter_upwards [steps] with z hz
    rw [← x.coefficients_eq]
    exact hz.coefficient
  · rw [← x.table.coefficient_eq]
    exact (x.table.product d l).coefficient_meromorphic D

theorem Chamber.eval (h : w.Chamber σ ν J N Ω Ωw C r s D)
    (ht : w.FiniteTests σ ν J N Ωw D) (hc : IsPreconnected D) (hz : 0 ∈ D)
    {F : P.normalizedInductionSmooth σ (ν 0)}
    (hF : F ∈ kFiniteVectors (Ind P σ (ν 0)) R.maximalCompact)
    (ha : AnalyticOnNhd ℂ (fun z => (Ω z).val (flatTransport σ (ν 0) (ν z) F)) D) :
    (Ωw 0).val (N 0 F) = (Ω 0).val F := by
  let f := fun z => flatTransport σ (ν 0) (ν z) F
  have hg : LocalCoefficientGerm C (fun z => (Ω z).val (f z))
      (fun z => (Ωw z).val (J z (f z))) s := by
    filter_upwards [h.coefficient] with z he
    exact he (f z)
  have h₀ := hg.continueOn hc h.start hz h.mero ha.meromorphicOn (ht.mero F hF)
  have hspec := h₀.specialize_one (r := r) (R := fun z => (Ωw z).val (N z (f z)))
    (by filter_upwards [h.normalization] with z he
        simp only [Pi.mul_apply, he, map_smul, smul_eq_mul]) h.limit (ha 0 hz).continuousAt
      (ht.regular F hF)
  simpa only [f, flatTransport_self] using hspec

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}

theorem Chamber.whittaker (h : w.Chamber σ ν J N Ω Ωw C r s D)
    (ht : w.FiniteTests σ ν J N Ωw D) (hΩ : Continues c χ σ ν ω Ω D A)
    (p : Presentation σ (ν 0)) (hL : Continuous (fun v => (Ωw 0).val (N 0 (p.project v))))
    (hM : Continuous (fun v => (Ω 0).val (p.project v))) :
    w.WhittakerEquation σ (ν 0) (N 0) (Ω 0) (Ωw 0) := by
  apply DFunLike.coe_injective
  apply p.ext_of_kFinite hL hM
  intro F hF
  apply h.eval ht hΩ.connected hΩ.zero hF
  exact hΩ.analytic _ (flatTransport_flat ν F)

theorem Chamber.exceptional {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (ν z)))}
    (h : w.Chamber σ ν J N
      (fun z => Whittaker.functionalsComap (ε.left σ (ν z) hε) (Ωε z)) Ωw C r s D)
    (ht : w.FiniteTests σ ν J N Ωw D) (hk : ε.rep ∈ R.maximalCompact)
    (hΩ : Continues c χ (ε.act σ) (fun z => ε.parameter (ν z)) ω Ωε D A)
    (p : Presentation σ (ν 0)) (hL : Continuous (fun v => (Ωw 0).val (N 0 (p.project v))))
    (hM : Continuous (fun v => (Ωε 0).val (ε.left σ (ν 0) hε (p.project v)))) :
    w.ExceptionalEquation σ (ν 0) ε hε (N 0) (Ωε 0) (Ωw 0) := by
  apply DFunLike.coe_injective
  apply p.ext_of_kFinite hL hM
  intro F hF
  apply h.eval ht hΩ.connected hΩ.zero hF
  exact hΩ.analytic _ ((flatTransport_flat ν F).left ε hε hk)

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
