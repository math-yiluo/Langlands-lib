import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels
import Langlands.Endoscopy.GenericIntertwining.ClassicalNormalization
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient
import Langlands.Representation.Archimedean.CoverInductionParameter

/-! # Specialization of Whittaker functionals on smooth induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Filter MeasureTheory InversionProduct ClassicalTable
open scoped _root_.Topology

universe u v b k

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : ℂ → P.ComplexDual}

/-- A single compact restriction for the entire family. -/
def Flat (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : ℂ → P.ComplexDual)
    (f : ∀ z, P.normalizedInductionSmooth σ (ν z)) : Prop :=
  ∀ z k, k ∈ R.maximalCompact → (f z).val k = (f 0).val k

def HasFlatLifts (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : ℂ → P.ComplexDual) :
    Prop := ∀ F : P.normalizedInductionSmooth σ (ν 0),
      ∃ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f ∧ f 0 = F

/-- Minimal induction has flat lifts by exponential twisting. -/
theorem hasFlatLifts_of_minimal (hP : Archimedean.IsMinimalParabolicPair P) : HasFlatLifts σ ν := by
  intro F
  let p := MonoidHom.id G
  let hp := isFiniteCentralCover_id G
  let f : ∀ z, P.normalizedInductionSmooth σ (ν z) := fun z =>
    Archimedean.twistInducedSection p P (P.idCoverRep σ) hp hP (ν 0) (ν z) F
  have h0 : f 0 = F := by
    apply Subtype.ext
    funext g
    change Complex.exp ((ν 0 - ν 0) (P.coverSplitCoordinate p hp hP g)) • F.val g = F.val g
    rw [sub_self]
    change Complex.exp 0 • F.val g = F.val g
    rw [Complex.exp_zero, one_smul]
  refine ⟨f, ?_, h0⟩
  intro z k hk
  rw [h0]
  exact congrFun (Archimedean.inducedCompactRestriction_twist p P (P.idCoverRep σ) hp hP
    (ν 0) (ν z) F) ⟨k, hk⟩

theorem Flat.left {f : ∀ z, P.normalizedInductionSmooth σ (ν z)} (hf : Flat σ ν f)
    (ε : WeylLift P S) (h : ε.Carries) (hε : ε.rep ∈ R.maximalCompact) :
    Flat (ε.act σ) (fun z => ε.parameter (ν z)) (fun z => ε.left σ (ν z) h (f z)) :=
  fun z k hk => hf z (k * ε.rep) (R.maximalCompact.mul_mem hk hε)

variable {U : Subgroup G} {χ : U →* ℂˣ}

section Integral

variable [MeasurableSpace G]

/-- Inverting the argument of a source section changes `long⁻¹ * n` to `n⁻¹ * long`. -/
def integrand (c : JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ σ.Space)
    {a : P.ComplexDual} (F : P.normalizedInductionSmooth σ a) (n : c.domain) : ℂ :=
  ω (F.val (n.val⁻¹ * c.long)) * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹

/-- The Jacquet integral on an open region and its holomorphic continuation
on each flat family. The convergence region can depend on the parabolic. -/
structure Continues (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : ℂ → P.ComplexDual)
    (ω : Module.Dual ℂ σ.Space) (Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z)))
    (D A : Set ℂ) : Prop where
  zero : 0 ∈ D
  connected : IsPreconnected D
  openSet : IsOpen D
  region : A ⊆ D
  openRegion : IsOpen A
  nonempty : A.Nonempty
  integral : ∀ z ∈ A, ∀ F : P.normalizedInductionSmooth σ (ν z),
    Integrable (integrand c χ ω F) c.μ ∧ (∫ n, integrand c χ ω F n ∂c.μ) = (Ω z).val F
  analytic : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
    AnalyticOnNhd ℂ (fun z => (Ω z).val (f z)) D

end Integral

namespace WeylLift

/-- Data on the initial chamber, on the continuation domain, and at the
normalized value. The normalization is required only off the centre. -/
structure Comparison (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : ℂ → P.ComplexDual) (J N : ∀ z, w.Operator σ (ν z))
    (Λ : ∀ z, Module.Dual ℂ (P.normalizedInductionSmooth σ (ν z)))
    (Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z))))
    (C r : ℂ → ℂ) (s : ℂ) (D : Set ℂ) : Prop where
  start : s ∈ D
  coefficient : ∀ᶠ z in 𝓝[≠] s, ∀ F, C z * (Ωw z).val (J z F) = Λ z F
  meroC : MeromorphicOn C D
  meroJ : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
    MeromorphicOn (fun z => (Ωw z).val (J z (f z))) D
  normalization : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, J z F = r z • N z F
  regular : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
    ContinuousAt (fun z => (Ωw z).val (N z (f z))) 0
  limit : Tendsto (C * r) (𝓝[≠] 0) (𝓝 1)

namespace Comparison

variable {w : WeylLift P Q} {J N : ∀ z, w.Operator σ (ν z)}
    {Λ : ∀ z, Module.Dual ℂ (P.normalizedInductionSmooth σ (ν z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}
    {C r : ℂ → ℂ} {s : ℂ} {D A : Set ℂ}

theorem eval (h : w.Comparison σ ν J N Λ Ωw C r s D)
    (hc : IsPreconnected D) (hz : 0 ∈ D)
    {f : ∀ z, P.normalizedInductionSmooth σ (ν z)} (hf : Flat σ ν f)
    (ha : AnalyticOnNhd ℂ (fun z => Λ z (f z)) D) :
    (Ωw 0).val (N 0 (f 0)) = Λ 0 (f 0) := by
  have hg : LocalCoefficientGerm C (fun z => Λ z (f z))
      (fun z => (Ωw z).val (J z (f z))) s := by
    filter_upwards [h.coefficient] with z he
    exact he (f z)
  have h₀ := hg.continueOn hc h.start hz h.meroC ha.meromorphicOn (h.meroJ f hf)
  apply h₀.specialize_one _ h.limit (ha 0 hz).continuousAt (h.regular f hf)
  filter_upwards [h.normalization] with z he
  simp only [Pi.mul_apply, he, map_smul, smul_eq_mul]

/-- Supply the scalar part from the signed inversion product for a stable
parameter and the inverse of the original Arthur normalization. -/
theorem ofArthur {m : ℕ} {κ : Type k} {T : ClassicalTable m} {d : Direction m}
    {l : List (Root m)} {τ : SignedPermutation m} {B : ArthurLine κ} {lam : κ → ℂˣ}
    (h : ClassicalTable.ArthurReduction T d l B lam)
    (ht : T.Stable τ) (hl : l.Nodup) (he : l.toFinset = inversions τ)
    (hs : s ∈ D) (hC : ∀ᶠ z in 𝓝[≠] s, ∀ F,
      (T.coefficients d l z).prod * (Ωw z).val (J z F) = Λ z F)
    (hJ : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
      MeromorphicOn (fun z => (Ωw z).val (J z (f z))) D)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ F, N z F = (B.scalar lam z)⁻¹ • J z F)
    (hN : ∀ f : ∀ z, P.normalizedInductionSmooth σ (ν z), Flat σ ν f →
      ContinuousAt (fun z => (Ωw z).val (N z (f z))) 0) :
    w.Comparison σ ν J N Λ Ωw (fun z => (T.coefficients d l z).prod) (T.normalizer d l) s D := by
  refine ⟨hs, hC, ?_, hJ, h.rescale (J := fun z F => J z F) (R := fun z F => N z F) hn,
    hN, T.limit d ht hl he⟩
  rw [← T.coefficient_eq]
  exact (T.product d l).coefficient_meromorphic D

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}

theorem whittaker {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    (h : w.Comparison σ ν J N (fun z => (Ω z).val) Ωw C r s D)
    (hf : HasFlatLifts σ ν) (hΩ : Continues c χ σ ν ω Ω D A) :
    w.WhittakerEquation σ (ν 0) (N 0) (Ω 0) (Ωw 0) := by
  apply LinearMap.ext
  intro F
  obtain ⟨f, hflat, rfl⟩ := hf F
  exact h.eval hΩ.connected hΩ.zero hflat (hΩ.analytic f hflat)

theorem exceptional {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (ν z)))}
    (h : w.Comparison σ ν J N
      (fun z => (Ωε z).val.comp (ε.left σ (ν z) hε).toLinearMap) Ωw C r s D)
    (hk : ε.rep ∈ R.maximalCompact) (hf : HasFlatLifts σ ν)
    (hΩ : Continues c χ (ε.act σ) (fun z => ε.parameter (ν z)) ω Ωε D A) :
    w.ExceptionalEquation σ (ν 0) ε hε (N 0) (Ωε 0) (Ωw 0) := by
  apply LinearMap.ext
  intro F
  obtain ⟨f, hflat, rfl⟩ := hf F
  exact h.eval hΩ.connected hΩ.zero hflat (hΩ.analytic _ (hflat.left ε hε hk))

end Comparison
end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
