import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIrreducibleContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylSmooth
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.Tempered

/-! # Unnormalized same-Levi and Weyl integrals on smooth induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Analysis Langlands.Analysis.Meromorphic
open MeasureTheory Set
open scoped Manifold _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

section CommonLevi

variable (h : P.splitPart = Q.splitPart)

/-- Change parabolic without moving the common split component. -/
def sameLevi : WeylLift P Q :=
  ofSplit 1 (by
    have e : R.ad 1 = LinearMap.id := LinearMap.ext R.ad_one
    rw [e, Submodule.map_id, h])

@[simp] theorem sameLevi_rep : (sameLevi h).rep = 1 := rfl

@[simp] theorem sameLevi_levi (m : Q.zeroLeviSubgroup) :
    ((sameLevi h).levi m : G) = m := by
  rw [(sameLevi h).conjM, sameLevi_rep, inv_one, one_mul, mul_one]

@[simp] theorem sameLevi_split (H : Q.splitPart) :
    ((sameLevi h).split H : 𝔸) = H := by
  rw [(sameLevi h).split_eq_ad, sameLevi_rep, inv_one, R.ad_one]

theorem sameLevi_intersection :
    (sameLevi h).intersection = (radical P).subgroupOf (radical Q) := by
  ext n
  change (sameLevi h).rep⁻¹ * (n : G) * ((sameLevi h).rep⁻¹)⁻¹ ∈ radical P ↔
    (n : G) ∈ radical P
  rw [sameLevi_rep, inv_one, inv_one, one_mul, mul_one]

/-- The kernel on `(N_P ∩ N_Q) \ N_Q` in the convention `F(g) = f(g⁻¹)`. -/
theorem sameLevi_kernel_mk {ν : P.ComplexDual} (F : P.normalizedInductionSmooth σ ν)
    (g : G) (n : radical Q) :
    (sameLevi h).kernel F g (Quotient.mk _ n) = F.val (g * (n : G)⁻¹) := by
  rw [kernel_mk, sameLevi_rep, mul_one]

end CommonLevi

variable (w : WeylLift P Q) [MeasurableSpace w.domain] {μ : Measure w.domain}

namespace Continuation

variable {w} (a : w.Continuation σ μ)

/-- For each compact parameter set a single denominator clears the operators
on a connected open neighborhood, simultaneously for all smooth tests. -/
theorem compact_denominator (hσ : σ.IsUnitary) {K : Set P.ComplexDual} (hK : IsCompact K) :
    ∃ j, K ⊆ w.shiftedRegion μ j ∧ IsOpen (w.shiftedRegion μ j) ∧
      IsConnected (w.shiftedRegion μ j) ∧ Differentiable ℂ (a.den j) ∧
      (∃ ν ∈ w.shiftedRegion μ j, a.den j ν ≠ 0) ∧
      (∀ ν ∈ a.domain ∩ w.shiftedRegion μ j, a.den j ν • a.value ν = a.num j ν) ∧
      (∀ ν ∈ w.shiftedRegion μ j, w.SmoothContinuous (a.num j ν)) ∧
      ∀ (F : ∀ ν, P.normalizedInductionSmooth σ ν), FlatCombination σ id F →
        ∀ (y : Q.ComplexDual) (L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ),
        Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L →
        DifferentiableOn ℂ (fun ν => w.smoothTest F L ν (a.num j ν)) (w.shiftedRegion μ j) := by
  obtain ⟨j, hj⟩ := hK.elim_directed_cover (w.shiftedRegion μ) a.isOpen
    (fun ν _ => mem_iUnion.mpr (a.cover ν)) a.increasing.directed_le
  obtain ⟨ν, hn, hν⟩ := (SeveralComplex.dense_ne_zero (a.entire j) (a.nonzero j)).exists_mem_open
    (a.isOpen j) (a.isConnected j).nonempty
  exact ⟨j, hj, a.isOpen j, a.isConnected j, a.entire j, ⟨ν, hν, hn⟩,
    fun _ h => a.clear j h.1 h.2, a.continuous_num j,
    fun _ hF _ _ hL => a.regular_smooth hσ hF hL j⟩

/-- In a nonempty translated positive chamber the value is the unique
intertwiner realizing the absolutely convergent Hilbert integral. -/
theorem exists_chamber [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
    (hμ : w.MeasureLaw μ) :
    ∃ c : ℝ, 0 ≤ c ∧ (P.positiveConeTranslate c).Nonempty ∧
      ∀ ν ∈ P.positiveConeTranslate c, ν ∈ a.domain ∧ w.SmoothContinuous (a.value ν) ∧
        w.Realizes μ (a.value ν) ∧ ∀ A : w.Operator σ ν, w.Realizes μ A → A = a.value ν := by
  obtain ⟨c, hc⟩ := w.exists_integrable_weight hμ w.hasOppositeRepresentatives
  refine ⟨max c 0, le_max_right _ _, P.nonempty_positiveConeTranslate _, fun ν hν => ?_⟩
  have hi : ν ∈ interior {s | Integrable (w.weight s) μ} :=
    interior_maximal (fun s hs => hc s hs) (P.isOpen_positiveConeTranslate c)
      (fun α hα H hH => lt_of_le_of_lt (le_max_left _ _) (hν α hα H hH))
  have hr := a.realizes_value hi
  refine ⟨a.initial_subset ?_, a.continuous_value ν, hr, fun _ h => w.unique_realizes h hr⟩
  rwa [w.shiftedRegion_zero]

end Continuation

variable [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]

/-- The unnormalized Weyl family for irreducible unitary inducing data. -/
def unnormalized (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hμ : w.MeasureLaw μ) :
    w.Continuation σ μ :=
  w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives

variable [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  {η : Measure P.zeroLevi.zeroGroup}

theorem unitary_of_tempered (ht : IsTempered P.zeroLevi σ η) : σ.IsUnitary := by
  intro g x y
  have hg : g ∈ P.zeroLevi.zeroGroup := by rw [P.zeroLevi_zeroGroup_eq_top]; trivial
  exact ht.1 ⟨g, hg⟩ x y

/-- In particular, `w = sameLevi h` gives the unnormalized family `J_{Q|P}`. -/
def unnormalizedTempered (hi : σ.IsIrreducible) (ht : IsTempered P.zeroLevi σ η)
    (hμ : w.MeasureLaw μ) : w.Continuation σ μ :=
  w.unnormalized hi (unitary_of_tempered ht) hμ

/-- Weak meromorphicity on the full split dual in any fixed smooth picture. -/
theorem meromorphic_unnormalizedTempered (hi : σ.IsIrreducible) (ht : IsTempered P.zeroLevi σ η)
    (hμ : w.MeasureLaw μ) {x : P.ComplexDual} {y : Q.ComplexDual}
    (H : P.normalizedInductionSmooth σ x)
    {L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ}
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual)
      (smoothPictureCoefficient x y (w.unnormalizedTempered hi ht hμ).value H L)
      (w.unnormalizedTempered hi ht hμ).domain :=
  (w.unnormalizedTempered hi ht hμ).meromorphic_smooth (unitary_of_tempered ht) H hL

/-- The same-Levi formula with the actual descended integrand and all smooth inputs. -/
theorem sameLevi_integral (h : P.splitPart = Q.splitPart)
    [MeasurableSpace (sameLevi h).domain] [BorelSpace (sameLevi h).domain]
    {ξ : Measure (sameLevi h).domain} [IsFiniteMeasureOnCompacts ξ]
    (hi : σ.IsIrreducible) (ht : IsTempered P.zeroLevi σ η) (hξ : (sameLevi h).MeasureLaw ξ) :
    let a := (sameLevi h).unnormalizedTempered hi ht hξ
    ∃ c : ℝ, 0 ≤ c ∧ (P.positiveConeTranslate c).Nonempty ∧
      ∀ ν ∈ P.positiveConeTranslate c, ν ∈ a.domain ∧ (sameLevi h).SmoothContinuous (a.value ν) ∧
        ∀ (F : P.normalizedInductionSmooth σ ν) (g : G),
          ∃ f : (sameLevi h).domain → σ.Space,
            (∀ n : radical Q, f (Quotient.mk _ n) = F.val (g * (n : G)⁻¹)) ∧
            Integrable f ξ ∧ (∫ z, f z ∂ξ) = (a.value ν F).val g := by
  let a := (sameLevi h).unnormalizedTempered hi ht hξ
  obtain ⟨c, hc, hn, hch⟩ := a.exists_chamber hξ
  refine ⟨c, hc, hn, fun ν hν => ?_⟩
  obtain ⟨hd, hcont, hr, _⟩ := hch ν hν
  exact ⟨hd, hcont, fun F g => ⟨_, sameLevi_kernel_mk h F g, hr F g⟩⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
