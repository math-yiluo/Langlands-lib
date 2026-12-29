import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeometry
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothComparison

/-! # Values of the split normalization and the two functional equations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory WeylLift WeylLift.CompactLabel Component Set
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R}

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

namespace WeylLift.IntegralData

variable {w : WeylLift S T}
  {I J : w.IntegralData} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {t : S.ComplexDual} {A B : w.Operator σ t}

/-- The regular value of a normalization, allowing any base for the compact picture. -/
def HasValue (I : w.IntegralData) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (t : S.ComplexDual) (A : w.Operator σ t) : Prop :=
  ∃ x, ∃ N : w.MeromorphicFamily σ x, I.RegularNormalization N ∧ N.RegularAt t ∧ N.op t = A

theorem HasValue.unique (h : I.HasValue σ t A) (h' : I.HasValue σ t B) (hu : σ.IsUnitary) :
    A = B := by
  have := I.finite
  obtain ⟨x, N, hn, hr, rfl⟩ := h
  obtain ⟨y, M, hm, hs, rfl⟩ := h'
  obtain ⟨_, _, K, hk, hN⟩ := MeromorphicFamily.ByIntegral.rebase hn y
  obtain ⟨_, _, L, hl, hM⟩ := hm
  have he := hN.compare hM (K.unique L I.law w.hasOppositeRepresentatives hk hl)
    isOpen_univ univ_nonempty (fun _ _ => rfl)
  exact he.specialize hu (hr.rebase y) hs

theorem HasValue.change (h : I.HasValue σ t A) (hm : J.Matches I.measure I.scalar) :
    J.HasValue σ t A := by
  obtain ⟨x,N,hn,hr,he⟩ := h
  exact ⟨x,N,hm.byIntegral hn,hr,he⟩

theorem HasValue.eq_of_matches (h : I.HasValue σ t A) (hu : σ.IsUnitary)
    (hm : J.Matches I.measure I.scalar) : J.HasValue σ t B ↔ B = A := by
  have hj := h.change hm
  exact ⟨fun hb => hb.unique hj hu, fun e => e.symm ▸ hj⟩

end WeylLift.IntegralData

namespace RootSpectrum.SplitGeometry

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {D : RootSpectrum S} {j : CompactLabel S} {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c}
  {cells : CompactLabel S → JacquetCell U} {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {ℓ : π.Space →L[ℂ] ℂ} (s : D.SplitGeometry (onZero π) cells χ ℓ.toLinearMap)
  (hn : ℓ ≠ 0) (τ : D.RealTrace a c hc j)

include s hn τ

/-- A single smooth family works for all matching measures and scalars. Its values
on the imaginary axis are unique even among regular meromorphic normalizations. -/
theorem exists_family (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary) :
    ∃ N : j.lift.MeromorphicFamily (onZero π) 0, ∀ I : j.lift.IntegralData,
      I.Matches (D.splitMeasure j) (D.groundProduct a c hc j) → I.Normalizes N ∧
      ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) → ∀ A, I.HasValue (onZero π) t A ↔ A = N.op t := by
  obtain ⟨N,hN⟩ := (s.presentation hi hu hn Classical.ofNonempty one_ne_zero).exists_smooth_split τ
  refine ⟨N, fun I hm => ⟨hm.normalizes hN, fun t ht A => ?_⟩⟩
  have h : τ.splitData.Normalizes N := hN
  have hv : τ.splitData.HasValue (onZero π) t (N.op t) :=
    ⟨_, N, IntegralData.byIntegral h, h.regular.at_imaginary ht, rfl⟩
  exact hv.eq_of_matches hu hm

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {t : S.ComplexDual}
  (d : InducingDatum π t μ) {I : j.lift.IntegralData}
  (hm : I.Matches (D.splitMeasure j) (D.groundProduct a c hc j))

include d hm

theorem exists_unique_value : ∃! A, I.HasValue (onZero π) t A := by
  obtain ⟨N,hN⟩ := s.exists_family hn τ d.irreducible d.unitary
  have he := (hN I hm).2 t d.imaginary
  exact ⟨_, (he _).mpr rfl, fun B hB => (he B).mp hB⟩

variable (h : CuspidalJacquetExistence.{u,v,b}) (hr : LeviSymmetry π ℓ j)
  {A : j.lift.Operator (onZero π) t} (hv : I.HasValue (onZero π) t A)
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}

include h hr hv

theorem whittaker (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t A (Ω t) (Ω' (j.lift.parameter t)) := by
  obtain ⟨_,N,hN,_,rfl⟩ := hv
  have p := s.presentation d.irreducible d.unitary hn Classical.ofNonempty one_ne_zero
  exact ((p.matchingComparison τ hm h d hr hN).at_families e e').whittaker rfl

theorem exceptional {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε A
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  s.whittaker hn τ d hm h hr hv ((s.translations _ _ he).left_entire he hε e) e'

/-- Both equations hold for the same nonzero families on the labels. -/
theorem equations :
    ∃ Ω : ∀ i : CompactLabel S, ∀ z, Whittaker.functionals U χ (Ind i.pair (i.lift.act (onZero π)) z),
      (∀ i, EntireJacquet (cells i) χ (i.lift.act (onZero π)) ℓ.toLinearMap (Ω i) ∧
        ∀ z, Ω i z ≠ 0) ∧
      j.lift.WhittakerEquation (onZero π) t A (Ω (baseLabel S) t) (Ω j (j.lift.parameter t)) ∧
      ∀ ε : CompactLabel S, (labeling S).pos (baseLabel S) = (labeling S).pos ε →
        ∀ hε : ε.lift.Carries, j.lift.ExceptionalEquation (onZero π) t ε.lift hε A
          (Ω ε (ε.lift.parameter t)) (Ω j (j.lift.parameter t)) := by
  choose Ω e nz using fun i => (s.generic i).choose_spec.family_of_minimal
    (σ := i.lift.act (onZero π)) h (CompactLabel.minimal s.minimal i) (i.lift.act_unitary d.unitary)
      (i.lift.act_irreducible d.irreducible) hn
  exact ⟨Ω, fun i => ⟨e i,nz i⟩, s.whittaker hn τ d hm h hr hv (e _) (e j),
    fun ε he hε => s.exceptional hn τ d hm h hr hv he hε (e ε) (e j)⟩

end RootSpectrum.SplitGeometry
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
