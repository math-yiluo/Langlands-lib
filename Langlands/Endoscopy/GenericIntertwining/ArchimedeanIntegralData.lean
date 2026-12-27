import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLiftComposition
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCharacterTransfer

/-! # A prescribed quotient measure and scalar for an individual Weyl integral -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

/-- Data specifying a normalized integral before any continuation is chosen.
The scalar multiplies the integral with the stated measure. -/
structure IntegralData (w : WeylLift P Q) where
  measure : Measure w.domain
  finite : IsFiniteMeasureOnCompacts measure
  law : w.MeasureLaw measure
  scalar : P.ComplexDual → ℂ
  domain : Set P.ComplexDual
  mero : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) scalar domain

namespace IntegralData

variable {w : WeylLift P Q} {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual} {A A' : w.MeromorphicFamily π x} (D : w.IntegralData)

abbrev Normalizes (A : w.MeromorphicFamily π x) : Prop :=
  A.SmoothIntegral D.measure D.mero

/-- The normalization is unchanged if a measure dilation is compensated in
the scalar. It suffices to compare the scalars on a nonempty open set. -/
def Matches (μ : Measure w.domain) (c : P.ComplexDual → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ D.measure = ENNReal.ofReal r • μ ∧
    ∃ W : Set P.ComplexDual, IsOpen W ∧ W.Nonempty ∧ ∀ t ∈ W, (r : ℂ) * D.scalar t = c t

theorem matches_self : D.Matches D.measure D.scalar := by
  refine ⟨1, one_pos, by simp, univ, isOpen_univ, univ_nonempty, fun t _ => ?_⟩
  simp

theorem agrees (h : D.Normalizes A) (h' : D.Normalizes A') : A.Agrees A' := by
  let := D.finite
  obtain ⟨_, J, hj⟩ := h
  obtain ⟨_, K, hk⟩ := h'
  exact hj.compare hk ((J.family x).unique (K.family x) D.law w.hasOppositeRepresentatives
    (J.family_fromIntegral x) (K.family_fromIntegral x)) isOpen_univ univ_nonempty
      (fun _ _ => rfl)

theorem unique (h : D.Normalizes A) (h' : D.Normalizes A') (hu : π.IsUnitary)
    {t : P.ComplexDual} (ht : t ∈ A.regular) (ht' : t ∈ A'.regular) : A.op t = A'.op t :=
  (D.agrees h h').specialize hu (h.regular.at_mem ht) (h'.regular.at_mem ht')

variable {D} {μ : Measure w.domain} {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
  {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}

theorem Matches.normalizes (hm : D.Matches μ c) (h : A.SmoothIntegral μ hc) :
    D.Normalizes A := by
  obtain ⟨hs, J, hj⟩ := h
  obtain ⟨r, hr, hμ, W, ho, hn, he⟩ := hm
  unfold Normalizes MeromorphicFamily.SmoothIntegral
  rw [hμ]
  refine ⟨hs, J.rescale hr, hj.regular, hj.agrees.trans ?_⟩
  apply ((J.family x).scale hc).mero.eqOn_of_open
    (((J.rescale hr).family x).scale D.mero).mero ho hn
  rintro t ⟨ht, -, -⟩ F _
  simp only [MeromorphicFamily.scale, Continuation.family, Continuation.rescale_value,
    smul_smul, mul_comm (D.scalar t) (r : ℂ), he t ht]

theorem Matches.agrees (hm : D.Matches μ c) (h : A.SmoothIntegral μ hc)
    (h' : D.Normalizes A') : A.Agrees A' :=
  D.agrees (hm.normalizes h) h'

private theorem as_ratio (v : WeylLift S Q) (w : WeylLift P Q) :
    w = (v.inverseLift.ratio w.inverseLift).ratio v := by
  apply eq_of_rep
  change w.rep = v.rep * (w.rep⁻¹ * v.rep⁻¹⁻¹)⁻¹
  group

/-- The measure in a common root basis with a prescribed scalar, expressed
on the domain of the given lift. -/
def ofRoot (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0) (v : WeylLift S Q)
    (w : WeylLift P Q) (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U) :
    w.IntegralData where
  measure := B.rootVolume r v w
  finite := by
    rw [as_ratio v w]
    exact B.finite r _ v hr
  law := by
    rw [as_ratio v w]
    exact B.measureLaw r _ v hr
  scalar := c
  domain := U
  mero := hc

end IntegralData

namespace MeromorphicFamily

variable {a : WeylLift S P} {b : WeylLift P Q} {w : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {x : S.ComplexDual}
  {A A' : a.MeromorphicFamily σ x}
  {B B' : b.MeromorphicFamily (a.act σ) (a.parameter x)} {C C' : w.MeromorphicFamily σ x}

/-- One realization of the product suffices for all realizations with the
same prescribed integrals, even when the regular domains change. -/
theorem Composes.of_integrals (h : A.Composes B C)
    (had : Langlands.Archimedean.IsAdmissible (a.act σ).action P.zeroLevi.maximalCompact)
    (hu : σ.IsUnitary) {I : a.IntegralData} {J : b.IntegralData} {K : w.IntegralData}
    (hA : I.Normalizes A) (hB : J.Normalizes B) (hC : K.Normalizes C)
    (hA' : I.Normalizes A') (hB' : J.Normalizes B') (hC' : K.Normalizes C') :
    A'.Composes B' C' :=
  h.transfer had hu (I.agrees hA hA') (J.agrees hB hB') (K.agrees hC hC')
    hA.regular hB.regular hC.regular hA'.regular hB'.regular hC'.regular hA'.1 hB'.1 hC'.1

end MeromorphicFamily
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
