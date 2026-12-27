import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralData

/-! # The smooth integral product from wall and scalar comparisons -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v d i j l n p

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S P} {b : WeylLift P Q} {w : WeylLift S Q}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _

namespace WeylLift

/-- The nonvanishing entire scalar attached to the lift, in its own
source parameter. -/
structure EntireFactor (P : ParabolicPair R) where
  val : P.ComplexDual → ℂˣ
  mero : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun t => (val t : ℂ)) univ

def EntireFactor.const (P : ParabolicPair R) (c : ℂˣ) : EntireFactor P :=
  ⟨fun _ => c, isMeromorphicOn_const _⟩

namespace IntegralData

/-- Existence and the product for every independent choice of the three
normalized smooth families. -/
structure ProductLaw (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (I : a.IntegralData) (J : b.IntegralData) (K : w.IntegralData) : Prop where
  first : ∃ A : a.MeromorphicFamily σ 0, I.Normalizes A
  second : ∃ B : b.MeromorphicFamily (a.act σ) (a.parameter 0), J.Normalizes B
  direct : ∃ C : w.MeromorphicFamily σ 0, K.Normalizes C
  product : ∀ {A : a.MeromorphicFamily σ 0}
    {B : b.MeromorphicFamily (a.act σ) (a.parameter 0)} {C : w.MeromorphicFamily σ 0},
    I.Normalizes A → J.Normalizes B → K.Normalizes C → A.Composes B C

theorem ProductLaw.imaginary {I : a.IntegralData} {J : b.IntegralData} {K : w.IntegralData}
    (h : ProductLaw σ I J K) {A : a.MeromorphicFamily σ 0}
    {B : b.MeromorphicFamily (a.act σ) (a.parameter 0)} {C : w.MeromorphicFamily σ 0}
    (hA : I.Normalizes A) (hB : J.Normalizes B) (hC : K.Normalizes C)
    {t : S.ComplexDual} (ht : ∀ X, (t X).re = 0) (F : S.normalizedInductionSmooth σ t) :
    (C.op t F).val = (B.op (a.parameter t) (A.op t F)).val :=
  (h.product hA hB hC).imaginary hA.regular hB.regular hC.regular ht F

end IntegralData
end WeylLift

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (e : RightDefect σ (a.inverseLift.ratio b) w)
  {I : a.IntegralData} {J : b.IntegralData} {K : w.IntegralData}
  (f : EntireFactor S) (g : EntireFactor P) (k : EntireFactor S)
  (hI : I.Matches (B.rootVolume r a a)
    (fun t => (f.val t : ℂ) * D.multiplier.scalar (baseLabel S) (atLift a ha) t))
  (hJ : J.Matches (B.rootVolume r (a.inverseLift.ratio b) b)
    (fun t => (g.val t : ℂ) * D.multiplier.scalar (atLift a ha) ((atLift a ha).follow b hb) t))
  (hK : K.Matches (B.rootVolume r w w)
    (fun t => (k.val t : ℂ) * D.multiplier.scalar (baseLabel S) (atLift w hw) t))

include hr hi hu hc ht tests hI hJ hK

/-- Construct the three families from the wall tests, and compare with the
specified measures and scalars separately for each of the three lifts. -/
theorem productLaw (he : ∀ t, f.val t * g.val (a.parameter t) = k.val t * e.scalar) :
    IntegralData.ProductLaw σ I J K := by
  have H := D.system_of_tests B hr hi hu hc ht tests
  obtain ⟨N, hN⟩ := D.exists_smooth hr hi hu B hc ht tests
  have h₁ := hI.normalizes ((hN.atCompactLift a ha).multiply f.mero)
  have h₂ := hJ.normalizes ((hN.afterCompactLift ha hb).multiply g.mero)
  have h₃ := hK.normalizes ((hN.atCompactLift w hw).multiply k.mero)
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ?_⟩
  intro A' B' C' hA' hB' hC'
  have hp := N.composes ha hb hw H f.mero g.mero k.mero e he
  exact hp.of_integrals (H.admissible (atLift a ha)) hu h₁ h₂ h₃ hA' hB' hC'

open LiftScalar in
/-- The determinant and rank-one factor laws imply the scalar identity
used in `productLaw`, pointwise in the original source parameter. -/
theorem productLaw_of_factors
    {V : Type i} {U : Type j} {T : Type l} {X : Type n} {Y : Type p}
    [AddCommGroup V] [DecidableEq V] [AddCommGroup U] [DecidableEq U]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup Y]
    (F : S.ComplexDual → Factors V U Y) (C : S.ComplexDual → LiftScalar.Comparison V T X Y)
    (hF : ∀ t, Compatible (F t) (C t))
    (h₁ : ∀ t, f.val t = (F t).first)
    (h₂ : ∀ t, g.val (a.parameter t) = (F t).second)
    (h₃ : ∀ t, k.val t = (F t).direct)
    (he : ∀ t, e.scalar = ((C t).character (C t).x).toMul) :
    IntegralData.ProductLaw σ I J K := by
  refine D.productLaw B hr hi hu hc ht tests ha hb hw e f g k hI hJ hK ?_
  intro t
  rw [h₁, h₂, h₃, he t]
  exact liftScalar (F t) (C t) (hF t)

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
