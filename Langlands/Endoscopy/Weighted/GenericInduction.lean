import Langlands.Endoscopy.Weighted.ParabolicInductionIntegral
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Analysis.Local.HaarPolynomialZeroSet

/-! # Detection from a principal open subset of the radical -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm

universe u v s t r l
variable {A B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {Y : Type t} [TopologicalSpace Y]
  {p : A.Index → C} {q : B.Index → Y} {O : OrbitalSpace A p} {Q : OrbitalSpace B q}
  {G M : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [Group M] [TopologicalSpace M] {T : TwistedSpace G Q.X} {S : TwistedSpace M O.X}
  (P : ParabolicChart T S) {x : O.X} {V : Set Q.X}

namespace Unramified

/-- One principal open in radical coordinates at the original point.
The pushforward of radical Haar is absolutely continuous with respect
to additive Haar in these coordinates. -/
structure RadicalOpen (x : O.X) (V : Set Q.X)
    (F : Type r) [Field F] (E : Type l) [AddCommGroup E] [Module F E]
    [TopologicalSpace E] [MeasurableSpace E] where
  μ : Measure E
  [haar : μ.IsAddHaarMeasure]
  coord : P.U → E
  ac : QuasiMeasurePreserving coord P.du μ
  n : ℕ
  basis : Module.Basis (Fin n) F E
  poly : MvPolynomial (Fin n) F
  nonzero : poly ≠ 0
  good : ∀ u : P.U, MvPolynomial.eval (basis.repr (coord u)) poly ≠ 0 →
    T.right (P.j x) u.val ∈ V

variable {P}

theorem RadicalOpen.ae {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type l} [AddCommGroup E] [Module F E]
    [TopologicalSpace E] [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]
    (D : RadicalOpen P x V F E) : ∀ᵐ u ∂P.du, T.right (P.j x) u.val ∈ V := by
  let : D.μ.IsAddHaarMeasure := D.haar
  let : FiniteDimensional F E := Module.Finite.of_basis D.basis
  exact (D.ac.ae (Langlands.Analysis.ae_eval_repr_ne_zero D.basis D.poly D.nonzero D.μ)).mono
    D.good

variable [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

/-- Conullness in the radical at `x` propagates along its Levi orbit. -/
theorem radical_conj (conj : ∀ g y, y ∈ V → T.conj g y ∈ V)
    (h : ∀ᵐ u ∂P.du, T.right (P.j x) u.val ∈ V) (m : M) :
    ∀ᵐ u ∂P.du, T.right (P.j (S.conj m x)) u.val ∈ V := by
  let e := (P.adU x).symm.trans (P.adU (S.left m x))
  have he (u : P.U) : (e u).val = P.i m * u.val * (P.i m)⁻¹ := by
    obtain ⟨v, rfl⟩ := (P.adU x).surjective u
    have h₁ : e (P.adU x v) = P.adU (S.left m x) v := by
      change P.adU _ ((P.adU x).symm (P.adU x v)) = _
      rw [ContinuousMulEquiv.symm_apply_apply]
    rw [h₁, P.restrict, P.restrict, P.left, T.ad_left, MulEquiv.trans_apply, MulAut.conj_apply]
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : (P.du.map e).IsHaarMeasure := e.isHaarMeasure_map P.du
  have hq : QuasiMeasurePreserving e P.du P.du :=
    ⟨e.continuous.measurable, Measure.absolutelyContinuous_isHaarMeasure _ _⟩
  filter_upwards [hq.ae h] with u hu
  have ht := conj (P.i m) _ hu
  rw [← P.conj_i, TwistedSpace.conj, ← T.right_mul]
  unfold TwistedSpace.conj at ht
  rw [← T.commute, ← T.right_mul, he, inv_mul_cancel_right] at ht
  exact ht

variable [SFinite P.du] [SFinite P.dk]

theorem ae_inducedPoint (L : OrbitalGerm.OrbitMeasure O x)
    (source : ∀ g : O.G, ∃ m, g • x = S.conj m x)
    (target : ∀ g y, ∃ k : Q.G, T.conj g y = k • y)
    (y : Y) (sub : V ⊆ Q.π ⁻¹' {y}) (inv : ∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V)
    (h : ∀ᵐ u ∂P.du, T.right (P.j x) u.val ∈ V) :
    ∀ᵐ z ∂L.ν.prod (P.du.prod P.dk), L.inducedPoint P z ∈ V := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hc : ∀ g z, z ∈ V → T.conj g z ∈ V := by
    intro g z hz
    obtain ⟨k, hk⟩ := target g z
    rw [hk]
    exact (inv k z).mpr hz
  have hm : MeasurableSet (L.inducedPoint P ⁻¹' V) := by
    obtain ⟨K, hK, he⟩ := OrbitalSpace.sigmaCompact_part y sub fun g z => (inv g z).mpr
    rw [← he, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun n =>
      ((hK n).isClosed.preimage (L.continuous_inducedPoint P)).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine ae_of_all _ fun a => ?_
  obtain ⟨m, he⟩ := source (L.e a.out)⁻¹
  have hr := radical_conj hc h m
  have hu : ∀ᵐ z ∂P.du.prod P.dk, T.right (P.j (S.conj m x)) z.1.val ∈ V :=
    Measure.quasiMeasurePreserving_fst.ae hr
  filter_upwards [hu] with z hz
  change T.conj z.2.val (T.right (P.j ((L.e a.out)⁻¹ • x)) z.1.val) ∈ V
  rw [he]
  exact hc _ _ hz

variable [T2Space G] [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  [TopologicalSpace A.Index]

/-- Test condition for interval descent from a principal open on the
radical at the original point. The remaining point comparisons need
only hold for relevant representatives in the indicated union. -/
theorem ConstantTermRows.test_of_radical (N : ConstantTermRows p q)
    (D : O.PointMeasures) (j : O.Relevant) [SFinite (D.measure j).ν]
    (H : Q.PointMeasures) (hu : ∀ k, ‖(Q.ω k : ℂ)‖ = 1)
    (ω : G →* ℂˣ) (hω : Continuous fun g => (ω g : ℂ)) (unit : ∀ k : P.K, ‖(ω k.val : ℂ)‖ = 1)
    (ht : ∀ f, O.test (P.constantTest ω hω f) = N.onTests (Q.test f))
    (source : ∀ g : O.G, ∃ m, g • j.val = S.conj m j.val)
    (target : ∀ g y, ∃ k : Q.G, T.conj g y = k • y)
    (sub : V ⊆ Q.π ⁻¹' {N.classes (O.π j.val)}) (inv : ∀ (g : Q.G) z, g • z ∈ V ↔ z ∈ V)
    {F : Type r} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type l} [AddCommGroup E] [Module F E] [TopologicalSpace E] [IsModuleTopology F E]
    [MeasurableSpace E] [BorelSpace E] (R : RadicalOpen P j.val V F E)
    {U : Set (Dist B)} (sel : ∀ i : Q.Relevant, i.val ∈ V → H.value i ∈ U) :
    ∀ f, (∀ i : Q.Relevant, Q.π i.val = N.classes (O.π j.val) → H.value i ∈ U →
      (H.measure i).value f = 0) →
      ∀ g, O.test g = N.onTests (Q.test f) → (D.measure j).value g = 0 := by
  have ha := ae_inducedPoint (D.measure j) source target _ sub inv R.ae
  have hc := (D.measure j).concentrated P ω j.property (D.descends j) unit N hω ht
    (D.represents j) ha
  exact (N.detected_value_iff H U D j).mp
    (N.detected_of_concentrated H hu (D.localize j) sub inv hc sel)

end Unramified
end Langlands.Endoscopy.Weighted
