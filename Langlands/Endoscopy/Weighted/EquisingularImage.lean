import Langlands.Endoscopy.Weighted.PointMeasures
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian

/-! # Induction of a single equisingular point in the orbital test quotient -/

noncomputable section
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm (Dist)

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v s t
variable {A B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {Y : Type t} [TopologicalSpace Y]
  [TopologicalSpace A.Index] {p : A.Index → C} {q : B.Index → Y}
  {O : OrbitalGerm.OrbitalSpace A p} {Q : OrbitalGerm.OrbitalSpace B q}

namespace Unramified.ConstantTermRows

/-- A source orbital value in a parabolic chart with common centralizer
measure. Only the commutator at `x` is required to scale radical Haar. -/
structure EquisingularPoint (N : ConstantTermRows p q)
    (O : OrbitalGerm.OrbitalSpace A p) (Q : OrbitalGerm.OrbitalSpace B q)
    (x : O.X) (γ : Dist A) where
  G : Type u
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [measG : MeasurableSpace G]
  [borelG : BorelSpace G]
  [t2G : T2Space G]
  [lcG : LocallyCompactSpace G]
  [scG : SecondCountableTopology G]
  M : Type u
  [groupM : Group M]
  [topM : TopologicalSpace M]
  [tm : IsTopologicalGroup M]
  [measM : MeasurableSpace M]
  [borelM : BorelSpace M]
  [t2M : T2Space M]
  [lcM : LocallyCompactSpace M]
  [scM : SecondCountableTopology M]
  T : TwistedSpace G Q.X
  S : TwistedSpace M O.X
  P : ParabolicChart T S
  dg : Measure G
  dm : Measure M
  [haarG : dg.IsHaarMeasure]
  [haarM : dm.IsHaarMeasure]
  iwasawa : P.Iwasawa dg dm
  Z : Subgroup M
  H : Subgroup G
  l : OrbitMeasure dm Z
  r : OrbitMeasure dg H
  e : Z ≃ₜ* H
  inc : ∀ z, (e z).val = P.i z.val
  same : MeasurePreserving e l.dh r.dh
  fixes : Z ≤ S.centralizer x
  fixes' : H ≤ T.centralizer (P.j x)
  a : ℝ≥0
  pos : 0 < a
  commutator : P.du.map (P.commutator x) = (a : ℝ≥0∞)⁻¹ • P.du
  ω : G →* ℂˣ
  cont : Continuous fun g => (ω g : ℂ)
  trivialU : P.U ≤ ω.ker
  tests : ∀ f, O.test (P.constantTest ω cont f) = N.onTests (Q.test f)
  scale : ℂ
  source : ∀ f, γ (O.test f) = scale * orbital S x fixes l (ω.comp P.i.toMonoidHom) f
  integrable : ∀ f : SchwartzBruhat Q.X, Integrable (weightedOrbit T (P.j x) fixes' ω f) r.ν

namespace EquisingularPoint

attribute [local instance] groupG topG tg measG borelG t2G lcG scG groupM topM tm
  measM borelM t2M lcM scM haarG haarM

variable {N : ConstantTermRows p q} {x : O.X} {γ : Dist A} (D : N.EquisingularPoint O Q x γ)

/-- A point formula on the target, in the scale fixed by parabolic descent. -/
def Represents (η : Dist B) : Prop :=
  ∀ f, η (Q.test f) = (D.scale * (D.P.root x : ℂ) * (D.a : ℂ)) *
    orbital D.T (D.P.j x) D.fixes' D.r D.ω f

theorem represents_induce : D.Represents (N.induce γ) := by
  let : LocallyCompactSpace D.P.U := D.P.closed.locallyCompactSpace
  let : SecondCountableTopology D.P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hj := D.P.jacobian_of_map x D.a D.pos D.commutator
  intro f
  change γ (N.onTests (Q.test f)) = _
  rw [← D.tests, D.source]
  exact parabolicOrbit D.T D.S D.P D.dg D.dm D.iwasawa x D.Z D.H D.l D.r D.e D.inc D.same
    D.fixes D.fixes' D.a _ _ hj rfl D.ω D.cont D.trivialU f (D.integrable f)

theorem induce_eq {η : Dist B} (h : D.Represents η) : N.induce γ = η := by
  apply LinearMap.ext
  intro z
  obtain ⟨f, rfl⟩ := Q.onto z
  exact (D.represents_induce f).trans (h f).symm

end EquisingularPoint
end Unramified.ConstantTermRows

namespace InvariantCut.InductionRows
open Filter _root_.Topology GMFamily Module Nonstandard Characters Unramified OrbitalGerm LogGerm
open scoped RealInnerProductSpace

universe w a b l
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,a,b}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] {base : Basis I ℤ (lattice E σ M)}
  {hr : IsRootSet (relativeRoots E σ Set.univ)} {P : (h.rootCoordinates E base hr).Row A}
  {Y' : h.Interval → Type t} [∀ R, TopologicalSpace (Y' R)]
  {q' : ∀ R, (P.target R).Index → Y' R} (N : InductionRows E base hr P p q')
  (Q' : ∀ R, OrbitalSpace (P.target R) (q' R)) (B₀ : O.PointMeasures)
  {F : Type l} [Field F] [TopologicalSpace F]
  (y : Torus F I → C) (H : h.Interval)

/-- On the moving fiber give orbital formulas for the individual point
values and the parabolic face formulas for pairs of those same values.
The neighborhoods may depend on the Levi indices. -/
def PointRows : Prop :=
  ∃ η : O.Relevant → ∀ R, Dist (P.target R),
    (∀ R, R ≤ H → ∀ᶠ r in 𝓝[positions F (h.rootCoordinates E base hr).characters] 1,
      ∀ i : O.Relevant, O.π i.val = y r →
        ∃ W : (N.term R).EquisingularPoint O (Q' R) i.val (B₀.value i), W.Represents (η i R)) ∧
    ∀ R B', B' ≤ R → R ≤ H → ∀ᶠ r in 𝓝[positions F (h.rootCoordinates E base hr).characters] 1,
      ∀ i : O.Relevant, O.π i.val = y r →
        (η i R, η i B') ∈ orbitRows (h.fixedSpaces E) B' H R (P.J R H) (P.J B')

variable {N Q' B₀ y H}

theorem PointRows.pairs (d : N.PointRows Q' B₀ y H) :
    ∀ᶠ r in 𝓝[positions F (h.rootCoordinates E base hr).characters] 1,
      ∀ R B', B' ≤ R → R ≤ H →
        O.HasValues (y r) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces E) B' H R (P.J R H) (P.J B')} := by
  obtain ⟨η, hη, hpair⟩ := d
  apply eventually_all.mpr
  intro R
  apply eventually_all.mpr
  intro B'
  by_cases hu : B' ≤ R ∧ R ≤ H
  · filter_upwards [hη R hu.2, hη B' (hu.1.trans hu.2), hpair R B' hu.1 hu.2]
      with r hr hb hp _ _ x hx hω
    let i : O.Relevant := ⟨x, hω⟩
    refine ⟨B₀.measure i, B₀.descends i, fun τ hτ => ?_⟩
    have he := ((B₀.measure i).existsUnique_represents (B₀.descends i)).unique
      hτ (B₀.represents i)
    obtain ⟨W, hw⟩ := hr i hx
    obtain ⟨W', hw'⟩ := hb i hx
    rw [Set.mem_ofPred_eq, he, N.agree, N.agree, W.induce_eq hw, W'.induce_eq hw']
    exact hp i hx
  · exact Eventually.of_forall fun _ h₁ h₂ => (hu ⟨h₁, h₂⟩).elim

theorem PointRows.interval (d : N.PointRows Q' B₀ y H) (L : h.Interval) :
    ∀ᶠ r in 𝓝[positions F (h.rootCoordinates E base hr).characters] 1,
      ∀ R B', R ≤ H → (h.fixedSpaces E).d R L B' ≠ 0 →
        O.HasValues (y r) {δ | (P.induce R δ, P.induce B' δ) ∈
          orbitRows (h.fixedSpaces E) B' H R (P.J R H) (P.J B')} :=
  d.pairs.mono fun _ hr R B' hR hd =>
    hr R B' (((h.fixedSpaces E).d_ne_zero_iff R L B').mp hd).2.1 hR

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
