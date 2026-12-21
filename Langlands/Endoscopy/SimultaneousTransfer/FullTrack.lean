import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w
variable {T : Type w} [TopologicalSpace T]

/-- A compactly supported locally constant test on a proper family of maps
is locally constant in the parameter uniformly on the whole fiber. -/
theorem uniform_test [LocallyCompactSpace T] {Q : Type v} [TopologicalSpace Q]
    {X : Type u} [TopologicalSpace X] (π : T → Q → X)
    (hp : IsProperMap (fun z : T × Q => (z.1, π z.1 z.2)))
    (f : SchwartzBruhat X) (a : T) :
    ∀ᶠ t in 𝓝 a, ∀ q, f (π t q) = f (π a q) := by
  obtain ⟨K, hK, hKa⟩ := exists_compact_mem_nhds a
  let S := (fun z : T × Q => (z.1, π z.1 z.2)) ⁻¹' (K ×ˢ tsupport f)
  have hS : IsCompact S := hp.isCompact_preimage (hK.prod f.hasCompactSupport)
  let L := Prod.snd '' S
  have hL : IsCompact L := hS.image continuous_snd
  have supp {t : T} (ht : t ∈ K) {q : Q} (hne : f (π t q) ≠ 0) : q ∈ L :=
    ⟨(t, q), ⟨ht, subset_tsupport f hne⟩, rfl⟩
  have hj : Continuous (fun z : T × Q => π z.1 z.2) := hp.continuous.snd
  have ha : Continuous (fun z : T × Q => π a z.2) :=
    hj.comp (continuous_const.prodMk continuous_snd)
  have ho : IsOpen {z : T × Q | f (π z.1 z.2) = f (π a z.2)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hf := (IsLocallyConstant.iff_eventually_eq _).mp f.locallyConstant
    filter_upwards [hj.continuousAt.eventually (hf (π z.1 z.2)),
      ha.continuousAt.eventually (hf (π a z.2))] with y h1 h2
    exact h1.trans (hz.trans h2.symm)
  obtain ⟨U, W, hu, _, haU, hlW, hw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) hL ho (by
      rintro ⟨t, q⟩ ⟨ht, _⟩
      change t = a at ht
      subst t
      rfl)
  filter_upwards [hKa, hu.mem_nhds (haU rfl)] with t ht hu'
  intro q
  by_cases hq : q ∈ L
  · exact hw (show (t, q) ∈ U ×ˢ W from ⟨hu', hlW hq⟩)
  · have h0 : f (π t q) = 0 := Classical.byContradiction fun h => hq (supp ht h)
    have h1 : f (π a q) = 0 := Classical.byContradiction fun h => hq (supp (mem_of_mem_nhds hKa) h)
    exact h0.trans h1.symm

private theorem orbital_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} (B : TwistedSpace G X) (p : X) {dg : Measure G}
    {H K : Subgroup G} (h : H ≤ B.centralizer p) (k : K ≤ B.centralizer p)
    (m : OrbitMeasure dg H) (n : OrbitMeasure dg K)
    (e : (⟨H, m⟩ : Σ Z, OrbitMeasure dg Z) = ⟨K, n⟩)
    (ω : G →* ℂˣ) (f : X → ℂ) :
    orbital B p h m ω f = orbital B p k n ω f := by
  obtain rfl := congrArg Sigma.fst e
  have : m = n := by simpa using e
  subst n
  rfl

namespace Source
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {α : G ≅ G} (D : Source α) (p : T → Regular α) (a : T)

/-- Geometric and measure conditions for a family along a fixed torus. -/
structure FullTrack where
  H : Subgroup (rationalPoints G)
  sub : ∀ t, H ≤ (rationalTwist α).centralizer (p t).val
  m : OrbitMeasure D.dg H
  agree : ∀ᶠ t in 𝓝 a,
    (⟨_, D.full (p t)⟩ : Σ Z, OrbitMeasure D.dg Z) = ⟨H, m⟩
  proper : IsProperMap (fun z : T × LeftQuotient H =>
    (z.1, cosetOrbit (rationalTwist α) (p z.1).val (sub z.1) z.2))
  continuous : ContinuousAt (fun t => movingDet (adjointDifferential α (p t).val)) a
  nonzero : movingDet (adjointDifferential α (p a).val) ≠ 0

variable {D p a}

theorem FullTrack.constant [LocallyCompactSpace T] (A : D.FullTrack p a)
    (f : SchwartzBruhat (rationalPoints G)) :
    ∀ᶠ t in 𝓝 a, D.fullIntegral (p t) f = D.fullIntegral (p a) f := by
  have hu := uniform_test (fun t => cosetOrbit (rationalTwist α) (p t).val (A.sub t))
    A.proper f a
  have hd := A.continuous.eventually
    (Weighted.Unramified.eventually_residueNormalizedAbsoluteValue_eq A.nonzero)
  filter_upwards [hu, hd, A.agree] with t ht he hm
  unfold fullIntegral sqrtDiscriminant sqrtMovingDet
  rw [he, orbital_eq _ _ le_rfl (A.sub t) _ A.m hm,
    orbital_eq _ _ le_rfl (A.sub a) _ A.m A.agree.self_of_nhds]
  have e : weightedOrbit (rationalTwist α) (p t).val (A.sub t) D.ω f =
      weightedOrbit (rationalTwist α) (p a).val (A.sub a) D.ω f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ g => exact congrArg ((D.ω g : ℂ) * ·) (ht (Quotient.mk _ g))
    · rfl
  unfold orbital
  rw [e]

end Source
end Langlands.Endoscopy.SimultaneousTransfer
