import Langlands.Endoscopy.GenericIntertwining.TestAlignment
import Langlands.Endoscopy.GenericIntertwining.ReturnWall

/-! # From local Whittaker normalizations to a comparison on the full interval -/

noncomputable section
open Filter Topology
open scoped Classical

namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {π : ℂ → Representation ℂ D.M V}
    {J : ∀ z, SameLeviFamily D.M (π z)} {Q R : LeviParabolic D.M}

section General
variable {E : Extension F} {x : PairAssembly.{u,v} F E m} {W : x.WeylWeights w d l k ι η}

/-- Use the forward half of the two tests with the field constant
determined by the reduced roots crossed on this edge. -/
theorem GammaTests.forwardRelation (a : W.GammaTests K π J Q R)
    (h : a.scale = W.wallScale Q R) :
    Q.CoefficientRelation R K π (fun z => J z Q R) a.u a.v
      (W.scaledGamma Q R (W.edgeFields Q R)) a.S := by
  refine ⟨a.connected, fun z hz => a.source z (.inl hz),
    fun z hz => a.target z (.inl hz), fun z _ =>
      analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ z), ?_⟩
  intro f hf
  obtain ⟨s, hs, he⟩ := a.forward f hf
  refine ⟨s, hs, he.mono fun z hz => ?_⟩
  rwa [W.scaledGamma_wallScale, ← h]

/-- Choose a reference family at each chamber. The tests used to compute
the two wall coefficients need alignment only on the interval leading to
the chosen target. Elsewhere they only enter the composition law. -/
structure AlignedWalls (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z))
    (u : ∀ z, Module.Dual ℂ (D.sections (π z)))
    (v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))) where
  test : ∀ R : LeviParabolic D.M, ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))
  source : test D.toLevi = u
  target : test w.pullback = v
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  overlaps : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J
  edge : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    ∃ a : W.GammaTests K π J Q R,
      chamberDistance W.std D.M D.toLevi w.pullback =
        chamberDistance W.std D.M D.toLevi R + chamberDistance W.std D.M R w.pullback →
      a.scale = W.wallScale Q R ∧ Q.TestAlignment K π a.u (test Q) ∧
        R.TestAlignment K π a.v (test R)

namespace AlignedWalls

variable {u : ∀ z, Module.Dual ℂ (D.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))}
    (a : W.AlignedWalls K π J u v)
    (X : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.FlatPicture K π)
    (hr : ∀ Q hQ, (X Q hQ).RegularAction)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) π J)

include hr hm in
/-- Compose the analytic correction factors while keeping track of the
actual fields and the full set of separating weights of each prefix. -/
theorem toChamber {R : LeviParabolic D.M} (hR : R ∈ parabolicsWithLevi W.std D.M)
    (hi : chamberDistance W.std D.M D.toLevi w.pullback =
      chamberDistance W.std D.M D.toLevi R + chamberDistance W.std D.M R w.pullback) :
    D.toLevi.UpToUnit R π (fun z => J z D.toLevi R) u (a.test R)
      (W.scaledGamma D.toLevi R (W.fieldsOf (W.crossed R))) := by
  obtain ⟨hp, ht⟩ := framed_membership w W.source W.target
  have g := a.overlaps.distance
  generalize hn : chamberDistance W.std D.M D.toLevi R = n
  induction n generalizing R with
  | zero =>
    have he := g.eq_of_eq_zero _ hp R hR hn
    subst R
    obtain ⟨s, hs⟩ := a.overlaps.diagonal _ hp
    have he : ∃ᶠ z in 𝓝[≠] s, J z D.toLevi D.toLevi = Representation.IntertwiningMap.id _ :=
      hs.mono fun _ h => Representation.IntertwiningMap.ext (LinearMap.ext h)
    refine ⟨fun _ => 1, analyticAt_const, rfl, ?_⟩
    filter_upwards [LeviParabolic.MeromorphicEntry.eq_of_overlap (hm _ hp _ hp)
      (LeviParabolic.MeromorphicEntry.identity D.toLevi K π) (X _ hp).extensions
      (X _ hp).iwasawa he 0] with z hz
    intro f
    simp [hz, a.source, W.crossed_start, fieldsOf, scaledGamma, wallGamma]
  | succ n ih =>
    obtain ⟨Q, hQ, hrq, hqp⟩ := g.exists_adjacent R hR _ hp n ((g.symm _ hR _ hp).trans hn)
    have hpq := (g.symm _ hp _ hQ).trans hqp
    have hqr := (g.symm _ hQ _ hR).trans hrq
    have hadd := hn.trans (congrArg (· + 1) hpq.symm)
    have hprev : chamberDistance W.std D.M D.toLevi w.pullback =
        chamberDistance W.std D.M D.toLevi Q + chamberDistance W.std D.M Q w.pullback := by
      have h₁ := g.triangle hp hQ ht
      have h₂ := g.triangle hQ hR ht
      omega
    obtain ⟨r, h₁, hr₀, hpref⟩ := ih hQ hprev hpq
    obtain ⟨b, hb⟩ := a.edge Q hQ R hR hqr hadd
    obtain ⟨hs, hu, hv⟩ := hb hi
    obtain ⟨t, h₂, ht₀, hstep⟩ := (b.forwardRelation hs).align b.left (hm Q hQ R hR)
      (hr Q hQ) (hr R hR) hu hv
    have hrp : chamberDistance W.std D.M R D.toLevi =
        chamberDistance W.std D.M Q D.toLevi + 1 := by
      rw [g.symm _ hR _ hp, g.symm _ hQ _ hp, hadd]
    obtain ⟨s, hh⟩ := (a.overlaps.split R hR Q hQ _ hp hrq hrp).2
    have he : ∃ᶠ z in 𝓝[≠] s, J z D.toLevi R = (J z Q R).comp (J z D.toLevi Q) :=
      hh.mono fun _ h => Representation.IntertwiningMap.ext (LinearMap.ext h)
    have hj := LeviParabolic.MeromorphicEntry.eq_of_overlap (hm _ hp R hR)
      (LeviParabolic.MeromorphicEntry.comp (hm Q hQ R hR) (hm _ hp Q hQ))
      (X _ hp).extensions (X R hR).iwasawa he 0
    have hbetween := W.partition.between g hR hQ hp hrq hrp
    rw [Finset.inter_comm] at hbetween
    refine ⟨fun z => r z * t z, h₁.mul h₂, by simp only [hr₀, ht₀, mul_one], ?_⟩
    filter_upwards [hpref, hstep, hj] with z ha hb hz
    have hγ : W.scaledGamma D.toLevi R (W.fieldsOf (W.crossed R)) z =
        W.scaledGamma D.toLevi Q (W.fieldsOf (W.crossed Q)) z *
          W.scaledGamma Q R (W.edgeFields Q R) z := by
      unfold scaledGamma wallGamma
      rw [← ((W.fields_step g hQ hR hqr hadd).map (RankOneFields.factor x.lam)).prod_eq,
        List.map_append, List.prod_append, Units.val_mul, mul_inv,
        SignedChamber.product W.faithful (a.chambers _ hp) (a.chambers _ hQ)
          (a.chambers _ hR) hbetween]
      ac_rfl
    intro f
    rw [hz, Representation.IntertwiningMap.comp_apply, hγ, ← ha f, ← hb (J z D.toLevi Q f)]
    ac_rfl

include a hr hm in
theorem coefficient (hL : W.L.Standard) :
    D.toLevi.UpToUnit w.pullback π (fun z => J z D.toLevi w.pullback) u v
      (fun z => (x.factors.table.coefficients d l z).prod) := by
  have ht := (framed_membership w W.source W.target).2
  have he := a.toChamber X hr hm ht (by rw [a.overlaps.distance.self_eq_zero _ ht, add_zero])
  rw [a.target, W.fields_end hL] at he
  have hf : (fun z => (x.factors.table.coefficients d l z).prod) =
      W.scaledGamma D.toLevi w.pullback W.line.roots := by
    funext z
    rw [← x.coefficients_eq, ← W.wallGamma_shahidi]
    rfl
  rwa [hf]

end AlignedWalls
end General

open ConductorExponent
variable {x : PairAssembly.{u,v} F (ConductorExponent.base F) m} {W : x.WeylWeights w d l k ι η}

/-- The very same tests on all the outward edges supply the two scalar
calculations for the Plancherel argument over the base field. -/
theorem AlignedWalls.coefficientWalls
    {u : ∀ z, Module.Dual ℂ (D.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))}
    (a : W.AlignedWalls K π J u v)
    (hc : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
      Nonempty (CenteredDecomposition (W.pair β))) :
    W.CoefficientWalls K π J where
  chambers := a.chambers
  overlaps := a.overlaps
  centered := hc
  edge Q hQ R hR h₁ h₂ := ⟨(a.edge Q hQ R hR h₁ h₂).choose⟩

end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
