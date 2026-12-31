import Langlands.Stabilization.Geometric.Descent.RawCovariance
import Langlands.Stabilization.Geometric.Descent.SystemFactor

/-! # Ordinary descent at one Jordan product per unipotent index -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block
attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S}

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)
    {g : RawInvariant (X.E.character χ) S}

/-- The ordinary descent identity for one rational representative and
one pair of matched measures in the two original bases. -/
def PairIdentity (f : RawInvariant χ S) (g : RawInvariant (X.E.character χ) S)
    (b : RationalPair G p.i p.s) (x : RationalOrbit χ S) : Prop :=
    ∃ (y : RationalOrbit (X.E.character χ) S) (m : OrbitalLift.QuotientMeasure x.heightPoint)
      (n : OrbitalLift.QuotientMeasure y.heightPoint) (c r z : ℂˣ),
      y.s = 1 ∧ y.unipotentFactorClass = ⟨X.l, ConjClasses.mk
        (X.H.rationalAt S X.l (X.E.factor b))⟩ ∧
      x.HasOrbitalRatio A m c ∧ y.HasOrbitalRatio X.D n r ∧ X.R.MatchesMeasure m n z ∧
      f x m = invariantWeight (G.component p.i).reductive S (K p.i) p.s *
        (Nat.card (b.stabilizer S) : ℂ)⁻¹ * (g y n / (z : ℂ))

/-- The pair attached to the chosen rational point of a local unipotent class. -/
def indexedPair (j : ↥(UnipotentIndices X.H S X.l)) : RationalPair G p.i p.s :=
  X.E.pairEquiv rationalComponentRatio p.semisimple
    ⟨UnipotentIndices.rep j, UnipotentIndices.unipotent j⟩

/-- Use one orbit with its measures per unipotent index. -/
def IndexedDescent (f : RawInvariant χ S) (g : RawInvariant (X.E.character χ) S) : Prop :=
  ∀ j : ↥(UnipotentIndices X.H S X.l), ∃ x : RationalOrbit χ S,
    (⟨x.i, x.s, x.pair⟩ : RationalPairs G) = ⟨p.i, p.s, X.indexedPair j⟩ ∧
    x.pair.Meets S (K x.i) ∧ X.PairIdentity f g (X.indexedPair j) x

variable {X} {b b' : RationalPair G p.i p.s} {x x' : RationalOrbit χ S}

private theorem semisimple_of_key
    (hx : (⟨x.i, x.s, x.pair⟩ : RationalPairs G) = ⟨p.i, p.s, b⟩) :
    A.semisimple (A.orbital x.orbitalClass) = A.semisimple (A.orbital a) := by
  rw [RationalOrbit.semisimple_orbital]
  apply Subtype.ext
  let orbit (k : RationalPairs G) := q.globalKernel.orbit (q.globalKernel.domain S)
    (G.indices S k.1) (G.rationalAt S k.1 k.2.1)
  exact (congrArg orbit hx).trans (p.orbit_eq T.arch).symm

theorem PairIdentity.transport (h : X.PairIdentity f g b x)
    (hag : f.AgreesOver (q := q) (A.orbital a) K)
    (hx : (⟨x.i, x.s, x.pair⟩ : RationalPairs G) = ⟨p.i, p.s, b⟩)
    (hx' : (⟨x'.i, x'.s, x'.pair⟩ : RationalPairs G) = ⟨p.i, p.s, b'⟩)
    (hm : x.pair.Meets S (K x.i)) (hm' : b'.Meets S (K p.i))
    (hs : SameRationalClass q S K ⟨p.i, p.s, b⟩ ⟨p.i, p.s, b'⟩)
    (hu : IsConj (X.H.rationalAt S X.l (X.E.factor b))
      (X.H.rationalAt S X.l (X.E.factor b'))) :
    X.PairIdentity f g b' x' := by
  obtain ⟨y, m, n, c, r, z, hy, hy', hc, hr, hz, hv⟩ := h
  have hxy : SameRationalClass q S K ⟨x.i, x.s, x.pair⟩ ⟨x'.i, x'.s, x'.pair⟩ := by
    rw [hx, hx']
    exact hs
  have hw : invariantWeight (G.component x.i).reductive S (K x.i) x.s ≠ 0 := by
    let w (k : RationalPairs G) := invariantWeight (G.component k.1).reductive S (K k.1) k.2.1
    exact (congrArg w hx).trans_ne ((invariantWeight_ne_zero_iff _ S _ _).mpr
      ⟨p.elliptic, p.g, p.conjugates⟩)
  have hk : x'.pair.Meets S (K x'.i) := by
    let meets (k : RationalPairs G) := k.2.2.Meets S (K k.1)
    exact (congrArg meets hx').mpr hm'
  obtain ⟨t, m', ht⟩ := OrbitalLift.exists_movedBy (y := x'.heightPoint) T m
    (hxy.mem_orbit x.arch)
  have hf := hag.moved (semisimple_of_key (p := p) hx) hm hk hxy hw hc ht
  have hc' := hc.moved ht
  rw [hxy.orbitalClass_eq (a := x) (b := x')] at hc'
  refine ⟨y, m', n, _, r, (χ.onPlaces S t)⁻¹ * z, hy, ?_, hc', hr, ?_, ?_⟩
  · rw [hy', ConjClasses.mk_eq_mk_iff_isConj.mpr hu]
  · intro u v huv
    have hv' := hz u v huv
    rw [hc.value_eq, hxy.orbitalClass_eq (a := x) (b := x')] at hv'
    rw [hc'.value_eq, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, hv']
  · have hcard : Nat.card (b.stabilizer S) = Nat.card (b'.stabilizer S) := hs.stabilizer_card
    rw [hf, hv, hcard, Units.val_mul, Units.val_inv_eq_inv_val, div_mul_eq_div_div,
      div_inv_eq_mul]
    ring

theorem IndexedDescent.pairDescent (h : X.IndexedDescent f g)
    (hag : f.AgreesOver (q := q) (A.orbital a) K) : X.PairDescent f g := by
  intro b hb x hx _
  obtain ⟨_, _, _, _, hs, _, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  let Y := (X.block hs hw I).data.term
  obtain ⟨j, hj, _⟩ := Y.existsUnique_pairAt rationalComponentRatio b
  obtain ⟨x₀, hx₀, hm, hi⟩ := h j
  have hc : SameRationalClass q S K ⟨p.i, p.s, b⟩ ⟨p.i, p.s, X.indexedPair j⟩ :=
    sameRationalClass_iff.mpr ⟨1, Subgroup.one_mem _, 1, by simp, hj⟩
  apply hi.transport hag hx₀ hx hm hb (hc.symm rationalComponentRatio)
  have he : X.E.factor (X.indexedPair j) = UnipotentIndices.rep j :=
    (X.E.factor_eq_iff _ _).mpr rfl
  rw [he]
  exact ((Y.conjugateBy_pairAt_iff rationalComponentRatio b j).mp hj).symm

theorem PairDescent.indexedDescent (h : X.PairDescent f g) (hl : DescendantLevelsStatement.{u})
    (hadm : A.admissibleΓ (A.orbital a)) (hK : HyperspecialOutside S (K p.i))
    (ha : AdelicLevels (K p.i)) (hf : X.H.FiniteLocalUnipotent) :
    X.IndexedDescent f g := by
  intro j
  have hL := p.hyperspecial X.E rationalComponentRatio hl hadm hK
  have hu := UnipotentIndices.meets X.D unipotentBounded unipotentOutside T.arch
    (fun V => ⟨hf.representatives V⟩) hL (X.E.adelicLevels ha p.g) j
  have hm := X.E.pair_meets rationalComponentRatio p.conjugates (X.indexedPair j)
    (UnipotentIndices.rep j) rfl hu
  obtain ⟨_, _, _, _, hs, _, ⟨_, hw, I⟩, _⟩ := X.measured.normalize
  let Y := (X.block hs hw I).data.term
  let x := Y.pairOrbit (X.indexedPair j) T.arch hK p.bounded hm
  refine ⟨x, rfl, hm, h _ hm x rfl ?_⟩
  unfold DistributionBasis.admissibleΓ at hadm ⊢
  rw [semisimple_of_key (p := p) (b := X.indexedPair j) (x := x) rfl]
  exact hadm

variable {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F}
    {W : P.Resolved} (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)

/-- Test raw covariance at the contributing representatives and ordinary
descent at a finite family of pairs on each chosen bounded lift. -/
theorem agrees_cover_iff_indexed (hl : DescendantLevelsStatement.{u})
    {e : A.Γ} (hadm : A.admissibleΓ e) (he : A.semisimple e = A.semisimple (A.orbital a)) :
    (B.a h).AgreesOver (q := q) e (B.K h) ∧ SystemCover B h a ↔
    (∀ x : RationalOrbit χ S, A.semisimple (A.orbital x.orbitalClass) = A.semisimple e →
      x.pair.Meets S (B.K h x.i) →
      invariantWeight (G.component x.i).reductive S (B.K h x.i) x.s ≠ 0 →
      (∃ m c, x.HasOrbitalRatio A m c) → (B.a h).CovariantAt (q := q) x (B.K h)) ∧
    ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
      Nonempty (RationalFibre.BoundedRep (B.K h) d) →
      ∃ (p : RationalFibre.BoundedRep (B.K h) d) (Y : MeasuredOrbit.{u,v,w,r} p)
        (hy : Y.problem ∈ W.cases), Y.H.FiniteLocalUnipotent ∧
        (UnipotentIndices Y.H S Y.l).Finite ∧ Y.IndexedDescent (B.a h) (B.a hy) := by
  rw [← RawInvariant.agreesOver_iff_covariantAt]
  refine and_congr_right fun hag => ⟨?_, ?_⟩
  · intro U d hd
    obtain ⟨p, Y, I⟩ := U d hd
    have ha : A.admissibleΓ (A.orbital a) := by
      unfold DistributionBasis.admissibleΓ
      rw [← he]
      exact hadm
    exact ⟨p, Y, I.mem, I.finite, UnipotentIndices.finite (I.finite.representatives S) Y.l,
      I.descent.indexedDescent hl ha ((B.source h).good p.i) ((B.source h).adelic p.i) I.finite⟩
  · intro U d hd
    obtain ⟨p, Y, hy, hf, _, hi⟩ := U d hd
    exact ⟨p, Y, hy, hf, hi.pairDescent fun _ _ hs => hag _ _ (hs.trans he.symm)⟩

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
