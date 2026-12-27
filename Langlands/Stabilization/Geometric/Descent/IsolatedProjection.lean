import Langlands.Stabilization.Geometric.Descent.ProjectionMass
import Langlands.Stabilization.Geometric.Descent.IdentityDescent
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # Central projection with just one contributing rational pair -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} {i : G.Index} {s : (G.component i).points}

/-- With a trivial local group of rational components, every tuple in the
centralizer is a tuple in the neutral centralizer. -/
theorem RationalPair.inNeutral_of_commute
    (h : Subsingleton (LocalRationalComponents (G.rationalAt S i s)))
    (t : G.ComponentPoints S (G.indices S i)) (ht : Commute (G.rationalAt S i s) t) :
    RationalPair.InNeutral S G i s t := by
  obtain ⟨y, rfl⟩ := (mem_range_localCentralizerInclusion _ _).mpr ht
  have hy := (mem_ker_localComponentProjection (G.rationalAt S i s) y).mp
    (MonoidHom.mem_ker.mpr (h.elim _ _))
  intro v
  obtain ⟨a, ha⟩ := (mem_rationalIdentitySubgroup _ _).mp (hy v)
  refine ⟨a, ?_⟩
  change rationalPoints.map (neutralι _ _) a = rationalPoints.map (fullCentralizer _ _).hom (y v)
  rw [neutralι, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, ha]
  rfl

theorem RationalPair.stabilizer_card_of_one (p : RationalPair G i s)
    (hc : Nat.card (RationalComponents (G.component i).reductive s) = 1) :
    Nat.card (p.stabilizer S) = 1 := by
  let := (Nat.card_eq_one_iff_unique.mp hc).1
  refine Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨_, 1, rfl, ?_⟩⟩⟩
  rw [map_one]
  exact ⟨1, RationalPair.InNeutral.one, by simp⟩

namespace TrivialQuotient

variable {χ : (globalExtension G).globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

/-- The indicated rational class is the only possible class of semisimple
parts with the given localization and outside-level condition. -/
structure Isolated (K : ∀ i, Levels (G.component i).G) (x : RationalOrbit χ S) : Prop where
  meets : x.pair.Meets S (K x.i)
  components : Subsingleton (LocalRationalComponents (G.rationalAt S x.i x.s))
  determines : ∀ y : (G.component x.i).points,
    IsConj (G.rationalAt S x.i y) (G.rationalAt S x.i x.s) →
    ∀ g, ConjugatesOutside S (K x.i) y g → IsConj y x.s

theorem unitStabilizer_card (p : RationalPair G i s) (L : Levels (G.component i).G) :
    Nat.card (p.unitStabilizer S (globalExtension G).kernel L) = 1 := by
  let : Subsingleton (rationalPoints (globalExtension G).kernel.Z.toGrp) := subsingleton_points _
  refine Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨1, Subgroup.one_mem _, 1, by simp, ?_⟩⟩⟩
  exact ⟨1, RationalPair.InNeutral.one, by simp⟩

namespace Isolated

variable {x : RationalOrbit χ S} (h : Isolated K x)

include h in
theorem same_of_weight (y : RationalOrbit χ S) (he : y.orbitalClass = x.orbitalClass)
    (hw : invariantWeight (G.component y.i).reductive S (K y.i) y.s ≠ 0) :
    SameRationalClass (globalExtension G) S K ⟨y.i, y.s, y.pair⟩ ⟨x.i, x.s, x.pair⟩ := by
  obtain ⟨_, a, ha⟩ := (invariantWeight_ne_zero_iff _ _ _ _).mp hw
  have hm := x.mem_orbitalClass
  rw [← he] at hm
  obtain ⟨z, l, hl⟩ := hm
  have hz : z = 1 := funext fun _ => (subsingleton_points _).elim _ _
  rw [hz, map_one, one_mul] at hl
  have hi := G.oneToOne S x.arch (congrArg Sigma.fst hl)
  rcases y with ⟨_, j, y, t, _, hj, _⟩
  change x.i = j at hi
  subst j
  let r := G.rationalAt S x.i
  have hx : r x.x = MulAut.conj l.val (r y) := eq_of_heq (Sigma.mk.inj hl).2
  have hs : MulAut.conj l.val (r t) = r x.s := by
    funext v
    have hv := (hj v).conj (l.val v)
    have hxv : MulAut.conj (l.val v) (r y v) = r x.x v := congrFun hx.symm v
    exact hv.unique (hxv.symm ▸ x.atPlaces v)
  obtain ⟨g, hg⟩ := isConj_iff.mp (h.determines t (isConj_iff.mpr ⟨l.val, hs⟩) a ha)
  have hg' : MulAut.conj (r g) (r t) = r x.s := by
    rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, hg]
  have ht : Commute (r x.s) (l.val * (r g)⁻¹) := by
    have hh : MulAut.conj (l.val * (r g)⁻¹) (r x.s) = r x.s := by
      rw [← hg', ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, hs, hg']
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hh
    exact hh.symm
  refine .of_conj 1 (Subgroup.one_mem _) g ?_ _ (RationalPair.inNeutral_of_commute h.components _ ht) ?_
  · rw [map_one, one_mul, ← hg]
    group
  · change MulAut.conj (l.val * (r g)⁻¹ * r g) (r (t⁻¹ * y)) = r (x.s⁻¹ * x.x)
    rw [inv_mul_cancel_right, map_mul r, map_inv, map_mul (MulAut.conj _), map_inv, hs, ← hx,
      map_mul r, map_inv]

include h in
/-- Projection evaluates on any measured representative of this class. -/
theorem coefficient (hp : f.Projection C (A.orbital x.orbitalClass) K)
    {m : OrbitalLift.QuotientMeasure x.heightPoint} {r : ℂˣ} (hr : x.HasOrbitalRatio A m r) :
    C.aEll (A.orbital x.orbitalClass) = f x m * (r : ℂ) := by
  let y : InvariantRow A := ⟨x, m, r, hr, f x m⟩
  obtain ⟨Y, hY⟩ := hp.finite
  obtain ⟨j, hj⟩ := Y.covers x rfl h.meets
  have he := hp.projects Y hY
  unfold InvariantExpansion.Projects at he
  rw [he, Finset.sum_eq_single j]
  · rw [Y.mass_eq_of_projection rationalComponentRatio j y hj h.meets hp hY rfl,
      InvariantRow.mass, unitStabilizer_card, Nat.cast_one, inv_one, one_mul]
  · intro k _ hne
    have hw : invariantWeight (G.component (Y.row k).rep.i).reductive S (K (Y.row k).rep.i)
        (Y.row k).rep.s = 0 := by
      by_contra hn
      have hk := h.same_of_weight (Y.row k).rep (A.orbital.injective (Y.label k)) hn
      exact hne (Y.unique k j (hk.trans (hj.symm rationalComponentRatio) rationalComponentRatio))
    obtain ⟨b, hb⟩ := hp.support (Y.row k) (Y.label k) (Y.meets k)
    rw [InvariantRow.mass, show (Y.row k).raw = _ from hY k, hb, hw, zero_mul, zero_mul, mul_zero,
      zero_mul]
  · simp

end Isolated
end TrivialQuotient
end Langlands.Stabilization.Geometric.Descent
