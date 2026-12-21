import Langlands.Endoscopy.SimultaneousTransfer.StableRestriction
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M}

local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

private theorem adjointAt_geometric (α : G ≅ G) (p : rationalPoints G) :
    (adjointAt (geometricTwist α) (up G p)).hom = (bc).map (adjointAt α p).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
    baseChange_innerIso_hom]
  rfl

/-- The fixed Borel pair over the algebraic closure remains a fixed pair
when the ground field is replaced by that closure. -/
theorem TwistedSemisimple.geometric {p : rationalPoints G} (h : TwistedSemisimple α p) :
    TwistedSemisimple (geometricTwist α) (up G p) := by
  obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, e, d, he, hd⟩ := h
  let b := toAlgebraicClosure Ω
  let R := GroupScheme.baseChange b
  have hb : Function.Bijective (algebraMap Ω (AlgebraicClosure Ω)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨R.obj B, (CommGroupScheme.baseChange b).obj T, R.map i, R.map j,
    ⟨hi.baseChange_of_bijective _ hb, hj.baseChange_fieldIso (RingEquiv.ofBijective _ hb),
      R.map f, ?_⟩, R.mapIso e, R.mapIso d, ?_, ?_⟩
  · rw [← R.map_comp, hf]
  · change R.map i ≫ R.map (adjointAt (geometricTwist α) (up G p)).hom = _
    rw [adjointAt_geometric, ← R.map_comp, ← Functor.mapIso_hom, he, R.map_comp, Functor.mapIso_hom]
  · change R.map j ≫ R.map (adjointAt (geometricTwist α) (up G p)).hom = _
    rw [adjointAt_geometric, ← R.map_comp, ← Functor.mapIso_hom, hd, R.map_comp, Functor.mapIso_hom]

/-- Strong regularity passes to the geometric point by base change of the
full fixed group and its identity component. -/
theorem RegularModel.geometric {p : rationalPoints G} (m : RegularModel α p) :
    Nonempty (RegularModel (geometricTwist α) (up G p)) := by
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
  refine ⟨{ semisimple := m.semisimple.geometric, Z := (bc).obj m.Z, i := (bc).map m.i,
            represents := ?_,
            commutative := ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj Z).comm,
            torus := ?_ }⟩
  · rw [adjointAt_geometric, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  · exact IsTorus.of_iso (IdentityComponent.baseChangeIso m.Z (algebraMap F Ω)).symm
      (m.torus.baseChange (K := Ω))

/-- The class of an extended rational point is invariant since the point is fixed. -/
theorem invariantClass_of_rational (α : G ≅ G) (p : rationalPoints G) :
    InvariantClass α (up G p) := by
  intro τ
  have h := rationalConjugate_rationalExtend F Ω G τ p
  rw [rationalExtend_eq_baseChangeBasePoint] at h
  have he := congrArg (baseChangeCoeffEquiv F Ω G) h
  rw [baseChangeCoeffEquiv_rationalConjugate] at he
  refine ⟨1, ?_⟩
  rw [show (rationalTwist (geometricTwist α)).conj 1 (up G p) = up G p from
    ((rationalTwist _).centralizer _).one_mem]
  exact congrArg (fun x => x.left) he

open scoped PointInstances
variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]

/-- The twisted chart, including its translation by the origin, commutes
with extension of rational points. -/
theorem LeviCoordinates.geometricInclusion_baseChangeBasePoint (L : LeviCoordinates α β)
    (p : rationalPoints M) : L.geometricInclusion (up M p) = up G (L.chart.j p) := by
  have h : L.geometricInclusion (rationalExtend F Ω M p) =
      rationalExtend F Ω G (L.chart.j p) := by
    rw [LeviCoordinates.geometricInclusion, L.origin, L.points, map_mul,
      GaloisPointComparison.rationalExtend_map F Ω (L.levi ≫ L.incl),
      rationalExtend_eq_baseChangeBasePoint F Ω G L.z]
  simpa only [rationalExtend_eq_baseChangeBasePoint] using h

namespace LeviCoordinates

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]

/-- Descent for the two geometric classes of a common rational regular point. -/
theorem corresponds_regular (L : LeviCoordinates α β) (p : L.regular) :
    L.Corresponds (rationalFiber β (up M p.val.val))
      (rationalFiber α (up G (L.chart.j p.val.val))) := by
  rw [← L.geometricInclusion_baseChangeBasePoint]
  refine leviClassDescent G M α β L ⟨up M p.val.val, p.val.property.some.geometric⟩ ?_
    (invariantClass_of_rational β p.val.val)
  change Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion (up M p.val.val)))
  rw [L.geometricInclusion_baseChangeBasePoint]
  exact (L.ambient p).property.some.geometric

/-- The image of a transversal is itself a transversal. Ambient geometric
conjugates must be regular to apply coverage on the rational fiber. -/
theorem stable_transversal (L : LeviCoordinates α β) (p : L.regular)
    (reg : ∀ q, geometricConjugate α (L.ambient p).val q → Nonempty (RegularModel α q))
    (R : StableRepresentatives β p.val) :
    ∃ Q : StableRepresentatives α (L.ambient p), ∃ e : ↥R.reps ≃ ↥Q.reps,
      ∀ r, L.chart.j r.val.val = (e r).val.val := by
  have c := L.corresponds_regular p
  have mem (r : ↥R.reps) : r.val.val ∈ rationalFiber β (up M p.val.val) :=
    ⟨r.val.property, R.stable r.val r.property⟩
  have sep (r s : ↥R.reps) (g : rationalPoints G)
      (hg : (rationalTwist α).conj g (L.chart.j r.val.val) = L.chart.j s.val.val) : r = s := by
    obtain ⟨m, -, hm⟩ := c.reflects _ (mem r) _ (mem s) ⟨g, Subgroup.mem_top _, hg⟩
    exact Subtype.ext (R.unique _ r.property _ s.property m hm)
  let f : ↥R.reps ↪ Regular α :=
    { toFun := fun r => ⟨L.chart.j r.val.val, (c.image _ (mem r)).1⟩
      inj' := by
        intro r s h
        exact sep r s 1 (((rationalTwist α).centralizer (L.chart.j r.val.val)).one_mem.trans
          (congrArg Subtype.val h)) }
  let Q : StableRepresentatives α (L.ambient p) :=
    { reps := Finset.univ.map f
      stable := by
        intro z hz
        obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hz
        exact (c.image _ (mem r)).2
      covers := by
        intro q hq
        obtain ⟨b, hb, g, -, hg⟩ := c.covers q ⟨reg q hq, hq⟩
        obtain ⟨r, hr, m, hm⟩ := R.covers b hb.2
        refine ⟨f ⟨r, hr⟩, Finset.mem_map_of_mem f (Finset.mem_univ _), L.chart.i m * g, ?_⟩
        have he : (rationalTwist α).conj (L.chart.i m) (L.chart.j r.val) = L.chart.j b := by
          rw [← hm, TwistedSpace.conj, TwistedSpace.conj, L.chart.right, L.chart.left, map_inv]
        change (rationalTwist α).conj _ (L.chart.j r.val) = q
        rw [TwistedSpace.conj_mul, he, hg]
      unique := by
        intro y hy z hz g hg
        obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hz
        exact congrArg f (sep r s g hg) }
  let e : ↥R.reps ≃ ↥(Finset.univ : Finset ↥R.reps) :=
    (Equiv.subtypeUnivEquiv (fun r => Finset.mem_univ r)).symm
  exact ⟨Q, e.trans (Finset.equivMap f Finset.univ), fun _ => rfl⟩

end LeviCoordinates

/-- The upstairs Levi inclusion carries any given stable transversal of a
common regular point bijectively onto a stable transversal in the ambient group. -/
theorem stableClassRestriction : StableClassRestrictionStatement.{u} := by
  intro F _ _ _ _ _ H J M N _ _ _ _ _ _ _ _ θ φ σ ψ E B L p R
  obtain ⟨m⟩ := (L.up.ambient p).property
  have hJ := E.upstairs.isConnectedReductive
  exact L.up.stable_transversal p (fun _ h => StableRepresentatives.regular_of_geometric hJ m
    (StableRepresentatives.full_torus hJ E.innerUp m) h) R

end Langlands.Endoscopy.SimultaneousTransfer
