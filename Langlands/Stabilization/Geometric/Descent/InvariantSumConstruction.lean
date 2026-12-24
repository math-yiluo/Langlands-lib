import Langlands.Stabilization.Geometric.Descent.FibreRepresentatives
import Langlands.Stabilization.Geometric.Descent.InvariantSum

/-! # Assembling the invariant sum from bounded representatives -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

namespace InvariantTerm

variable {d : RationalFibre q (A.semisimple e)}

/-- Agreement at a rational point of the source, including its component. -/
def AtRep (X : InvariantTerm.{u,v,w,r} A e) (p : RationalFibre.BoundedRep K d) : Prop :=
  (⟨X.i, X.s⟩ : Σ i, (G.component i).points) = ⟨p.i, p.s⟩

private theorem transfer_point {i j : G.Index}
    {s : (G.component i).points} {t : (G.component j).points}
    (hs : (G.component i).Semisimple s) (ht : (G.component j).Semisimple t)
    (h : (⟨i, s⟩ : Σ a, (G.component a).points) = ⟨j, t⟩)
    (hb : BoundedOutside S t) :
    (⟨q.index i, RationalSS.ofPoint (rationalPoints.map (q.map i) s)
      (hs.map (q.map i))⟩ : RationalClasses Q.toMultipleGroup) =
      ⟨q.index j, RationalSS.ofPoint (rationalPoints.map (q.map j) t)
        (ht.map (q.map j))⟩ ∧ BoundedOutside S s := by
  obtain ⟨rfl, he⟩ := Sigma.mk.inj h
  cases he
  exact ⟨rfl, hb⟩

theorem AtRep.spec {X : InvariantTerm.{u,v,w,r} A e} {p : RationalFibre.BoundedRep K d}
    (h : X.AtRep p) : X.fibre = d ∧ BoundedOutside S X.s := by
  obtain ⟨he, hb⟩ := transfer_point (q := q) X.semisimple p.semisimple h p.bounded
  exact ⟨Subtype.ext (he.trans p.represents.symm), hb⟩

end InvariantTerm

namespace InvariantSum

variable (hint : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep K d)
    (X : ∀ (d : RationalFibre q (A.semisimple e))
      (_ : fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0),
        InvariantTerm.{u,v,w,r} A e)
    (hx : ∀ d h, (X d h).AtRep (R d h))

include hint hx in
/-- Use the image levels and the fixed representatives of rational conjugacy
classes. Only nonzero classes need descendant data. -/
def ofBoundedReps : InvariantSum.{u,v,w,r} A e K where
  levels := q.imageLevels K
  projects := q.imageLevels_index K
  rep d := d.val.2.rep
  represents d := d.val.2.mk_rep
  term := X
  atClass d h := (hx d h).spec.1
  bounded d h := (hx d h).spec.2
  integral d h := q.localSection_mem_quotientLevels (hint _) (X d h).image

theorem compatible_ofBoundedReps (Y : InvariantExpansion A e K)
    (raw : ∀ j, ∃ a : ℂ, (Y.row j).raw = invariantWeight
      (G.component (Y.row j).rep.i).reductive S (K (Y.row j).rep.i) (Y.row j).rep.s *
        (Nat.card ((Y.row j).rep.pair.stabilizer S) : ℂ)⁻¹ * a)
    (uses : ∀ d h, ∃ W : (X d h).Rows K, Y.Uses W) :
    (ofBoundedReps hint R X hx).Compatible Y := ⟨raw, uses⟩

/-- Uniformly for large sets of places, any pointwise condition on the
chosen terms can be carried into the sum. -/
theorem eventually_exists_of_boundedReps (q : GlobalCentralExtension G Q)
    (hcl : InducedClassNumberStatement.{u}) (hc : RationalComponentRatioStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ K : ∀ i, Levels (G.component i).G, (∀ i, HyperspecialOutside S (K i)) →
        (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
        ∀ (χ : q.globalKernel.Character) (T : GeometricTests χ S) (A : DistributionBasis χ S T)
          (e : A.Γ) (P : InvariantTerm.{u,v,w,r} A e → Prop),
          (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep K d),
            ∃ X : InvariantTerm.{u,v,w,r} A e, X.AtRep p ∧ P X) →
          ∃ Z : InvariantSum.{u,v,w,r} A e K, ∀ d h, P (Z.term d h) := by
  filter_upwards [RationalFibre.eventually_boundedRep q hcl hc] with S hb
  intro hS K hK hint χ T A e P hp
  let R := fun d h => Classical.choice (hb hS K hK hint χ (A.semisimple e) d h)
  choose X hx hP using fun d h => hp d (R d h)
  exact ⟨ofBoundedReps hint R X hx, hP⟩

end InvariantSum

end Langlands.Stabilization.Geometric.Descent
