import Langlands.Stabilization.Geometric.Descent.DescendantSlice
import Langlands.Stabilization.Geometric.Descent.CompatibleExpansion

/-! # The ordinary sum from rows on the inherited Jordan slices -/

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

namespace InvariantSum

variable (Z : InvariantSum.{u,v,w,r} A e K)

theorem levels_eq_image : Z.levels = q.imageLevels K := by
  funext j
  obtain ⟨i, rfl⟩ := q.bijective.surjective j
  exact (Z.projects i).trans (q.imageLevels_index K i).symm

/-- The outer weight can use any representatives of the rational classes. -/
theorem weight_eq_image (b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points)
    (hb : ∀ d, ConjClasses.mk (b d) = d.val.2.val) (d : RationalFibre q (A.semisimple e)) :
    Z.weight d = fibreWeight q (A.semisimple e) (q.imageLevels K) b d := by
  unfold weight
  rw [Z.levels_eq_image]
  exact (RationalFibre.fibreWeight_eq Z.rep Z.represents _ d).trans
    (RationalFibre.fibreWeight_eq b hb _ d).symm

end InvariantSum

/-- Data at a bounded representative, using the inherited character, the
localized subgroup and the raw invariant coefficients on rational pairs. -/
structure InvariantSliceRows (a : RawInvariant χ S)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    {d : RationalFibre q (A.semisimple e)} (p : RationalFibre.BoundedRep K d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  data : InvariantSliceData.{u,v,w,r} hS p E
  rows : data.term.Rows K
  complete : rows.Complete
  raw : ∀ b, a.Realized (rows.row b)

namespace InvariantSliceRows

variable {a : RawInvariant χ S} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    (hint : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels K) (fun u => u.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep K d)
    (X : ∀ d h, InvariantSliceRows.{u,v,w,r} a hS (R d h))

/-- Assemble the invariant sum from slice data at the contributing classes. -/
def sum : InvariantSum.{u,v,w,r} A e K :=
  InvariantSum.ofBoundedReps hint R (fun d h => (X d h).data.term)
    (fun d h => (X d h).data.atRep)

def completeRows : (sum hint R X).CompleteRows a where
  rows d h := (X d h).rows
  complete d h := (X d h).complete
  raw d h := (X d h).raw

/-- For sufficiently large sets of places, only pointwise data at bounded
representatives are needed to obtain a sum with complete rows. -/
theorem eventually_exists (q : GlobalCentralExtension G Q)
    (hcl : InducedClassNumberStatement.{u}) (hc : RationalComponentRatioStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop,
      ∀ (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
        (K : ∀ i, Levels (G.component i).G), (∀ i, HyperspecialOutside S (K i)) →
        (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
        ∀ (χ : q.globalKernel.Character) (T : GeometricTests χ S) (A : DistributionBasis χ S T)
          (e : A.Γ) (a : RawInvariant χ S),
          (∀ (d : RationalFibre q (A.semisimple e)) (p : RationalFibre.BoundedRep K d),
            Nonempty (InvariantSliceRows.{u,v,w,r} a hS p)) →
          ∃ Z : InvariantSum.{u,v,w,r} A e K, Nonempty (Z.CompleteRows a) ∧
            ∀ d h, ∃ (p : RationalFibre.BoundedRep K d) (Y : InvariantSliceRows.{u,v,w,r} a hS p),
              Z.term d h = Y.data.term := by
  filter_upwards [RationalFibre.eventually_boundedRep q hcl hc] with S h
  intro hS K hK hint χ T A e a hy
  let R := fun d hd => Classical.choice (h hS K hK hint χ (A.semisimple e) d hd)
  let X := fun d hd => Classical.choice (hy d (R d hd))
  exact ⟨sum hint R X, ⟨completeRows hint R X⟩, fun d hd => ⟨R d hd, X d hd, rfl⟩⟩

/-- Given the raw projection and the invariant descent comparison, use the
sum of these slices for every choice of outer representatives. -/
theorem descent (hc : RationalComponentRatioStatement.{u}) (hK : ∀ i, HyperspecialOutside S (K i))
    (hd : InvariantDescentStatement.{u,v,w,r}) {C : CoefficientFamilies.{u,v,w,r} A}
    (ha : a.Projection C e K) (he : e ∈ A.Γell) (hadm : A.admissibleΓ e)
    (b : ∀ d : RationalFibre q (A.semisimple e), (Q.component d.val.1).points)
    (hb : ∀ d, ConjClasses.mk (b d) = d.val.2.val) :
    (Function.support fun d => fibreWeight q (A.semisimple e) (q.imageLevels K) b d *
      (sum hint R X).inner d).Finite ∧
    C.aEll e = rationalDescentSum q (A.semisimple e) (q.imageLevels K) b (sum hint R X).inner := by
  have h := (completeRows hint R X).descent hc hK hd ha hS he hadm
  unfold InvariantSum.value rationalDescentSum at h
  unfold rationalDescentSum
  have hw := (sum hint R X).weight_eq_image b hb
  unfold InvariantSum.weight at hw h
  simp only [hw] at h
  exact h

end InvariantSliceRows

end Langlands.Stabilization.Geometric.Descent
