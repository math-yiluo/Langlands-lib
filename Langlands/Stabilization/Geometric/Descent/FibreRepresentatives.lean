import Langlands.Stabilization.Geometric.Descent.GlobalBoundedLift
import Langlands.Stabilization.Geometric.Descent.SemisimpleLift
import Langlands.Stabilization.Geometric.Descent.RationalDescentSum
import Langlands.Stabilization.Geometric.Descent.WeightConjugation

/-! # Bounded semisimple representatives of the rational fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) (K : ∀ i, Levels (G.component i).G)

/-- Images of the levels, reindexed by the components of the quotient. -/
def imageLevels : ∀ j, Levels (Q.component j).G :=
  (Equiv.piCongrLeft' (fun j => Levels (Q.component j).G)
    (Equiv.ofBijective q.index q.bijective).symm).symm
      (fun i => quotientLevels (q.map i) (K i))

@[simp] theorem imageLevels_index (i : G.Index) :
    q.imageLevels K (q.index i) = quotientLevels (q.map i) (K i) :=
  Equiv.piCongrLeft'_symm_apply_apply (fun j => Levels (Q.component j).G)
    (Equiv.ofBijective q.index q.bijective).symm (fun k => quotientLevels (q.map k) (K k)) i

end GlobalCentralExtension

namespace Descent.RationalFibre

variable {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {χ : q.globalKernel.Character} {c : χ.SS S}
    {K : ∀ i, Levels (G.component i).G}

/-- A representative in the source group with the outside conjugator used
for the levels of the descendant. -/
structure BoundedRep (K : ∀ i, Levels (G.component i).G) (d : RationalFibre q c) where
  i : G.Index
  s : (G.component i).points
  semisimple : (G.component i).Semisimple s
  represents : d.val = ⟨q.index i, RationalSS.ofPoint (rationalPoints.map (q.map i) s)
    (semisimple.map (q.map i))⟩
  bounded : BoundedOutside S s
  elliptic : IsElliptic (G.component i).reductive s
  g : AdelicGroupPoints F (G.component i).G
  conjugates : ConjugatesOutside S (K i) s g

variable {d : RationalFibre q c}

theorem BoundedRep.localizes (p : BoundedRep K d) :
    quotientClass q c =
      ⟨q.indicesAt S (G.indices S p.i), ConjClasses.mk (q.quotientAt S p.i p.s)⟩ := by
  rw [← d.property, p.represents]
  exact congrArg (fun a : Q.Points S =>
    (⟨a.1, ConjClasses.mk a.2⟩ : LocalComponentClasses Q S))
      (q.quotientAt_eq S p.i p.s).symm

theorem BoundedRep.weight_ne_zero (p : BoundedRep K d) (hc : RationalComponentRatioStatement.{u}) :
    fibreWeight q c (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 := by
  let x := rationalPoints.map (q.map p.i) p.s
  let a := RationalSS.ofPoint x (p.semisimple.map (q.map p.i))
  let f := fun u : RationalClasses Q.toMultipleGroup =>
    invariantWeight (Q.component u.1).reductive S (q.imageLevels K u.1) u.2.rep
  change f d.val ≠ 0
  rw [p.represents]
  change invariantWeight (Q.component (q.index p.i)).reductive S
    (q.imageLevels K (q.index p.i)) a.rep ≠ 0
  rw [q.imageLevels_index]
  have he : IsConj a.rep x := ConjClasses.mk_eq_mk_iff_isConj.mp a.mk_rep
  rw [invariantWeight_eq_of_isConj _ _ _ he, invariantWeight_ne_zero_iff]
  refine ⟨?_, AdelicGroupPoints.map F _ _ (q.map p.i) p.g, ?_⟩
  · exact ((q.toCentralExtension.componentQuotient p.i).isElliptic_iff hc p.s).mp p.elliptic
  · simp only [x, ConjugatesOutside, AdelicGroupPoints.atPlace_map, localSection_map,
      ← map_inv, ← map_mul]
    exact fun v hv => Subgroup.mem_map_of_mem _ (p.conjugates v hv)

theorem fibreWeight_eq (rep : ∀ a : RationalFibre q c, (Q.component a.val.1).points)
    (hrep : ∀ a, ConjClasses.mk (rep a) = a.val.2.val)
    (L : ∀ j, Levels (Q.component j).G) (d : RationalFibre q c) :
    fibreWeight q c L rep d = fibreWeight q c L (fun a => a.val.2.rep) d :=
  invariantWeight_eq_of_isConj _ _ _
    (ConjClasses.mk_eq_mk_iff_isConj.mp ((hrep d).trans d.val.2.mk_rep.symm))

theorem eventually_boundedRep (q : GlobalCentralExtension G Q)
    (hcl : InducedClassNumberStatement.{u}) (hc : RationalComponentRatioStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ K : ∀ i, Levels (G.component i).G, (∀ i, HyperspecialOutside S (K i)) →
        (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
        ∀ (χ : q.globalKernel.Character) (c : χ.SS S) (d : RationalFibre q c),
          fibreWeight q c (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
            Nonempty (BoundedRep K d) := by
  filter_upwards [q.eventually_weight_ne_zero_iff hcl hc] with S h
  rintro hS K hK hint χ c ⟨⟨j, a⟩, ha⟩ hw
  obtain ⟨i, rfl⟩ := q.bijective.surjective j
  change invariantWeight _ S (q.imageLevels K (q.index i)) a.rep ≠ 0 at hw
  rw [q.imageLevels_index] at hw
  obtain ⟨s, ⟨he, hb⟩, hell, g, hg⟩ := (h hS i _ (hK i) (hint i) _).mp hw
  have hs := (q.toCentralExtension.semisimple_map_iff i s).mp (he.symm ▸ a.semisimple)
  refine ⟨⟨i, s, hs, ?_, (G.boundedOutside_iff i).mp hb, hell, g, hg⟩⟩
  apply congrArg (Sigma.mk (q.index i))
  apply Subtype.ext
  change a.val = ConjClasses.mk (rationalPoints.map (q.map i) s)
  rw [he, RationalSS.mk_rep]

end Descent.RationalFibre

end Langlands.Stabilization.Geometric
