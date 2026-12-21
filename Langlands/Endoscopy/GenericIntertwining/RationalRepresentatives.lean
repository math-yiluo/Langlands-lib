import Langlands.Endoscopy.GenericIntertwining.RationalLifts
import Langlands.GroupScheme.Rational.WeylPositiveCocharacter

/-! # Representatives at a fixed level and cocharacters in the middle frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct ClassicalTable SignedPermutation Induction

universe u

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


variable {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m}

variable [Mono i.hom.hom.left]

/-- An actual representative in the chosen level of one relative Weyl class. -/
structure Representative (K : OpenSubgroup Γ) (x : relativeWeylGroup i) where
  point : normalizerPoints i
  mem : (point : Γ) ∈ K
  class_eq : (QuotientGroup.mk point : relativeWeylGroup i) = x

/-- Select a representative using the given level. -/
def Level.choose (L : Level i K) (x : relativeWeylGroup i) : Representative K x where
  point := (L.representatives x).choose
  mem := (L.representatives x).choose_spec.1
  class_eq := (L.representatives x).choose_spec.2

variable {x y : relativeWeylGroup i}

/-- Transport a cocharacter of the torus by the relative Weyl action. -/
abbrev transport (x : relativeWeylGroup i) (s : cocharacterLattice S) :=
  CommGroupScheme.groupHom (relativeWeylCocharacterAction i x s) ≫ i

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
theorem Representative.conj (r : Representative K x) (s : cocharacterLattice S) :
    moved (CommGroupScheme.groupHom s ≫ i) (r.point : Γ) = transport x s := by
  refine Eq.trans ?_ (congrArg (fun v => transport v s) r.class_eq)
  rw [transport, relativeWeylCocharacterAction_mk]
  exact (groupHom_cocharacterAut_comp i r.point s).symm

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
theorem Representative.positions (r : Representative K x) (u : Representative K y)
    (s t e : cocharacterLattice S) :
    Positions i s t e (transport x⁻¹ s) (CommGroupScheme.groupHom t ≫ i)
      (transport y e) (r.point : Γ) (u.point : Γ) := by
  refine ⟨?_, rfl, ?_, u.point.property⟩
  · change moved (CommGroupScheme.groupHom (relativeWeylCocharacterAction i x⁻¹ s) ≫ i)
      (r.point : Γ) = _
    rw [r.conj, transport, map_inv]
    simp
  · rw [← u.conj, ← moved_mul, inv_mul_cancel]
    simp only [moved, innerIso_one_hom, Category.comp_id]

variable (L : Level i K) (H : BlockPairings i s t e d₀ d₁ d₂ v σ)
    (x y : relativeWeylGroup i)

/-- The first lift from the chamber transported back by the first class. -/
def BlockPairings.first : Lift (datum (transport x⁻¹ s))
    (datum (CommGroupScheme.groupHom t ≫ i)) :=
  ((L.choose x).positions (L.choose y) s t e).first H L

/-- The second lift from the middle chamber to the transported endpoint. -/
def BlockPairings.second : Lift (datum (CommGroupScheme.groupHom t ≫ i))
    (datum (transport y e)) :=
  ((L.choose x).positions (L.choose y) s t e).second H L

omit [LocallyOfFiniteType G.X.hom] in
theorem BlockPairings.positions : Positions i s t e (transport x⁻¹ s)
    (CommGroupScheme.groupHom t ≫ i) (transport y e)
    (H.first L x y).rep (H.second L x y).rep :=
  (L.choose x).positions (L.choose y) s t e

omit [LocallyOfFiniteType G.X.hom] in
theorem BlockPairings.mem : (H.first L x y).rep ∈ K ∧ (H.second L x y).rep ∈ K :=
  ⟨(L.choose x).mem, (L.choose y).mem⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- A correction in the level keeps the composite there. -/
theorem BlockPairings.composite_mem (z : (datum (transport x⁻¹ s)).M) (hz : (z : Γ) ∈ K) :
    ((H.first L x y).composite (H.second L x y) z).rep ∈ K :=
  K.mul_mem (K.mul_mem (H.mem L x y).2 (H.mem L x y).1) hz

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
