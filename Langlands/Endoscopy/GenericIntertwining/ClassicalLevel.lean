import Langlands.Endoscopy.GenericIntertwining.RationalLevel
import Langlands.Endoscopy.GenericIntertwining.FlatTest
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.GroupScheme.SymplecticMatrix.Roots
import Langlands.GroupScheme.SymplecticMatrix.Reductive
import Langlands.GroupScheme.OrthogonalMatrix.Reductive
import Langlands.GroupScheme.OrthogonalMatrix.Automorphism.TorusNormalization
import Langlands.GroupScheme.OddOrthogonalMatrix.Reductive
import Langlands.GroupScheme.OddOrthogonalMatrix.Roots

/-! # A common special compact for the classical Weyl integral and flat sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

universe u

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
    [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}

local notation "Γ" => RationalPoint k G.X

/-- A single compact open subgroup for the lifts, the volume calculations and
all dynamic parabolics, including those obtained by conjugation. -/
structure CompactModel (i : S.toGrp ⟶ G) where
  K : OpenSubgroup Γ
  compact : IsCompact (K : Set Γ)
  level : Level i K
  products : BruhatTits.Iwasawa.DynamicParabolicProducts K.toSubgroup

namespace CompactModel

/-- Choose the subgroup at a special vertex in the apartment for `i`. -/
def atTorus (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) : CompactModel i := by
  apply Classical.choice
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨d, hd⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨K, hc, ⟨_, _, _, _, _, _, hp, he⟩, hI, _⟩ :=
    HarishChandraSchwartz.hasSpecialPacketCompact hi d hG hd
  rw [he] at hp
  exact ⟨K, hc, ⟨hG, hi, hp.2.2.1, d, hd, hp.2.2.2⟩, hI.2.1⟩

variable [LocallyOfFiniteType G.X.hom] (C : CompactModel i)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

omit [LocallyOfFiniteType G.X.hom] in
/-- The product order needed for right translation in the induced representation. -/
theorem iwasawa (x : Γ) : ∃ (p : (datum χ).P) (a : C.K.toSubgroup), x = p.val * a.val := by
  have hx : x ∈ (Set.univ : Set Γ) := Set.mem_univ _
  rw [(C.products χ).1] at hx
  obtain ⟨p, hp, a, ha, h⟩ := hx
  exact ⟨⟨p, hp⟩, ⟨a, ha⟩, h.symm⟩

theorem sections_ext {E : Type*} [AddCommGroup E] [Module ℂ E]
    {π : Representation ℂ (datum χ).M E} {f g : (datum χ).sections π}
    (h : ∀ x ∈ C.K, (datum χ).eval π f x = (datum χ).eval π g x) : f = g :=
  Parabolic.eq_of_eval (C.iwasawa χ) h

section Split

variable (l : Type) [Fintype l] [DecidableEq l] (k)

/-- The split symplectic group at its diagonal torus. -/
def symplectic : CompactModel (SymplecticMatrix.diagonalTorus l (CommRingCat.of k)) :=
  atTorus (SymplecticMatrix.isConnectedReductive (l := l) (K := k))
    ((SymplecticMatrix.isMaximalTorus_diagonalTorus l k).isMaximalSplitTorus
      (SymplecticMatrix.isSplitTorus_diagonalTorus l k))

variable [Nontrivial l]

/-- The identity component of the split even orthogonal group. -/
def evenOrthogonal : CompactModel (OrthogonalMatrix.identityTorus l k) :=
  atTorus (OrthogonalMatrix.isConnectedReductive_identityComponent l k)
    (OrthogonalMatrix.isMaximalSplitTorus_identityTorus l k)

/-- The identity component of the split odd orthogonal group. -/
def oddOrthogonal : CompactModel (OddOrthogonalMatrix.identityTorus l k) :=
  atTorus (OddOrthogonalMatrix.identityReductive l k)
    ((OddOrthogonalMatrix.isMaximalTorus_identityTorus l k).isMaximalSplitTorus
      (OddOrthogonalMatrix.isSplitSubtorus_diagonalTorus l k).1)

end Split
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
