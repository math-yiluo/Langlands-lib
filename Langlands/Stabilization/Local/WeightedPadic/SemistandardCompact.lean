import Langlands.BruhatTits.Iwasawa.PointProducts
import Langlands.BruhatTits.SpecialCompact.Properties
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.Rational.LeviRetraction

/-! # Compact subgroups for simultaneous Iwasawa charts -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme BruhatTits BruhatTits.SpecialCompact Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- A full lattice preserved by the adjoint action of the compact subgroup.
Each cocharacter splits the lattice into its positive and nonpositive parts. -/
def HasChamberLieLattice {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
    (K : Subgroup (rationalPoints G)) : Prop :=
  ∃ L : Submodule 𝒪[F] (GenericLie 𝒪[F] G), Submodule.IsLattice F L ∧
    (∀ k ∈ K, L.map (GenericLie.adjoint 𝒪[F] k) = L) ∧
    ∀ (ξ : cocharacterLattice S) (X : GenericLie 𝒪[F] G), X ∈ L →
      ∃ Y ∈ L, ∃ Z ∈ L, X = Y + Z ∧
        GenericLie.equiv 𝒪[F] G Y ∈ (⨆ χ, ⨆ (_ : 0 < latticePairing S χ ξ), weightSpace i χ) ∧
        GenericLie.equiv 𝒪[F] G Z ∈ (⨆ χ, ⨆ (_ : latticePairing S χ ξ ≤ 0), weightSpace i χ)

/-- Compact data for all parabolics and the splitting at every cocharacter
of the chosen torus. -/
structure SemistandardCompact {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
    (K : Subgroup (rationalPoints G)) : Prop where
  maximal : IsCompactOpenMaximal F K
  products : Iwasawa.AlgebraicParabolicProducts K
  weyl : HasWeylRepresentatives i K
  split : ∀ ξ : cocharacterLattice S, ∀ {m u : rationalPoints G},
    m ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) →
    u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) →
    (m * u ∈ K ↔ m ∈ K ∧ u ∈ K)
  lattice : HasChamberLieLattice i K

/-- One compact for a prescribed maximal split torus. Its literal preimage
has the same properties in each Levi defined by a cocharacter of the torus. -/
def SemistandardCompactStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (_hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∃ K : Subgroup (rationalPoints G), SemistandardCompact i K ∧
      ∀ (ξ : cocharacterLattice S) {M : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom M.X.hom] (j : M ⟶ G) (s : S.toGrp ⟶ M),
        (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy j →
        s ≫ j = i → SemistandardCompact s (K.comap (rationalPoints.map j))

#check SemistandardCompactStatement

/-- The parabolic point product supplies the factorization for any chart
using this parabolic, independently of the compact used to define the chart. -/
theorem SemistandardCompact.factor {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {K : Subgroup (rationalPoints G)} (h : SemistandardCompact i K)
    {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β) (g : rationalPoints G) :
    ∃ (m : rationalPoints M) (u : L.chart.U) (k : K), g = L.chart.i m * u.val * k.val := by
  have hg : g ∈ ((rationalPoints.map L.incl).range : Set (rationalPoints G)) * K := by
    rw [← (h.products _ L.incl L.parabolic).1]
    exact Set.mem_univ _
  obtain ⟨_, ⟨p, rfl⟩, k, hk, rfl⟩ := Set.mem_mul.mp hg
  let _ := L.decomposition
  let m : rationalPoints M := leviComponent L.levi L.radical p
  let n : rationalPoints L.U := radicalComponent L.levi L.radical p
  have hp : rationalPoints.map L.levi m * rationalPoints.map L.radical n = p :=
    leviComponent_mul_radicalComponent L.levi L.radical p
  refine ⟨m, ⟨rationalPoints.map (L.radical ≫ L.incl) n, ?_⟩, ⟨k, hk⟩, ?_⟩
  · rw [L.range]
    exact ⟨n, rfl⟩
  · rw [L.points, ← hp, map_mul]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end Langlands.Stabilization.Local.WeightedPadic
