import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Geometry.Building.TameDescent.BuildingDescent

/-! # The lattice identification through a tamely ramified splitting field

This module reduces `FacetKPLatticeStatement` to two statements about base change
to a finite tamely ramified Galois extension `l/F`:

* `KPLieTameDescentStatement`: the Moy–Prasad Lie lattices descend along the
  embedding `ι : B(G) → B(G_l)` of tamely ramified descent,
  `𝔤(F)_{y,r} = 𝔤(F) ∩ 𝔤(l)_{ι(y), e r}`;
* `FacetTameSplitLatticeStatement`: over a finite tamely ramified Galois
  extension `l` over which the chart's root vectors are defined, the rational
  split-bound lattices of a normalized chart are the Moy–Prasad lattices of a
  `Gal(l/F)`-fixed point of `B(G_l)`, at depths multiplied by the ramification
  index.

The theorem `facetKPLattice_of_tameSplit` derives `FacetKPLatticeStatement`
from these two statements, `KPAdjointCompatibleStatement`,
`GaloisBuildingActionStatement` and `TameBuildingDescentStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- **Tamely ramified descent of the Moy–Prasad Lie lattices (KP Proposition 12.9.4
and §13.3.1).** In a valid assignment with unramified descent, let `l/F` be a finite
Galois extension whose valuation extends that of `F`, with ramification index `e`
prime to the residue characteristic, `ρ` an action of `Gal(l/F)` on `B(G_l)` and
`ι : B(G) → B(G_l)` a tamely ramified descent embedding for `ρ`. For every point
`y` of `B(G)`, real depth `r` and `X ∈ 𝔤(F)`, `X` lies in `𝔤(F)_{y,r}` exactly
when its image in `𝔤(l)` lies in `𝔤(l)_{ι(y), e r}`. -/
def KPLieTameDescentStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      ∀ (hP : (𝔅.datum F G hG).base.SatisfiesApartmentAxioms)
        (hL : (kpLieFiltration (𝔅.datum F G hG) hP).IsAdjointCompatible)
        (hPl : (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)).base.SatisfiesApartmentAxioms)
        (hLl : (kpLieFiltration (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)) hPl).IsAdjointCompatible)
        (y : 𝔅.building F G hG) (r : ℝ) (X : GenericLie 𝒪[F] G),
        X ∈ (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y r ↔
          GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
            (kpLieFiltration (𝔅.datum l (baseChanged F l G)
              (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl
              (emb y) ((e : ℝ) * r)

/-- **Lattice identification over a tamely ramified splitting field.** Under the
hypotheses of `FacetKPLatticeStatement`, there are a finite Galois extension `l/F`
whose valuation extends that of `F`, with ramification index `e` prime to the
residue characteristic, and an `F`-embedding `j : l → F^sep` such that the root
vectors of the chart are fixed by every element of `Gal(F^sep/F)` fixing `j(l)`,
and such that for every action `ρ` of `Gal(l/F)` on `B(G_l)` there is a
`ρ`-fixed point `h • x'` of `B(G_l)`, with `x'` in the apartment of the datum of
`G_l`, at which the image in `𝔤(l)` of every `X ∈ 𝔤(F)` satisfies:
`X` lies in the split-bound set of the chart at `v` and depth `d` exactly when
`X ∈ Ad(h) 𝔤(l)_{x', e d}`. -/
def FacetTameSplitLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ}
    (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    ∃ (l : Type u) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
      (_ : IsNonarchimedeanLocalField l) (_ : Algebra F l) (_ : FiniteDimensional F l)
      (_ : IsGalois F l) (e : ℕ) (j : l →ₐ[F] SeparableClosure F),
      IsValuationExtension F l ∧ IsRamificationIndex F l e ∧ ¬ ringChar 𝓀[F] ∣ e ∧
      (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (∀ z : l, σ (j z) = j z) →
        ∀ a : R, σ • C.root a = C.root a) ∧
      ∀ (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l C.G C.redG)),
        𝔅.IsGaloisBuildingAction F l C.G C.redG ρ →
        ∀ hPl : (𝔅.datum l (baseChanged F l C.G)
          (isConnectedReductive_baseChanged F l C.G C.redG)).base.SatisfiesApartmentAxioms,
        ∃ (x' : (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)).base.Apartment)
          (h : rationalPoints (baseChanged F l C.G)),
          (∀ σ : l ≃ₐ[F] l, ρ σ (h • (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x') =
            h • (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x') ∧
          ∀ (d : ℚ) (X : RationalLie.Space C.G),
            C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val ↔
              GenericLie.adjoint 𝒪[l] h⁻¹
                  (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l C.G
                    ((GenericLie.equiv 𝒪[F] C.G).symm X)) ∈
                (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
                  (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).lieFiltrationReal x'
                  ((e : ℝ) * (d : ℝ))

section Reduction

/-- Membership in `Ad(g) M` is membership of the `Ad(g⁻¹)`-translate in `M`. -/
private theorem mem_map_adjoint_iff {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (g : rationalPoints G) (M : Submodule 𝒪[F] (GenericLie 𝒪[F] G))
    (X : GenericLie 𝒪[F] G) :
    X ∈ M.map (GenericLie.adjoint 𝒪[F] g) ↔ GenericLie.adjoint 𝒪[F] g⁻¹ X ∈ M := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one]
    exact hY
  · intro hX
    refine ⟨_, hX, ?_⟩
    rw [← GenericLie.adjoint_mul, mul_inv_cancel, GenericLie.adjoint_one]

open ParahoricBuildingData.LieFiltrationData in
/-- **Reduction of the lattice identification to a tamely ramified splitting
field.** The split identification over `l`, the tamely ramified descent of the
Moy–Prasad Lie lattices, the descent of the lattices to the reduced building,
the existence of the Galois action on `B(G_l)` and tamely ramified descent of
the building give `FacetKPLatticeStatement`. -/
theorem facetKPLattice_of_tameSplit
    (hS : FacetTameSplitLatticeStatement.{i,x,y,r,u})
    (hT : KPLieTameDescentStatement.{u})
    (hA : KPAdjointCompatibleStatement.{u})
    (hGal : GaloisBuildingActionStatement.{u})
    (hD : TameBuildingDescentStatement.{u}) :
    FacetKPLatticeStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal hpos hP
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, hp, -, hsplit⟩ :=
    hS 𝔅 hV hU hgood hrank hnorm hreal hpos
  obtain ⟨ρ, hρ⟩ := hGal 𝔅 hV F l hval C.G C.redG
  have hPl := (hV l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)).affineRootSystem.apartmentAxioms
  obtain ⟨x', h, hfix, hlat⟩ := hsplit ρ hρ hPl
  obtain ⟨emb, hemb⟩ := hD 𝔅 hV hU F l hval e he hp C.G C.redG ρ hρ
  obtain ⟨yF, hyF⟩ : (h • (𝔅.datum l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x' :
        𝔅.baseChangeBuilding F l C.G C.redG) ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hfix
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F C.G C.redG).exists_smul_apartmentMap yF
  have hL := hA 𝔅 hV hU F C.G C.redG hP
  have hLl := hA 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) hPl
  refine ⟨x, g, fun d X => (hlat d X).trans ?_⟩
  have hT' := hT 𝔅 hV hU F l hval e he hp C.G C.redG ρ hρ emb hemb hP hL hPl hLl
    (g • (𝔅.buildingData F C.G C.redG).apartmentMap x) (d : ℝ)
    ((GenericLie.equiv 𝒪[F] C.G).symm X)
  rw [← mem_map_adjoint_iff, ← lieFiltrationOnBuilding_smul_apartmentMap hLl, ← hyF, ← hT',
    lieFiltrationOnBuilding_smul_apartmentMap hL, mem_map_adjoint_iff]

end Reduction

end Langlands.Endoscopy.Weighted.Facet
