import Langlands.Endoscopy.Weighted.FacetKPTame

/-! # The tame splitting field of a chart and the split point over it

This module splits `FacetTameSplitLatticeStatement` (module
`Langlands.Endoscopy.Weighted.FacetKPTame`) into two statements:

* `FacetTameSplitFieldStatement`: a chart realizing a transport is defined over a
  finite tamely ramified Galois extension `l/F` inside `F^sep`
  (`Chart.RationalOver`);
* `FacetTameSplitPointStatement`: over every finite Galois extension `l/F` with
  the valuation and ramification hypotheses of tame descent over which the chart is
  defined, the rational split-bound sets of a normalized chart at a position are
  the Moy–Prasad lattices of a `Gal(l/F)`-fixed point of `B(G_l)`, at depths
  multiplied by the ramification index.

The theorem `facetTameSplitLattice_of_fieldPoint` derives
`FacetTameSplitLatticeStatement` from these two statements. -/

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

section Rational

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- The chart `C` is defined over the image of an `F`-embedding `j : l → F^sep`:
every automorphism `σ` of `F^sep/F` fixing `j(l)` pointwise acts on the toral
coordinates of the chart through its action on their values,
`σ · expand (X, 0) = expand (σ ∘ X, 0)`, and fixes every root vector of the chart. -/
structure Chart.RationalOver (C : Chart R P) {l : Type*} [Field l] [Algebra F l]
    (j : l →ₐ[F] SeparableClosure F) : Prop where
  tangent (σ : Gal(K/F)) : (∀ z : l, σ (j z) = j z) →
    ∀ X : ToralPoint D K, σ • C.expand (X, 0) = C.expand ((galoisValues σ).comp X, 0)
  root (σ : Gal(K/F)) : (∀ z : l, σ (j z) = j z) → ∀ a : R, σ • C.root a = C.root a

end Rational

/-- **A tamely ramified splitting field of a chart.** For a chart `C` realizing a
transport `t`, there are a finite Galois extension `l/F` whose valuation extends that
of `F`, with ramification index `e` prime to the residue characteristic, and an
`F`-embedding `j : l → F^sep` over whose image the chart is defined
(`Chart.RationalOver`). -/
def FacetTameSplitFieldStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k},
    C.Realizes t →
    ∃ (l : Type u) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
      (_ : IsNonarchimedeanLocalField l) (_ : Algebra F l) (_ : FiniteDimensional F l)
      (_ : IsGalois F l) (e : ℕ) (j : l →ₐ[F] SeparableClosure F),
      IsValuationExtension F l ∧ IsRamificationIndex F l e ∧ ¬ ringChar 𝓀[F] ∣ e ∧
      C.RationalOver j

/-- **The split point over a splitting field of the chart.** Under the hypotheses of
`FacetKPLatticeStatement`, let `l/F` be a finite Galois extension whose valuation
extends that of `F`, with ramification index `e` prime to the residue characteristic,
and `j : l → F^sep` an `F`-embedding over whose image the chart is defined. For every
action `ρ` of `Gal(l/F)` on `B(G_l)` and every proof `hPl` of the apartment axioms of
the datum of `G_l`, there are an apartment point `x'` of that datum and `h ∈ G(l)`
such that `h • x'` is fixed by every `ρ σ` and, for every rational `d` and every
`X ∈ 𝔤(F)`, `X` lies in the split-bound set of the chart at `v` and depth `d` exactly
when the image of `X` in `𝔤(l)` lies in `Ad(h) 𝔤(l)_{x', e d}`. -/
def FacetTameSplitPointStatement : Prop :=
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
    ∀ (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
      (e : ℕ) (j : l →ₐ[F] SeparableClosure F),
      IsValuationExtension F l → IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      C.RationalOver j →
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

/-- **Reduction of the tame split identification to a splitting field and the split
point over it.** A tamely ramified splitting field of the chart and the split point
over every such field give `FacetTameSplitLatticeStatement`; the root clause of the
latter is the root clause of `Chart.RationalOver`. -/
theorem facetTameSplitLattice_of_fieldPoint
    (hF : FacetTameSplitFieldStatement.{i,x,y,r,u})
    (hP : FacetTameSplitPointStatement.{i,x,y,r,u}) :
    FacetTameSplitLatticeStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal hpos
  obtain ⟨l, iF, iV, iT, iL, iA, iD, iG, e, j, hval, he, hp, hrat⟩ := hF hreal
  exact ⟨l, iF, iV, iT, iL, iA, iD, iG, e, j, hval, he, hp, hrat.root,
    hP 𝔅 hV hU hgood hrank hnorm hreal hpos l e j hval he hp hrat⟩

end Langlands.Endoscopy.Weighted.Facet
