import Langlands.Endoscopy.Weighted.FacetTameSplitPoint
import Langlands.Endoscopy.Weighted.FacetKPLatticePoint
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # The split point over a splitting field from the full lattices over it

This module splits `FacetTameSplitPointStatement` (module
`Langlands.Endoscopy.Weighted.FacetTameSplitPoint`) into two statements:

* `KPLieGaloisTransportStatement`: an action `ρ` of `Gal(l/F)` on `B(G_l)` in the sense of
  `KPBuildingAssignment.IsGaloisBuildingAction` transports the Moy–Prasad Lie lattices,
  `𝔤(l)_{ρ(σ) y, r} = σ(𝔤(l)_{y, r})`, where `σ` acts on `𝔤(l) = Lie(G_l)(l)` through its
  action on the coefficients (`Lie.baseChangeGaloisEquiv`);
* `FacetTameSplitFullLatticeStatement`: over a finite Galois extension `l/F` over which the
  chart is defined, the split-bound sets of the chart, restricted to the image of the whole
  of `𝔤(l)` in `𝔤(F^sep)` along `j : l → F^sep`, are the Moy–Prasad lattices of one point
  `h • x'` of `B(G_l)`, at depths multiplied by the ramification index.

The theorem `facetTameSplitPoint_of_fullLattice` derives `FacetTameSplitPointStatement`
from these two statements, `kpAdjointCompatible`, `kpLatticePoint` and
`Chart.Realizes.position_iff`. -/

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

section Embedding

variable {F l K : Type u} [Field F] [Field l] [Algebra F l] [Field K] [Algebra F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- The image in `Lie(G)(K)` of a vector of `Lie(G_l)(l)` along an `F`-embedding
`j : l → K`: the comparison `Lie(G_l)(l) ≅ Lie(G)(l)` of `Lie.kernelBaseChangeLinearEquiv`
followed by the change of coefficients along `j`. -/
def lieAlongEmbedding (j : l →ₐ[F] K) (Y : Additive (lieKernel (baseChanged F l G) l)) :
    Additive (lieKernel G K) :=
  lieKernelMapLinear G j (Lie.kernelBaseChangeLinearEquiv F l G l Y)

/-- If `τ ∘ j = j ∘ σ`, the image along `j` of the Galois conjugate `σ(Y)` is the
coefficient conjugate by `τ` of the image of `Y`. -/
theorem lieAlongEmbedding_baseChangeGaloisEquiv (j : l →ₐ[F] K) (σ : l ≃ₐ[F] l)
    (τ : K ≃ₐ[F] K) (hτ : ∀ z : l, τ (j z) = j (σ z))
    (Y : Additive (lieKernel (baseChanged F l G) l)) :
    lieAlongEmbedding G j (Lie.baseChangeGaloisEquiv F l G σ Y) =
      lieKernelMapLinear G τ.toAlgHom (lieAlongEmbedding G j Y) := by
  unfold lieAlongEmbedding
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    ← Lie.kernelCoefficientMap_comp, ← Lie.kernelCoefficientMap_comp]
  rw [show j.comp σ.toAlgHom = τ.toAlgHom.comp j from AlgHom.ext fun z => (hτ z).symm]

/-- The image along `j` of the image in `𝔤(l)` of a rational vector `X ∈ 𝔤(F)` is the
extension of `X` to `𝔤(K)`. -/
theorem lieAlongEmbedding_baseChangeMap [ValuativeRel F] [ValuativeRel l] (j : l →ₐ[F] K)
    (X : RationalLie.Space G) :
    lieAlongEmbedding G j (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G
        ((GenericLie.equiv 𝒪[F] G).symm X)) =
      (GeometricLie.extend K G X).val := by
  change lieKernelMapLinear G j (Lie.kernelBaseChangeLinearEquiv F l G l
      ((Lie.kernelBaseChangeLinearEquiv F l G l).symm
        (lieKernelMapLinear G (Algebra.ofId F l) X))) =
    lieKernelMapLinear G (Algebra.ofId F K) X
  rw [LinearEquiv.apply_symm_apply, ← Lie.kernelCoefficientMap_comp,
    show j.comp (Algebra.ofId F l) = Algebra.ofId F K from AlgHom.ext j.commutes]

end Embedding

/-- Every element `σ` of `Gal(l/F)` lifts along an `F`-embedding `j : l → F^sep` to an
element `τ` of `Gal(F^sep/F)`: `τ ∘ j = j ∘ σ`. -/
theorem exists_separableClosure_lift {F l : Type u} [Field F] [Field l] [Algebra F l]
    (j : l →ₐ[F] SeparableClosure F) (σ : l ≃ₐ[F] l) :
    ∃ τ : SeparableClosure F ≃ₐ[F] SeparableClosure F, ∀ z : l, τ (j z) = j (σ z) := by
  let : Algebra l (SeparableClosure F) := j.toRingHom.toAlgebra
  have : IsScalarTower F l (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun z => (j.commutes z).symm
  exact ⟨σ.liftNormal (SeparableClosure F), fun z => σ.liftNormal_commutes (SeparableClosure F) z⟩

/-- **Galois transport of the Moy–Prasad Lie lattices (KP Axiom 4.1.17, §9.2.1 and
§13.2).** In a valid assignment with unramified descent, let `l/F` be a finite Galois
extension whose valuation extends that of `F` and `ρ` an action of `Gal(l/F)` on `B(G_l)` by
isomorphisms of buildings with `ρ(σ)(g · y) = σ(g) · ρ(σ)(y)`. For every `σ ∈ Gal(l/F)`,
point `y` of `B(G_l)` and real depth `r`, a vector `Y ∈ 𝔤(l)` lies in `𝔤(l)_{y,r}` exactly
when its Galois conjugate `σ(Y)` lies in `𝔤(l)_{ρ(σ) y, r}`. -/
def KPLieGaloisTransportStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ (hPl : (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)).base.SatisfiesApartmentAxioms)
        (hLl : (kpLieFiltration (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)) hPl).IsAdjointCompatible)
        (σ : l ≃ₐ[F] l) (y : 𝔅.baseChangeBuilding F l G hG) (r : ℝ)
        (Y : GenericLie 𝒪[l] (baseChanged F l G)),
        Y ∈ (kpLieFiltration (𝔅.datum l (baseChanged F l G)
            (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl y r ↔
          Lie.baseChangeGaloisEquiv F l G σ Y ∈ (kpLieFiltration (𝔅.datum l (baseChanged F l G)
            (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl
              (ρ σ y) r

/-- **The full lattices over a splitting field of the chart.** Under the hypotheses of
`FacetTameSplitPointStatement` without the Galois action, for every proof `hPl` of the
apartment axioms of the datum of `G_l` there are an apartment point `x'` of that datum and
`h ∈ G(l)` such that, for every rational `d` and every `Y ∈ 𝔤(l)`, the image of `Y` in
`𝔤(F^sep)` along `j` lies in the split-bound set of the chart at `v` and depth `d` exactly
when `Y ∈ Ad(h) 𝔤(l)_{x', e d}`. -/
def FacetTameSplitFullLatticeStatement : Prop :=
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
      ∀ hPl : (𝔅.datum l (baseChanged F l C.G)
          (isConnectedReductive_baseChanged F l C.G C.redG)).base.SatisfiesApartmentAxioms,
        ∃ (x' : (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)).base.Apartment)
          (h : rationalPoints (baseChanged F l C.G)),
          ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
            C.splitBound v d (lieAlongEmbedding C.G j Y) ↔
              GenericLie.adjoint 𝒪[l] h⁻¹ Y ∈
                (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
                  (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).lieFiltrationReal x'
                  ((e : ℝ) * (d : ℝ))

section Reduction

open private mem_map_adjoint_iff from
  Langlands.Endoscopy.Weighted.FacetKPTame

open ParahoricBuildingData.LieFiltrationData in
/-- **Reduction of the split point to the Galois transport of the lattices and the full
lattices over the splitting field.** The lattices of `h • x'` given by
`FacetTameSplitFullLatticeStatement` are carried to themselves by every `ρ(σ)`, since the
split-bound sets are stable under `Gal(F^sep/F)` (`Chart.Realizes.position_iff`) and `σ`
lifts along `j`; by `KPLieGaloisTransportStatement` and `kpLatticePoint` the point `h • x'` is
fixed by `ρ(σ)`. -/
theorem facetTameSplitFixedPoint_of_fullLattice
    (hT : KPLieGaloisTransportStatement.{u})
    (hS : FacetTameSplitFullLatticeStatement.{i,x,y,r,u}) :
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
          ∀ (hPl : (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)).base.SatisfiesApartmentAxioms)
            (hLl : (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
              (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).IsAdjointCompatible),
            ∃ y : 𝔅.baseChangeBuilding F l C.G C.redG, (∀ σ, ρ σ y = y) ∧
              ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
                C.splitBound v d (lieAlongEmbedding C.G j Y) ↔
                  Y ∈ (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
                    (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).lieFiltrationOnBuilding
                    hLl y ((e : ℝ) * (d : ℝ)) := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal hpos
    l _ _ _ _ _ _ _ e j hval he hp hrat ρ hρ hPl hLl
  obtain ⟨x', h, hlat⟩ := hS 𝔅 hV hU hgood hrank hnorm hreal hpos l e j hval he hp hrat hPl
  have hy : ∀ (d : ℚ) (Y : GenericLie 𝒪[l] (baseChanged F l C.G)),
      C.splitBound v d (lieAlongEmbedding C.G j Y) ↔
        Y ∈ (kpLieFiltration (𝔅.datum l (baseChanged F l C.G)
          (isConnectedReductive_baseChanged F l C.G C.redG)) hPl).lieFiltrationOnBuilding hLl
          (h • (𝔅.datum l (baseChanged F l C.G)
            (isConnectedReductive_baseChanged F l C.G C.redG)).base.apartmentMap x')
          ((e : ℝ) * (d : ℝ)) := by
    intro d Y
    rw [hlat d Y, lieFiltrationOnBuilding_smul_apartmentMap, mem_map_adjoint_iff]
  have he0 : (e : ℝ) ≠ 0 := by
    have he0' : e ≠ 0 := by
      rintro rfl
      exact hp (dvd_zero _)
    exact_mod_cast he0'
  have hstable := (Chart.Realizes.position_iff hreal).1 hpos
  refine ⟨_, fun σ => ?_, hy⟩
  · apply kpLatticePoint 𝔅 hV hU l (baseChanged F l C.G)
      (isConnectedReductive_baseChanged F l C.G C.redG) hPl hLl
    intro q
    obtain ⟨τ, hτ⟩ := exists_separableClosure_lift j σ
    refine Submodule.ext fun Y => ?_
    obtain ⟨Z, rfl⟩ := (Lie.baseChangeGaloisEquiv F l C.G σ).surjective Y
    have hq : ((q : ℚ) : ℝ) = (e : ℝ) * (((q / e : ℚ)) : ℝ) := by
      push_cast
      field_simp
    have hgal : lieAlongEmbedding C.G j (Lie.baseChangeGaloisEquiv F l C.G σ Z) =
        τ • lieAlongEmbedding C.G j Z :=
      lieAlongEmbedding_baseChangeGaloisEquiv C.G j σ τ hτ Z
    rw [← hT 𝔅 hV hU F l hval C.G C.redG ρ hρ hPl hLl σ _ (q : ℝ) Z, hq, ← hy, ← hy, hgal]
    exact (hstable τ _ _).symm

open ParahoricBuildingData.LieFiltrationData in
/-- Restrict the full lattices at the fixed point to the image of `𝔤(F)`. -/
theorem facetTameSplitPoint_of_fullLattice
    (hT : KPLieGaloisTransportStatement.{u})
    (hS : FacetTameSplitFullLatticeStatement.{i,x,y,r,u}) :
    FacetTameSplitPointStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal hpos
    l _ _ _ _ _ _ _ e j hval he hp hrat ρ hρ hPl
  have hLl := kpAdjointCompatible 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) hPl
  obtain ⟨y, hfix, hy⟩ := facetTameSplitFixedPoint_of_fullLattice hT hS 𝔅 hV hU
    hgood hrank hnorm hreal hpos l e j hval he hp hrat ρ hρ hPl hLl
  obtain ⟨h, x', rfl⟩ := (𝔅.datum l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG)).base.exists_smul_apartmentMap y
  refine ⟨x', h, hfix, fun d X => ?_⟩
  have hX := hy d (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l C.G
    ((GenericLie.equiv 𝒪[F] C.G).symm X))
  rwa [lieAlongEmbedding_baseChangeMap, lieFiltrationOnBuilding_smul_apartmentMap,
    mem_map_adjoint_iff] at hX

end Reduction

end Langlands.Endoscopy.Weighted.Facet
