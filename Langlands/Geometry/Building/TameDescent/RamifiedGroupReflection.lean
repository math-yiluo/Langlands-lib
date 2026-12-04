import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof
import Langlands.Geometry.Building.MoyPrasadOrderedEmbedding
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.GroupScheme.Rational.OrthogonalOrbitDescent
import Langlands.BruhatTits.IntegralModels.OrderedFixerFactorizationProof

/-! # Positive-depth group reflection from the ordered factors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace Langlands.Geometry.Building.MaximalUnramified

variable {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {k : Type u} [Field k]
  [Algebra k (inertiaFixedField L)] [FiniteDimensional k (inertiaFixedField L)]
  [IsGalois k (inertiaFixedField L)]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField L
local notation "G_K" => baseChanged k K G

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

variable [LocallyOfFiniteType G.X.hom]

private instance extendedFiniteType : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

/-- In the exact ordered factorization of a positive-depth upper group,
every factor of an extended point descends to the lower field. For
this descent, it suffices that the algebraic root groups and
centralizer are preserved by coefficient conjugation. -/
theorem comap_minimalCongruentMoyPrasad_le_of_factor_reflection
    (C : BuildingData L G_K) (hT : IsTorus C.centralizer.Z)
    (x : C.Apartment) {r : ℝ≥0} (hr : 0 < r)
    (P : Subgroup (rationalPoints G))
    (hRootStable : ∀ (σ : K ≃ₐ[k] K) (a : relativeRoots C.i) {z : rationalPoints G_K},
      z ∈ rootGroupPoints C.i a → rationalConjugate k K G σ z ∈ rootGroupPoints C.i a)
    (hTorusStable : ∀ (σ : K ≃ₐ[k] K) {z : rationalPoints G_K},
      z ∈ Set.range (rationalPoints.map C.centralizer.j) →
        rationalConjugate k K G σ z ∈ Set.range (rationalPoints.map C.centralizer.j))
    (hfactor : ∀ a g, rationalExtend k K G g ∈ C.minimalCongruentFactorSet hT x r a → g ∈ P) :
    (C.minimalCongruentMoyPrasad hT x r).comap (rationalExtend k K G) ≤ P := by
  classical
  intro g hg
  obtain ⟨ν, hν⟩ := C.isMaximalSplitTorus.1.1.exists_genericCocharacter C.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ := C.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, haposi, hapos⟩ := C.exists_indivisiblePositiveRoots_injective_enumeration ν
  let a := TorusRootModelFamilyData.orderedIntegralIndex (C := C) aneg apos
  obtain ⟨p, hp, hpProd⟩ := C.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν
    aneg apos haneg hapos (show rationalExtend k K G g ∈ C.minimalCongruentMoyPrasad hT x r from hg)
  have hpneg (j : Fin nneg) :
      p (Fin.castAdd (npos + 1) j) ∈ rootGroupPoints C.i (aneg j) := by
    apply C.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) (aneg j)
    simpa [TorusRootModelFamilyData.orderedIntegralIndex, BuildingData.minimalCongruentFactorSet]
      using hp (Fin.castAdd (npos + 1) j)
  have hppos (j : Fin npos) :
      p (Fin.natAdd nneg j.succ) ∈ rootGroupPoints C.i (apos j) := by
    apply C.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) (apos j)
    simpa [TorusRootModelFamilyData.orderedIntegralIndex, BuildingData.minimalCongruentFactorSet]
      using hp (Fin.natAdd nneg j.succ)
  have hpz : p (Fin.natAdd nneg 0) ∈ Set.range (rationalPoints.map C.centralizer.j) := by
    have hz := hp (Fin.natAdd nneg 0)
    rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero] at hz
    change p (Fin.natAdd nneg 0) ∈ C.torusImageWith (C.minimalCongruentTorusFiltration hT) r at hz
    obtain ⟨z, _, hzp⟩ := hz
    exact ⟨z, hzp⟩
  have hf (σ : K ≃ₐ[k] K) (j : Fin (nneg + (npos + 1))) :
      rationalConjugate k K G σ (p j) = p j := by
    let q := fun j => rationalConjugate k K G σ (p j)
    have hprod : (List.ofFn q).prod = (List.ofFn p).prod := by
      change (List.ofFn ((rationalConjugate k K G σ) ∘ p)).prod = (List.ofFn p).prod
      rw [← List.map_ofFn, ← map_list_prod, hpProd, rationalConjugate_rationalExtend]
    exact congrFun (C.eq_of_orderedCellProduct_eq ν aneg apos hanegi haneg haposi hapos q p
      (fun j => hRootStable σ (aneg j) (hpneg j)) hpneg (hTorusStable σ hpz) hpz
      (fun j => hRootStable σ (apos j) (hppos j)) hppos hprod) j
  choose p₀ hp₀ using fun j => exists_rationalExtend_eq_of_fixed k K (fun σ => hf σ j)
  have hp₀P (j) : p₀ j ∈ P := hfactor (a j) (p₀ j) (by rw [hp₀ j]; exact hp j)
  have hp₀prod : (List.ofFn p₀).prod = g := by
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    apply rationalExtend_injective_of_isAffine k K G
    have hcomp : (⇑(rationalExtend k K G) ∘ p₀) = p := funext hp₀
    rw [map_list_prod, List.map_ofFn, hcomp]
    exact hpProd
  rw [← hp₀prod]
  exact P.list_prod_mem fun z hz => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact hp₀P j

/-- Factorwise descent of a positive-depth group along `K = L^ur` finite Galois over
`k`. Assume the centralizer of the maximal split torus of `G_K` is a torus, and
that coefficient conjugation preserves each algebraic root subgroup and the
centralizer image setwise. Then the preimage of the minimal congruent depth-`r`
Moy–Prasad subgroup lies in any subgroup containing every point whose extension
lies in one ordered factor set. -/
def RamifiedGroupReflectionStatement : Prop :=
  ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (k : Type u) [Field k]
    [Algebra k (inertiaFixedField L)] [FiniteDimensional k (inertiaFixedField L)]
    [IsGalois k (inertiaFixedField L)]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (C : BuildingData L (baseChanged k (inertiaFixedField L) G))
    (hT : IsTorus C.centralizer.Z) (x : C.Apartment) (r : ℝ≥0), 0 < r →
    ∀ P : Subgroup (rationalPoints G),
    (∀ (σ : inertiaFixedField L ≃ₐ[k] inertiaFixedField L) (a : relativeRoots C.i)
      (z : rationalPoints (baseChanged k (inertiaFixedField L) G)),
      z ∈ rootGroupPoints C.i a →
        rationalConjugate k (inertiaFixedField L) G σ z ∈ rootGroupPoints C.i a) →
    (∀ (σ : inertiaFixedField L ≃ₐ[k] inertiaFixedField L)
      (z : rationalPoints (baseChanged k (inertiaFixedField L) G)),
      z ∈ Set.range (rationalPoints.map C.centralizer.j) →
        rationalConjugate k (inertiaFixedField L) G σ z ∈
          Set.range (rationalPoints.map C.centralizer.j)) →
    (∀ a g, rationalExtend k (inertiaFixedField L) G g ∈ C.minimalCongruentFactorSet hT x r a →
      g ∈ P) →
    (C.minimalCongruentMoyPrasad hT x r).comap (rationalExtend k (inertiaFixedField L) G) ≤ P

theorem ramifiedGroupReflection : RamifiedGroupReflectionStatement.{u} := by
  intro L _ _ _ _ k _ _ _ _ G _ _ C hT x r hr P hroot htorus hfactor
  exact comap_minimalCongruentMoyPrasad_le_of_factor_reflection C hT x hr P
    (fun σ a {z} hz => hroot σ a z hz) (fun σ {z} hz => htorus σ z hz) hfactor

end Langlands.Geometry.Building.MaximalUnramified
