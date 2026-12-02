import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.BruhatTits.IntegralModels.MinimalCongruentIntersections
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.BruhatTits.IntegralModels.OrderedFixerFactorizationProof

/-! # Uniqueness of the ordered factorization of `G(K)_{x,r}` modulo `G(K)_{x,s}`

Let `K = F^ur`, let `B` be building data of a group `H` over `K` whose maximal split torus `S`
has a torus `Z = Z_H(S)` as centralizer, `ν` a generic cocharacter of `S`, and `aneg`, `apos`
injective enumerations of the indivisible relative roots positive on `-ν` and on `ν`. An
ordered product of points of the root groups `U_{aneg j}(K)`, of a point of `Z(K)` and of
points of the root groups `U_{apos j}(K)` determines its factors
(`eq_of_orderedCellProduct_eq`). For `0 < r ≤ s`, an element of `G(K)ᵐᶜ_{x,s}` is an ordered
product of elements of the depth-`s` factor sets, which lie in the depth-`r` factor sets; so an
ordered product of elements of the depth-`r` factor sets lies in `G(K)ᵐᶜ_{x,s}` only if its
factors lie in the depth-`s` factor sets. This proves
`UnramifiedMoyPrasadOrderedFactorsStatement`, the uniqueness part of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 7.3.12 (5), for the constant
functions `r` and `s`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H)

/-- An ordered product of points of the root groups `U_{a j}(K)`, for an enumeration `a` of
indivisible roots positive on `ν`, lies in the span of the root groups of the `ν`-positive
roots. -/
theorem orderedRootGroupProduct_mem_rootGroupSpan (ν : cocharacterLattice B.S) {n : ℕ}
    (a : Fin n → relativeRoots B.i)
    (ha : Set.range (fun j => (a j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (u : Fin n → rationalPoints H) (hu : ∀ j, u j ∈ rootGroupPoints B.i (a j)) :
    (List.ofFn u).prod ∈ B.rootGroupSpan (positiveRelativeRoots B.i ν) := by
  refine Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j => ?_)
  have hk : ((a j : relativeRoots B.i) : characterLattice B.S) ∈
      RelativeRoot.indivisiblePositiveRoots B.i ν := by
    rw [← ha]
    exact ⟨j, rfl⟩
  have hpos : ((a j : relativeRoots B.i) : characterLattice B.S) ∈
      positiveRelativeRoots B.i ν := ⟨hk.1.1, hk.2⟩
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ positiveRelativeRoots B.i ν) => B.rootGroup b)
    _ hpos le_rfl (hu j)

/-- **Uniqueness of ordered root-group products.** For an injective enumeration `a` of the
indivisible roots positive on `ν`, an ordered product of points of the root groups
`U_{a j}(K)` determines its factors. -/
theorem eq_of_orderedRootGroupProduct_eq (ν : cocharacterLattice B.S) {n : ℕ}
    (a : Fin n → relativeRoots B.i) (hinj : Function.Injective a)
    (ha : Set.range (fun j => (a j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (u v : Fin n → rationalPoints H) (hu : ∀ j, u j ∈ rootGroupPoints B.i (a j))
    (hv : ∀ j, v j ∈ rootGroupPoints B.i (a j))
    (h : (List.ofFn u).prod = (List.ofFn v).prod) : u = v := by
  have hinj' := RelativeRoot.orderedRootSubgroupPoints_injective_of_statement
    RelativeRoot.dynamicRootOrderedProduct B.isConnectedReductive B.isMaximalSplitTorus ν
    (fun j => (a j : characterLattice B.S)) (fun j l hjl => hinj (Subtype.ext hjl)) ha
    (Over.mk (𝟙 _))
  have huv : (fun j => (⟨u j, hu j⟩ : rootGroupPoints B.i (a j))) = fun j => ⟨v j, hv j⟩ :=
    hinj' h
  funext j
  exact congrArg Subtype.val (congrFun huv j)

/-- **Uniqueness of ordered products in the open cell.** Let `aneg`, `apos` be injective
enumerations of the indivisible roots positive on `-ν` and on `ν`. Two families indexed in the
order of `orderedIntegralIndex aneg apos`, whose members are points of the root groups
`U_{aneg j}(K)`, images of points of the centralizer `Z(K)`, and points of the root groups
`U_{apos j}(K)`, are equal if their ordered products are equal. -/
theorem eq_of_orderedCellProduct_eq (ν : cocharacterLattice B.S) {nneg npos : ℕ}
    (aneg : Fin nneg → relativeRoots B.i) (apos : Fin npos → relativeRoots B.i)
    (hanegi : Function.Injective aneg)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (haposi : Function.Injective apos)
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (p q : Fin (nneg + (npos + 1)) → rationalPoints H)
    (hpneg : ∀ j, p (Fin.castAdd (npos + 1) j) ∈ rootGroupPoints B.i (aneg j))
    (hqneg : ∀ j, q (Fin.castAdd (npos + 1) j) ∈ rootGroupPoints B.i (aneg j))
    (hpz : p (Fin.natAdd nneg 0) ∈ Set.range (rationalPoints.map B.centralizer.j))
    (hqz : q (Fin.natAdd nneg 0) ∈ Set.range (rationalPoints.map B.centralizer.j))
    (hppos : ∀ j, p (Fin.natAdd nneg j.succ) ∈ rootGroupPoints B.i (apos j))
    (hqpos : ∀ j, q (Fin.natAdd nneg j.succ) ∈ rootGroupPoints B.i (apos j))
    (h : (List.ofFn p).prod = (List.ofFn q).prod) : p = q := by
  obtain ⟨z, hz⟩ := hpz
  obtain ⟨z', hz'⟩ := hqz
  rw [OrderedFixerFactorizationProof.list_prod_ofFn_eq p,
    OrderedFixerFactorizationProof.list_prod_ofFn_eq q, ← hz, ← hz'] at h
  have h3 := B.eq_of_mul_eq_mul ν
    (B.orderedRootGroupProduct_mem_rootGroupSpan (-ν) aneg haneg _ hpneg)
    (B.orderedRootGroupProduct_mem_rootGroupSpan (-ν) aneg haneg _ hqneg)
    (B.orderedRootGroupProduct_mem_rootGroupSpan ν apos hapos _ hppos)
    (B.orderedRootGroupProduct_mem_rootGroupSpan ν apos hapos _ hqpos) h
  have e1 := B.eq_of_orderedRootGroupProduct_eq (-ν) aneg hanegi haneg _ _ hpneg hqneg h3.1
  have e2 : p (Fin.natAdd nneg 0) = q (Fin.natAdd nneg 0) := by
    rw [← hz, ← hz', h3.2.1]
  have e3 := B.eq_of_orderedRootGroupProduct_eq ν apos haposi hapos _ _ hppos hqpos h3.2.2
  funext j
  refine Fin.addCases (fun j => congrFun e1 j) (fun j => ?_) j
  exact Fin.cases e2 (fun j => congrFun e3 j) j

end MaximalUnramified.BuildingData

/-- **Uniqueness of the ordered factorization of `G(K)_{x,r}` modulo `G(K)_{x,s}` (KP
Proposition 7.3.12 (5) over `K = F^ur`, for the constant functions `r` and `s`).** -/
theorem unramifiedMoyPrasadOrderedFactors : UnramifiedMoyPrasadOrderedFactorsStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s hr hrs ν hν nneg npos aneg apos hanegi haneg haposi hapos p hp
  constructor
  · intro hprod
    obtain ⟨q, hq, hqp⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x s
      (lt_of_lt_of_le hr hrs) ν hν aneg apos haneg hapos hprod
    have hq' : ∀ j, q j ∈ B.minimalCongruentFactorSet hT x r
        (TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos j) := fun j =>
      minimalCongruentFactorSet_antitone B hT x hrs _ (hq j)
    have hneg : ∀ w : Fin (nneg + (npos + 1)) → rationalPoints H,
        (∀ j, w j ∈ B.minimalCongruentFactorSet hT x r
          (TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos j)) →
        ∀ j, w (Fin.castAdd (npos + 1) j) ∈ rootGroupPoints B.i (aneg j) := by
      intro w hw j
      have h1 := hw (Fin.castAdd (npos + 1) j)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_castAdd] at h1
      exact B.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) _ h1
    have hzero : ∀ w : Fin (nneg + (npos + 1)) → rationalPoints H,
        (∀ j, w j ∈ B.minimalCongruentFactorSet hT x r
          (TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos j)) →
        w (Fin.natAdd nneg 0) ∈ Set.range (rationalPoints.map B.centralizer.j) := by
      intro w hw
      have h1 := hw (Fin.natAdd nneg 0)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero] at h1
      obtain ⟨z, -, hz⟩ := h1
      exact ⟨z, hz⟩
    have hpos : ∀ w : Fin (nneg + (npos + 1)) → rationalPoints H,
        (∀ j, w j ∈ B.minimalCongruentFactorSet hT x r
          (TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos j)) →
        ∀ j, w (Fin.natAdd nneg j.succ) ∈ rootGroupPoints B.i (apos j) := by
      intro w hw j
      have h1 := hw (Fin.natAdd nneg j.succ)
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ] at h1
      exact B.apartment.filtrationBlock_subset_rootGroupPoints x (fun _ => (r : ℝ)) _ h1
    have hqp' : q = p := B.eq_of_orderedCellProduct_eq ν aneg apos hanegi haneg haposi hapos
      q p (hneg q hq') (hneg p hp) (hzero q hq') (hzero p hp) (hpos q hq') (hpos p hp) hqp
    intro j
    rw [← hqp']
    exact hq j
  · intro h
    exact Subgroup.list_prod_mem _ (List.forall_mem_ofFn_iff.mpr fun j =>
      minimalCongruentFactorSet_subset B hT x s _ (h j))

end Langlands.Geometry.Building
