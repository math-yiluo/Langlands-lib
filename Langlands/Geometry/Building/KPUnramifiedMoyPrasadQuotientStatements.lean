import Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelStatements
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.Geometry.Building.KPUnramifiedApartmentLift
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.Geometry.Building.TorusFiltration.Lie
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Rational.RootProductStatement
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # The pieces of the Moy–Prasad isomorphism over `F^ur` (KP Theorem 13.5.1 (1))

Let `K = F^ur` be the maximal unramified extension of a nonarchimedean local field `F`, with
integers `𝒪`, and let `B` be building data of a group `H` over `K` whose maximal split torus
`S` has a torus `T = Z_H(S)` as centralizer (KP's quasi-split setting over `K`). Write
`G(K)_{x,t}` for `B.minimalCongruentMoyPrasad hT x t`. Under condition (1) (the maximally split
maximal torus is weakly induced, and `s ≤ 2r`) or condition (3) (`0 < r ≤ s ≤ 2r ≤ r + 1`) of
KP §13.5, KP construct an isomorphism `G(K)_{x,r} / G(K)_{x,s} ≅ 𝔤(K)_{x,r} / 𝔤(K)_{x,s}` by
splitting both sides into a torus piece and root-block pieces (Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach*, proof of Theorem 13.5.1 (1), printed pp. 475–476). When `H` is the
base change of a group over `F` and `x` comes from an apartment lift, the isomorphism commutes
with `Aut(K/F)`. This module states the parts of that argument:

* `UnramifiedMoyPrasadOrderedFactorsStatement`: an ordered product of depth-`r` factors lies in
  `G(K)_{x,s}` exactly when every factor has depth `s` (uniqueness in the product decomposition
  of KP Proposition 7.3.12 (5), whose factors are the root blocks `U_{a,x,t} U_{2a,x,t}` of
  Definition 7.3.3 (1));
* `UnramifiedMoyPrasadLieGradingStatement`: the Lie lattice of every smooth model with
  integral points `G(K)_{x,t}` is the sum of `t(K)_t` and its intersections with the root
  spaces `𝔤_a + 𝔤_{2a}`;
* `UnramifiedRootBlockGaloisStatement` and `UnramifiedCentralizerTorusGaloisStatement`: for the
  building data of an apartment lift of an `F`-datum, root-block and torus isomorphisms that
  commute with `Aut(K/F)`;
* `UnramifiedMoyPrasadAssemblyStatement`: piece isomorphisms compatible with a family of
  actions assemble into an isomorphism `G(K)_{x,r} / G(K)_{x,s} ≅ Lie(𝒢_r) / Lie(𝒢_s)`
  compatible with the same actions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance unramifiedMoyPrasadQuotientAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/- The tower instance of the generic Lie algebra is tried first: the search through the
intermediate-field instances of `inertiaFixedField F` does not terminate in time. -/
attribute [local instance high] GenericLie.instIsScalarTower

/-- The relative roots of `B` that are not a multiple `m • b`, `m ≥ 2`, of a relative root `b`
(`RelativeRoot.indivisibleRoots`). -/
abbrev IndivisibleRoot : Type u :=
  {a : relativeRoots B.i // (a : characterLattice B.S) ∈ RelativeRoot.indivisibleRoots B.i}

/-- The root space `Lie(U_a) = 𝔤_a + 𝔤_{2a}` of a relative root `a`, as an `𝒪`-submodule of
`Lie(H)`: the preimage of the span of the weight spaces `𝔤_{na}`, `n ≥ 1`
(`RelativeRoot.positiveWeightSpan`). -/
def rootLieSpace (a : relativeRoots B.i) :
    Submodule (fixedFieldIntegers F) (GenericLie (fixedFieldIntegers F) H) :=
  ((RelativeRoot.positiveWeightSpan B.i a.1).comap
    (GenericLie.equiv (fixedFieldIntegers F) H).toLinearMap).restrictScalars
      (fixedFieldIntegers F)

/-- The zero weight space `𝔤_0 = Lie(Z_H(S))` of the maximal split torus `S` in `Lie(H)`, as an
`𝒪`-submodule. -/
def zeroWeightLieSpace :
    Submodule (fixedFieldIntegers F) (GenericLie (fixedFieldIntegers F) H) :=
  ((weightSpace B.i 0).comap
    (GenericLie.equiv (fixedFieldIntegers F) H).toLinearMap).restrictScalars
      (fixedFieldIntegers F)

/-- The image in `Lie(H)` of the Lie lattice `t(K)_t = Lie(𝒯_t)` of the minimal congruent
filtration of the torus `T = Z_H(S)` (`minimalCongruentLie`), under the differential of the
inclusion `T → H`. -/
def minimalCongruentTorusLie (t : ℝ≥0) :
    Submodule (fixedFieldIntegers F) (GenericLie (fixedFieldIntegers F) H) :=
  (minimalCongruentLie F (B.centralizerTorus hT) hT t).map
    (GenericLie.map (fixedFieldIntegers F) B.centralizer.j)

/-- The root block `U_{a,x,t} U_{2a,x,t}` of KP Definition 7.3.3 (1) at the constant depth
`t`, as a subgroup of `H(K)`. -/
def rootBlockSubgroup (x : B.Apartment) (t : ℝ≥0) (a : relativeRoots B.i) :
    Subgroup (rationalPoints H) :=
  Subgroup.closure (B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a)

end MaximalUnramified.BuildingData

/-- The coefficient action of `σ ∈ Aut(K/F)` on `Lie(G_K)`, for a group `G` over `F` and
`K = F^ur`, on the type synonym `GenericLie 𝒪 G_K`: `Lie.baseChangeGaloisEquiv` transported
along `GenericLie.equiv`. -/
abbrev genericLieGaloisConjugate {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) :
    GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G) :=
  (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)).symm
    (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) G σ
      (GenericLie.equiv (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G) X))

/-- **Uniqueness of the ordered factorization of `G(K)_{x,r}` modulo `G(K)_{x,s}` (KP
Proposition 7.3.12 (5) over `K = F^ur`, for the constant concave functions `r` and `s`).** Let
`0 < r ≤ s`, `ν` a generic cocharacter of the
maximal split torus, and `aneg`, `apos` injective enumerations of the indivisible relative
roots negative, respectively positive, on `ν`. Let `p` be a family indexed in the order of
`orderedIntegralIndex aneg apos` (negative root blocks, torus, positive root blocks) whose
members lie in the depth-`r` factor sets `minimalCongruentFactorSet` (the image of
`T(K)ᵐᶜ_r`, respectively the blocks `U_{a,x,r} U_{2a,x,r}`). Then the ordered product of `p`
lies in `G(K)_{x,s}` if and only if every member lies in the depth-`s` factor set. -/
def UnramifiedMoyPrasadOrderedFactorsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s →
    ∀ (ν : cocharacterLattice B.S), IsGenericCocharacter B.i ν →
    ∀ (nneg npos : ℕ) (aneg : Fin nneg → relativeRoots B.i)
      (apos : Fin npos → relativeRoots B.i),
      Function.Injective aneg →
      Set.range (fun j => (aneg j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i (-ν) →
      Function.Injective apos →
      Set.range (fun j => (apos j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν →
      ∀ p : Fin (nneg + (npos + 1)) → rationalPoints H,
        (∀ j, p j ∈ B.minimalCongruentFactorSet hT x r
          (BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex (C := B)
            aneg apos j)) →
        ((List.ofFn p).prod ∈ B.minimalCongruentMoyPrasad hT x s ↔
          ∀ j, p j ∈ B.minimalCongruentFactorSet hT x s
            (BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex (C := B)
              aneg apos j))

/-- **The grading of the Lie lattice `𝔤(K)_{x,t}` (KP §13.5, proof of Theorem 13.5.1 (1)).**
Let `M` be a smooth model of `H` over the integers `𝒪` of `K = F^ur` whose integral points are
`G(K)_{x,t}`. Then the zero-weight part of its Lie lattice is the image of the torus lattice
`t(K)_t`, and the Lie lattice is the sum of `t(K)_t` and of its intersections with the root
spaces `𝔤_a + 𝔤_{2a}` of the indivisible relative roots `a`. -/
def UnramifiedMoyPrasadLieGradingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (t : ℝ≥0)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H),
    M.IsSmooth → M.integralPoints = B.minimalCongruentMoyPrasad hT x t →
      M.lieLattice ⊓ B.zeroWeightLieSpace = B.minimalCongruentTorusLie hT t ∧
        M.lieLattice = B.minimalCongruentTorusLie hT t ⊔
          ⨆ a : B.IndivisibleRoot, M.lieLattice ⊓ B.rootLieSpace a.1

/-- **The Galois-compatible root-block isomorphisms for an apartment lift (KP Propositions
A.5.19 and C.5.1, used in the proof of Theorem 13.5.1 (1)).** Let `P` be parahoric building
data of a group `G` over `F`, `L` an apartment lift of `P` over `K = F^ur` with building data
`B = L.buildingData` of `G_K`, `y` a point of the apartment of `P`, and `0 < r ≤ s ≤ 2r`. Let
`𝒢_r`, `𝒢_s` be smooth models of `G_K` over `𝒪` with integral points `G(K)_{x,r}` and
`G(K)_{x,s}` at `x = L.e y`. Then for every indivisible relative root `a` there is an
isomorphism
`U_{a,x,r} U_{2a,x,r} / U_{a,x,s} U_{2a,x,s} ≅ (Lie(𝒢_r) ∩ (𝔤_a + 𝔤_{2a})) / (Lie(𝒢_s) ∩ (𝔤_a + 𝔤_{2a}))`,
given by a surjective homomorphism with that kernel, and these isomorphisms commute with every
`σ ∈ Aut(K/F)`: if the isomorphism of `a` sends `g` to the class of `X`, then for some
indivisible root `b` (the conjugate root `σ a`), `σ g` lies in the depth-`r` block of `b`,
`σ X` in the Lie block of `b`, and the isomorphism of `b` sends `σ g` to the class of
`σ X`. The actions are `rationalConjugate` on `G_K(K)` and `Lie.baseChangeGaloisEquiv` on
`Lie(G_K)`. -/
def UnramifiedRootBlockGaloisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift)
    (y : P.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    ∀ (Mr Ms : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
        (baseChanged F (inertiaFixedField F) G)),
      Mr.IsSmooth → Ms.IsSmooth →
      Mr.integralPoints =
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r →
      Ms.integralPoints =
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) s →
      ∃ φ : ∀ a : L.buildingData.IndivisibleRoot,
          L.buildingData.rootBlockSubgroup (L.e y) r a.1 →*
            Multiplicative ((Mr.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup ⧸
              (Ms.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup.addSubgroupOf
                (Mr.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup),
        (∀ a, Function.Surjective (φ a) ∧
          (φ a).ker = (L.buildingData.rootBlockSubgroup (L.e y) s a.1).subgroupOf
            (L.buildingData.rootBlockSubgroup (L.e y) r a.1)) ∧
        ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
          (a : L.buildingData.IndivisibleRoot)
          (g : L.buildingData.rootBlockSubgroup (L.e y) r a.1)
          (X : (Mr.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup),
          φ a g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
          ∃ (b : L.buildingData.IndivisibleRoot)
            (hg : rationalConjugate F (inertiaFixedField F) G σ g ∈
              L.buildingData.rootBlockSubgroup (L.e y) r b.1)
            (hX : genericLieGaloisConjugate G σ X ∈
              (Mr.lieLattice ⊓ L.buildingData.rootLieSpace b.1).toAddSubgroup),
            φ b ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

/-- **The Galois-compatible torus isomorphism for an apartment lift (KP Propositions B.6.9 and
B.10.17, used in the proof of Theorem 13.5.1 (1)).** Let `P` be parahoric building data of a
group `G` over `F`, `L` an apartment lift of `P` over `K = F^ur` with building data
`B = L.buildingData` of `G_K`, and `T = Z_{G_K}(S)` the torus centralizing its maximal split
torus. Let `0 < r ≤ s ≤ 2r`, and assume that `T` is weakly induced (alternative (1) of KP
§13.5) or that `s ≤ r + 1`. Then there is an isomorphism
`j(T(K)_r) / j(T(K)_s) ≅ dj(t(K)_r) / dj(t(K)_s)` between the images in `G_K(K)` and
`Lie(G_K)` of the minimal congruent filtration and of its Lie lattices, given by a surjective
homomorphism with that kernel, that commutes with every `σ ∈ Aut(K/F)`: if it sends `g` to the
class of `X`, then `σ g` and `σ X` lie in the depth-`r` terms and it sends `σ g` to the class of
`σ X`. The actions are `rationalConjugate` on `G_K(K)` and `Lie.baseChangeGaloisEquiv` on
`Lie(G_K)`. -/
def UnramifiedCentralizerTorusGaloisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift)
    (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    (IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus) ∨
      s ≤ r + 1) →
    ∃ φ : L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r →*
        Multiplicative
          ((L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup ⧸
            (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus s).toAddSubgroup.addSubgroupOf
              (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup),
      Function.Surjective φ ∧
      φ.ker = (L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) s).subgroupOf
        (L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r) ∧
      ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
        (g : L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r)
        (X : (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup),
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : rationalConjugate F (inertiaFixedField F) G σ g ∈
            L.buildingData.torusImageWith
              (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r)
          (hX : genericLieGaloisConjugate G σ X ∈
            (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup),
          φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

/-- **Assembly of the Moy–Prasad isomorphism over `K = F^ur` from its pieces (KP §13.5, proof
of Theorem 13.5.1 (1)).** Let `0 < r ≤ s ≤ 2r` and let `𝒢_r`, `𝒢_s` be smooth models of `H`
over `𝒪` with integral points `G(K)_{x,r}` and `G(K)_{x,s}`. Let `ρ i` be endomorphisms of
the group `H(K)` and `ℓ i` additive endomorphisms of `Lie(H)`, indexed by `i : I`. Assume:

* an isomorphism `j(T(K)_r) / j(T(K)_s) ≅ dj(t(K)_r) / dj(t(K)_s)` (a surjective homomorphism
  with that kernel) compatible with every `(ρ i, ℓ i)`: if it sends `g` to the class of `X`,
  then `ρ i g` and `ℓ i X` lie in the depth-`r` terms and it sends `ρ i g` to the class of
  `ℓ i X`;
* for every indivisible relative root `a` an isomorphism
  `U_{a,x,r} U_{2a,x,r} / U_{a,x,s} U_{2a,x,s} ≅ (Lie(𝒢_r) ∩ (𝔤_a + 𝔤_{2a})) / (Lie(𝒢_s) ∩ (𝔤_a + 𝔤_{2a}))`,
  compatible with every `(ρ i, ℓ i)` in the same sense up to a change of root: the images
  `ρ i g` and `ℓ i X` lie in the blocks of some indivisible root `b`, and the isomorphism of
  `b` relates them.

Then there is an isomorphism `G(K)_{x,r} / G(K)_{x,s} ≅ Lie(𝒢_r) / Lie(𝒢_s)`, given by a
surjective homomorphism with that kernel, compatible with every `(ρ i, ℓ i)`. In KP the pieces
are combined through the ordered factorization of Proposition 7.3.12 (5), the commutator bound
of Proposition 13.2.5 (4) and the decomposition of the Lie lattice. The uniqueness of the
factorization and the decomposition of the Lie lattice enter as the premises
`UnramifiedMoyPrasadOrderedFactorsStatement` and `UnramifiedMoyPrasadLieGradingStatement`. -/
def UnramifiedMoyPrasadAssemblyStatement : Prop :=
  UnramifiedMoyPrasadOrderedFactorsStatement.{u} → UnramifiedMoyPrasadLieGradingStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    ∀ (Mr Ms : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H),
      Mr.IsSmooth → Ms.IsSmooth →
      Mr.integralPoints = B.minimalCongruentMoyPrasad hT x r →
      Ms.integralPoints = B.minimalCongruentMoyPrasad hT x s →
    ∀ (I : Type u) (ρ : I → rationalPoints H →* rationalPoints H)
      (ℓ : I → GenericLie (fixedFieldIntegers F) H →+ GenericLie (fixedFieldIntegers F) H),
      (∃ φ : B.torusImageWith (B.minimalCongruentTorusFiltration hT) r →*
          Multiplicative ((B.minimalCongruentTorusLie hT r).toAddSubgroup ⧸
            (B.minimalCongruentTorusLie hT s).toAddSubgroup.addSubgroupOf
              (B.minimalCongruentTorusLie hT r).toAddSubgroup),
        Function.Surjective φ ∧
        φ.ker = (B.torusImageWith (B.minimalCongruentTorusFiltration hT) s).subgroupOf
          (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r) ∧
        ∀ (i : I) (g : B.torusImageWith (B.minimalCongruentTorusFiltration hT) r)
          (X : (B.minimalCongruentTorusLie hT r).toAddSubgroup),
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
          ∃ (hg : ρ i g ∈ B.torusImageWith (B.minimalCongruentTorusFiltration hT) r)
            (hX : ℓ i X ∈ (B.minimalCongruentTorusLie hT r).toAddSubgroup),
            φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) →
      (∃ φ : ∀ a : B.IndivisibleRoot,
          B.rootBlockSubgroup x r a.1 →*
            Multiplicative ((Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup ⧸
              (Ms.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup.addSubgroupOf
                (Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup),
        (∀ a, Function.Surjective (φ a) ∧
          (φ a).ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1)) ∧
        ∀ (i : I) (a : B.IndivisibleRoot) (g : B.rootBlockSubgroup x r a.1)
          (X : (Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup),
          φ a g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
          ∃ (b : B.IndivisibleRoot) (hg : ρ i g ∈ B.rootBlockSubgroup x r b.1)
            (hX : ℓ i X ∈ (Mr.lieLattice ⊓ B.rootLieSpace b.1).toAddSubgroup),
            φ b ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) →
      ∃ φ : B.minimalCongruentMoyPrasad hT x r →*
          Multiplicative (Mr.lieLattice.toAddSubgroup ⧸
            Ms.lieLattice.toAddSubgroup.addSubgroupOf Mr.lieLattice.toAddSubgroup),
        Function.Surjective φ ∧
        φ.ker = (B.minimalCongruentMoyPrasad hT x s).subgroupOf
          (B.minimalCongruentMoyPrasad hT x r) ∧
        ∀ (i : I) (g : B.minimalCongruentMoyPrasad hT x r) (X : Mr.lieLattice.toAddSubgroup),
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
          ∃ (hg : ρ i g ∈ B.minimalCongruentMoyPrasad hT x r)
            (hX : ℓ i X ∈ Mr.lieLattice.toAddSubgroup),
            φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

end Langlands.Geometry.Building
