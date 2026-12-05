import Langlands.Geometry.Building.KPMoyPrasadCongruenceRootAgreement
import Langlands.Geometry.Building.KPMoyPrasadGaloisRoots
import Langlands.Geometry.Building.KPMoyPrasadRootComparisonProof
import Langlands.Geometry.Building.KPMoyPrasadRootLattice
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates

/-! # Root-block coordinates of the specified root comparisons

Block vector coordinates are unique on the root group. Their sums with the doubled-root
vector coordinate on `U_{a,x,t} × U_{2a,x,t}` lie in the depth-`t` root block lattice. From
a value formula for the specified root comparison, through any block vector coordinate on a
multipliable root block or through the root vector coordinate on a nonmultipliable one, this
gives a representative formula with the lattice membership in its conclusion. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section Coordinates

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) {a : characterLattice S}
    (ha : a ≠ 0) (R : Type u) [CommRing R] [Algebra R k]

omit [CommRing R] [Algebra R k] in
include hS ha in
/-- Two block vector coordinates agree on the root group when the doubled root has no
higher multiples. -/
theorem IsBlockVectorLie.apply_eq (hhigh : HasNoHigherRoots i (2 • a))
    {θ θ' : rationalPoints H → GenericLie R H} (hθ : IsBlockVectorLie i a R θ)
    (hθ' : IsBlockVectorLie i a R θ') {g : rationalPoints H} (hg : g ∈ rootGroupPoints i a) :
    θ g = θ' g := by
  have h := IsTorusCommutatorTangent.eq_of_double hS ha hhigh
    (X := ⟨_, (hθ.2.2 g hg).1⟩) (Y := ⟨_, (hθ'.2.2 g hg).1⟩) (hθ.2.2 g hg).2 (hθ'.2.2 g hg).2
  exact (GenericLie.equiv R H).injective (congrArg Subtype.val h)

omit [Smooth H.X.hom] in
/-- A character without roots among its positive multiples `n • a`, `n ≥ 2`, when
its double is not a root and its multiples from `3` on are not roots. -/
theorem hasNoHigherRoots_of_two_nsmul_not_mem
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i) (h₂ : 2 • a ∉ relativeRoots i) :
    HasNoHigherRoots i a := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [show n = 2 by omega]
    exact h₂
  · exact hhigh n h

/-- On a nonmultipliable root the root vector coordinate is a block vector coordinate. -/
theorem isBlockVectorLie_rootVectorLie (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i)
    (h₂ : 2 • a ∉ relativeRoots i) (ha' : HasNoHigherRoots i a) :
    IsBlockVectorLie i a R (rootVectorLie i hS ha ha' R) := by
  have hbot : rootGroupPoints i (2 • a) = ⊥ :=
    rootGroupPoints_eq_bot_of_not_mem_relativeRoots i hS (hS.nsmul_ne_zero ha (by decide))
      (hasNoHigherRoots_two_nsmul hhigh) h₂
  refine ⟨fun g hg h hh => rootVectorLie_mul i hS ha ha' R hg hh, ?_, ?_⟩
  · intro g hg
    rw [rootVectorLie_eq_zero_iff i hS ha ha' R hg, hbot, Subgroup.mem_bot]
  · intro g hg
    refine ⟨rootVectorLie_mem_weightSpace i hS ha ha' R hg, ?_⟩
    have hc := rootVectorLie_commutator i hS ha ha' R hg
    intro A _ _ f t ht
    have hz := hc A f t ht
    rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hz
    dsimp only
    rw [hz]
    exact Subgroup.one_mem _

/-- The root vector coordinate vanishes at the identity. -/
theorem rootVectorLie_one (ha' : HasNoHigherRoots i a) :
    rootVectorLie i hS ha ha' R 1 = 0 :=
  (rootVectorLie_eq_zero_iff i hS ha ha' R (rootGroupPoints i a).one_mem).mpr rfl

end Coordinates

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Relative roots have no multiples `n • a` with `n ≥ 3` among the relative roots. -/
theorem indivisibleRoot_nsmul_not_mem (a : B.IndivisibleRoot) :
    ∀ n : ℕ, 3 ≤ n → n • a.1.val ∉ relativeRoots B.i :=
  fun _ hn =>
    (relativeRootSystem K H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus).nsmul_not_mem_of_three_le a.1.property hn

set_option maxHeartbeats 800000 in
/-- For a block vector coordinate `θ` at `a`, `θ(v)` plus the doubled-root vector coordinate
of `w` lies in the depth-`t` root block lattice, for `v ∈ U_{a,x,t}` and `w ∈ U_{2a,x,t}`. -/
theorem blockVectorLie_add_mem_moyPrasadRootBlockLie [Smooth H.X.hom] (a : B.IndivisibleRoot)
    (t : ℝ≥0) {θ : rationalPoints H → GenericLie O H} (hθ : IsBlockVectorLie B.i a.1.val O θ)
    {v w : rationalPoints H} (hv : v ∈ B.filtration x a.1.val t)
    (hw : w ∈ B.apartment.doubleFiltration x a.1.val t) :
    θ v + rootVectorLie B.i B.isMaximalSplitTorus.1.1
        (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
        (hasNoHigherRoots_two_nsmul (B.indivisibleRoot_nsmul_not_mem a)) O w ∈
      B.moyPrasadRootBlockLie hT x a t := by
  have hhigh := B.indivisibleRoot_nsmul_not_mem a
  refine (subgroup_isSmoothConnectedClosed_of_ne_zero B.isMaximalSplitTorus.1.1 B.i a.1.val
    a.1.property.1).elim fun U hU => hU.elim fun j hj => ?_
  have : IsAffineHom U.X.hom := hj.2.1.isAffineHom
  choose N hNs hpt _ using fun t : ℝ≥0 => B.exists_rootBlockModel_congruence x a j hj.1 t
  have hpts : ∀ t, ((N t).integralPoints.map (rationalPoints.map j) :
      Set (rationalPoints H)) = B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.1.val := by
    intro t
    rw [hpt t, B.rootBlockSubgroup_eq_filtrationBlockSubgroup x t a.1]
    rfl
  refine (B.exists_blockVectorLie_of_models a.1 hhigh hj.1 x N hNs hpts).elim
    fun θ₀ h₀ => ?_
  have hθv : θ v = θ₀ v :=
    IsBlockVectorLie.apply_eq B.i B.isMaximalSplitTorus.1.1 a.1.property.1 O
      (hasNoHigherRoots_two_nsmul hhigh) hθ h₀.1
      (B.apartment.filtration_le_rootGroupPoints x a.1.val t hv)
  rw [← B.map_lieLattice_eq_moyPrasadRootBlockLie hT x a t hj.1 (N t) (hNs t) (hpt t),
    h₀.2 t, hθv]
  exact ⟨v, hv, w, hw, rfl⟩

/-- The doubled-root vector coordinate has the unmodified infinitesimal torus commutator
property at `2 a` on the doubled-root factor. -/
theorem rootVectorLie_two_nsmul_commutator [Smooth H.X.hom] (a : B.IndivisibleRoot) (t : ℝ)
    {w : rationalPoints H} (hw : w ∈ B.apartment.doubleFiltration x a.1.val t) :
    IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H
      (rootVectorLie B.i B.isMaximalSplitTorus.1.1
        (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
        (hasNoHigherRoots_two_nsmul (B.indivisibleRoot_nsmul_not_mem a)) O w)) :=
  rootVectorLie_commutator B.i B.isMaximalSplitTorus.1.1 _ _ O
    (B.doubleFiltration_le_rootGroupPoints x a.1.val t hw)

set_option maxHeartbeats 800000 in
/-- A value formula for a root comparison on a multipliable root block, through a block
vector coordinate and the doubled-root vector coordinate, with the lattice membership as a
hypothesis, gives the representative formula with the membership in its conclusion. -/
theorem exists_rootCoordinates_of_multipliable [Smooth H.X.hom] (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) {r s : ℝ≥0} {ρ : B.MoyPrasadRootHom hT x a r s}
    {θV : rationalPoints H → GenericLie O H} (hθV : IsBlockVectorLie B.i a.1.val O θV)
    (hρ : ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H)
        (_ : v ∈ B.filtration x a.1.val r) (w : rationalPoints H)
        (_ : w ∈ B.filtration x (2 • a.1.val) r) (_ : v * w = (g : rationalPoints H))
        (hX : θV v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r),
        ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    ∃ θ θW : rationalPoints H → GenericLie O H,
      IsBlockVectorLie B.i a.1.val O θ ∧
      (∀ w ∈ B.apartment.doubleFiltration x a.1.val r,
        IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H (θW w))) ∧
      ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H),
        v ∈ B.filtration x a.1.val r →
        ∀ w ∈ B.apartment.doubleFiltration x a.1.val r, v * w = g →
        ∃ hX : θ v + θW w ∈ B.moyPrasadRootBlockLie hT x a r,
          ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk
            (⟨_, hX⟩ : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup)) := by
  refine ⟨θV, B.moyPrasadDoubleVectorLie a, hθV,
    fun w hw => B.rootVectorLie_two_nsmul_commutator x a r hw, fun g v hv w hw hvw => ?_⟩
  have hX : θV v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r :=
    B.blockVectorLie_add_mem_moyPrasadRootBlockLie hT x a r hθV hv hw
  have hw' : w ∈ B.filtration x (2 • a.1.val) r := by
    rwa [B.apartment.doubleFiltration_of_mem x _ _ ha] at hw
  exact ⟨hX, hρ g v hv w hw' hvw hX⟩

set_option maxHeartbeats 800000 in
/-- A value formula for a root comparison on a nonmultipliable root block through the root
vector coordinate gives the representative formula, with the doubled-root vector coordinate
on the trivial doubled-root factor. -/
theorem exists_rootCoordinates_of_nonmultipliable [Smooth H.X.hom] (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∉ relativeRoots B.i) {r s : ℝ≥0} {ρ : B.MoyPrasadRootHom hT x a r s}
    (hρ : ∀ g : B.rootBlockSubgroup x r a.1,
      ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) = rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1
          (hasNoHigherRoots_of_two_nsmul_not_mem B.i (B.indivisibleRoot_nsmul_not_mem a) ha)
          O g.val ∧
        ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
    ∃ θ θW : rationalPoints H → GenericLie O H,
      IsBlockVectorLie B.i a.1.val O θ ∧
      (∀ w ∈ B.apartment.doubleFiltration x a.1.val r,
        IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H (θW w))) ∧
      ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H),
        v ∈ B.filtration x a.1.val r →
        ∀ w ∈ B.apartment.doubleFiltration x a.1.val r, v * w = g →
        ∃ hX : θ v + θW w ∈ B.moyPrasadRootBlockLie hT x a r,
          ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk
            (⟨_, hX⟩ : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup)) := by
  have hθ := isBlockVectorLie_rootVectorLie B.i B.isMaximalSplitTorus.1.1 a.1.property.1 O
    (B.indivisibleRoot_nsmul_not_mem a) ha
    (hasNoHigherRoots_of_two_nsmul_not_mem B.i (B.indivisibleRoot_nsmul_not_mem a) ha)
  refine ⟨_, rootVectorLie B.i B.isMaximalSplitTorus.1.1
    (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
    (hasNoHigherRoots_two_nsmul (B.indivisibleRoot_nsmul_not_mem a)) O, hθ,
    fun w hw => B.rootVectorLie_two_nsmul_commutator x a r hw, fun g v hv w hw hvw => ?_⟩
  have hX := B.blockVectorLie_add_mem_moyPrasadRootBlockLie hT x a r hθ hv hw
  have hw1 : w = 1 := by
    rwa [B.apartment.doubleFiltration_of_not_mem x _ _ ha, Subgroup.mem_bot] at hw
  subst hw1
  refine ⟨hX, (hρ g).elim fun X hXρ => hXρ.2.trans ?_⟩
  have hXv : X = ⟨_, hX⟩ := by
    apply Subtype.ext
    rw [hXρ.1]
    dsimp only
    rw [rootVectorLie_one, add_zero, ← hvw, mul_one]
  rw [hXv]

/-- The specified root comparisons have the representative formula through a block vector
coordinate and the doubled-root vector coordinate. -/
theorem exists_rootCoordinates [Smooth H.X.hom] (a : B.IndivisibleRoot) {r s : ℝ≥0}
    (hrs : r ≤ s) (hs : s ≤ 2 * r) {ρ : B.MoyPrasadRootHom hT x a r s}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ) :
    ∃ θ θW : rationalPoints H → GenericLie O H,
      IsBlockVectorLie B.i a.1.val O θ ∧
      (∀ w ∈ B.apartment.doubleFiltration x a.1.val r,
        IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv O H (θW w))) ∧
      ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H),
        v ∈ B.filtration x a.1.val r →
        ∀ w ∈ B.apartment.doubleFiltration x a.1.val r, v * w = g →
        ∃ hX : θ v + θW w ∈ B.moyPrasadRootBlockLie hT x a r,
          ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk
            (⟨_, hX⟩ : (B.moyPrasadRootBlockLie hT x a r).toAddSubgroup)) := by
  by_cases ha : 2 • a.1.val ∈ relativeRoots B.i
  · exact (B.moyPrasadRootHom_apply_of_multipliable hT x a ha hrs hs hρ).elim fun θV h =>
      B.exists_rootCoordinates_of_multipliable hT x a ha h.1 h.2
  · exact B.exists_rootCoordinates_of_nonmultipliable hT x a ha
      (B.moyPrasadRootHom_apply_of_nonmultipliable hT x a ha _ hρ)

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (L : t.ApartmentLift)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

set_option maxHeartbeats 800000 in
/-- Coefficient equivariance of a specified product comparison at a lifted point, from the
coefficient equivariance of the weakly induced torus comparisons. -/
theorem moyPrasadGalois_of_weaklyInducedGalois [Smooth (baseChanged F K G).X.hom]
    (hGal : WeaklyInducedMoyPrasadGaloisStatement.{u}) (x : P.Apartment) {r s : ℝ≥0}
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus)}
    {φ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hφ : L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φ)
    (σ : K ≃ₐ[F] K)
    (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
    (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
    (hgX : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
    ∃ (hg : rationalConjugate F K G σ g ∈
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
      (hX : genericLieGaloisConjugate G σ X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r),
      φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) :=
  L.moyPrasadGalois_of_representatives x φ σ
    (fun g hg => L.galois_torus_representatives hGal x hφ σ g hg)
    (fun a g hg => L.galois_root_representatives x hφ
      (fun a _ hρ => L.buildingData.exists_rootCoordinates L.centralizer_isTorus (L.e x) a
        hrs hs hρ) σ a g hg)
    g X hgX

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
