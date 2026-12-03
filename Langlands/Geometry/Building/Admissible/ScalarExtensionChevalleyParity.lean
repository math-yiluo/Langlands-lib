import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyOrigin
import Langlands.Geometry.Building.ApartmentValueReflectionInduction
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.Geometry.Building.QuasiSplitMultipliablePieces
import Langlands.Geometry.Building.ValuationBuildingApartmentAxiomTransport
import Langlands.GroupScheme.Rational.RootFactorPairGaloisTransport
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport

/-! # Values of the Chevalley origin on points fixed by a subgroup of the Galois group -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ChevalleyOrigin

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k ℓ G)

local notation "G_ℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k ℓ)) G
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.torus
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.inclusion

private instance parityAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k ℓ))
  infer_instance

variable (G) in
/-- The rational points of `G_ℓ` fixed by every element of a subgroup `H` of `Gal(ℓ/k)`. -/
def fixedPoints (H : Subgroup (ℓ ≃ₐ[k] ℓ)) : Subgroup (rationalPoints G_ℓ) where
  carrier := {g | ∀ σ ∈ H, rationalConjugate k ℓ G σ g = g}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := map_one _
  inv_mem' {a} ha σ hσ := by rw [map_inv, ha σ hσ]

/-- An automorphism acting trivially on the characters of the descended torus fixes every
simple root. -/
theorem action_eq_self {σ : ℓ ≃ₐ[k] ℓ}
    (hσ : ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (a : P.pinning.base.support) : P.action σ a = a := by
  have h := P.action_root σ a
  rw [hσ] at h
  exact Subtype.ext (P.pinning.rootDatum.root.injective
    ((characterLattice.congr P.torusIso).injective h))

/-- Such an automorphism acts on a simple-root map through its coefficient. -/
theorem rationalConjugate_rootMap {σ : ℓ ≃ₐ[k] ℓ}
    (hσ : ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (a : P.pinning.base.support) (c : ℓ) :
    rationalConjugate k ℓ G σ ((P.rootMaps a).toRootParametrization.rationalPoint c) =
      (P.rootMaps a).toRootParametrization.rationalPoint (σ c) := by
  rw [SplitPinning.RootMapsGaloisCompatible.rationalPoint k ℓ P.rootMaps_compatible σ a c]
  have key : ∀ b, b = a → (P.rootMaps b).toRootParametrization.rationalPoint (σ c) =
      (P.rootMaps a).toRootParametrization.rationalPoint (σ c) := by
    rintro b rfl
    rfl
  exact key _ (action_eq_self P hσ a)

/-- Every point of a simple-root group is a value of its simple-root map. -/
theorem exists_rootMap_eq (a : P.pinning.base.support) {X : rationalPoints G_ℓ}
    (hX : X ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a))) :
    ∃ c : ℓ, (P.rootMaps a).toRootParametrization.rationalPoint c = X := by
  rw [rootGroupPoints_eq_of_torusIso P.torusIso P.inclusion_eq] at hX
  obtain ⟨c, hc⟩ :=
    ((P.rootMaps a).toRootParametrization.mem_rootSubgroup_iff (Over.mk (𝟙 _)) X).1 hX
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of ℓ)).hom c, ?_⟩
  rw [SplitPinning.RootParametrization.rationalPoint, ← hc]
  congr 1
  exact (Scheme.ΓSpecIso (CommRingCat.of ℓ)).hom_inv_id_apply c

/-- The values of a simple-root map lie in the corresponding root group. -/
theorem rootMap_mem (a : P.pinning.base.support) (c : ℓ) :
    (P.rootMaps a).toRootParametrization.rationalPoint c ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) := by
  rw [rootGroupPoints_eq_of_torusIso P.torusIso P.inclusion_eq]
  exact ((P.rootMaps a).toRootParametrization.mem_rootSubgroup_iff (Over.mk (𝟙 _)) _).2
    ⟨_, rfl⟩

variable (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
  [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left]

omit [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left] in
/-- The pinning root datum, transported to the descended torus, is the root datum of `t_ℓ`. -/
theorem isRootDatumOf_transport :
    IsRootDatumOf t_ℓ (torusTransportRootDatum P.torusIso P.pinning.rootDatum) :=
  IsRootDatumOf.torusTransport P.torusIso (Iso.refl G_ℓ) (inclusion_square P)
    P.pinning.isRootDatum

/-- On a simple root group, the value of the origin at a nontrivial `H`-fixed point is the
order of an `H`-fixed nonzero coefficient. -/
theorem origin_val_simple_mem (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (Z : Set (WithTop ℝ))
    (hZ : ∀ c : ℓ, c ≠ 0 → (∀ σ ∈ H, σ c = c) → IntegerValuation.additiveOrder vℓ c ∈ Z)
    (a : P.pinning.base.support) {Y : rationalPoints G_ℓ}
    (hY : Y ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)))
    (hYH : Y ∈ fixedPoints G H) (hY1 : Y ≠ 1) :
    (origin P vℓ hv hG hT ht D).val
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) Y ∈ Z := by
  obtain ⟨c, rfl⟩ := exists_rootMap_eq P a hY
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hY1
    exact ((P.rootMaps a).toRootParametrization.point_eq_one_iff _ _).2 (by simp)
  have hcH : ∀ σ ∈ H, σ c = c := by
    intro σ hσ
    have h := hYH σ hσ
    rw [rationalConjugate_rootMap P (hH σ hσ)] at h
    exact (Scheme.ΓSpecIso (CommRingCat.of ℓ)).commRingCatIsoToRingEquiv.symm.injective
      ((P.rootMaps a).toRootParametrization.point_injective _ h)
  rw [origin_simpleRoot P vℓ hv hG hT ht D a c]
  exact hZ c hc0 hcH

private theorem oppositePair_fixed (hT : IsSplitTorus (T_ℓ).toGrp)
    {H : Subgroup (ℓ ≃ₐ[k] ℓ)} {a : characterLattice T_ℓ}
    (haH : ∀ σ ∈ H, characterLattice.galoisRepresentation k ℓ P.torus σ a = a)
    (ha : a ≠ 0) {X : rationalPoints G_ℓ}
    (hX : X ∈ rootGroupPoints (S := T_ℓ) t_ℓ a) (hX1 : X ≠ 1) (hXH : X ∈ fixedPoints G H)
    {p : rationalPoints G_ℓ × rationalPoints G_ℓ}
    (hp : RelativeRoot.IsOppositeFactorPair (T := T_ℓ) t_ℓ a X p) :
    p.1 * X * p.2 ∈ fixedPoints G H := by
  intro σ hσ
  have hσX : rationalConjugate k ℓ G σ X = X := hXH σ hσ
  have hpσ := RelativeRoot.IsOppositeFactorPair.rationalConjugate
    k ℓ (T := P.torus) (G := G) P.inclusion hp σ
  rw [haH σ hσ, hσX] at hpσ
  have he := RelativeRoot.IsOppositeFactorPair.eq (T := T_ℓ) t_ℓ hT ha hX hX1 hp hpσ
  have hfst : p.1 = rationalConjugate k ℓ G σ p.1 := congrArg Prod.fst he
  have hsnd : p.2 = rationalConjugate k ℓ G σ p.2 := congrArg Prod.snd he
  change rationalConjugate k ℓ G σ (p.1 * X * p.2) = p.1 * X * p.2
  rw [map_mul, map_mul, ← hfst, ← hsnd, hσX]

omit [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left] in
private theorem transportedRoot_mem (j : P.pinning.rootIndex) :
    characterLattice.congr P.torusIso (P.pinning.rootDatum.root j) ∈
      relativeRoots (T := T_ℓ) t_ℓ :=
  root_mem_relativeRoots (T := T_ℓ) t_ℓ (isRootDatumOf_transport P) j

private abbrev splitBuilding (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C) :
    IntegerValuationBuildingData vℓ G_ℓ :=
  ⟨hG, T_ℓ, t_ℓ, ht.isMaximalSplitTorus hT, D, C, hω⟩

private theorem oppositePair_fixes_origin (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (a : P.pinning.base.support) {X : rationalPoints G_ℓ}
    (hX : X ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)))
    (hX1 : X ≠ 1) {p : rationalPoints G_ℓ × rationalPoints G_ℓ}
    (hp : RelativeRoot.IsOppositeFactorPair (T := T_ℓ) t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) X p)
    (hzero : (origin P vℓ hv hG hT ht D).val
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) X = 0) :
    (⟨p.1 * X * p.2, hp.2.2⟩ : normalizerPoints (T := T_ℓ) t_ℓ) •
      origin P vℓ hv hG hT ht D = origin P vℓ hv hG hT ht D := by
  let B := splitBuilding P vℓ hG hT ht D C hω
  let α : relativeRoots (T := T_ℓ) t_ℓ :=
    ⟨_, transportedRoot_mem P a.val⟩
  exact B.hasRootReflections α X hX hX1 p hp (origin P vℓ hv hG hT ht D) hzero

private theorem oppositePair_weyl (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (a : P.pinning.base.support) {X : rationalPoints G_ℓ}
    (hX : X ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)))
    (hX1 : X ≠ 1) {p : rationalPoints G_ℓ × rationalPoints G_ℓ}
    (hp : RelativeRoot.IsOppositeFactorPair (T := T_ℓ) t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) X p)
    (j : P.pinning.rootIndex) :
    weylAction (T := T_ℓ) t_ℓ (⟨p.1 * X * p.2, hp.2.2⟩ : normalizerPoints (T := T_ℓ) t_ℓ)
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root j)) =
      characterLattice.congr P.torusIso
        (P.pinning.rootDatum.root (P.pinning.rootDatum.reflectionPerm a j)) := by
  have := hG.smooth
  have hw := weylAction_oppositeFactorPair_eq (T := T_ℓ) t_ℓ hT ht.2.1
    (isRootDatumOf_transport P) a.val hX hX1 hp
    (characterLattice.congr P.torusIso (P.pinning.rootDatum.root j))
  rw [RootPairing.root_reflectionPerm, ← torusTransportRootDatum_reflection,
    RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply]
  exact hw

/-- For a simple root `a`, the product `m(x_a(1))` of the opposite factor pair of `x_a(1)` is
`H`-fixed, fixes the origin and acts on the roots by the reflection in `a`. -/
theorem exists_fixed_reflection (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (a : P.pinning.base.support) :
    ∃ n : normalizerPoints (T := T_ℓ) t_ℓ, (n : rationalPoints G_ℓ) ∈ fixedPoints G H ∧
      n • origin P vℓ hv hG hT ht D = origin P vℓ hv hG hT ht D ∧
      ∀ j, weylAction (T := T_ℓ) t_ℓ n
          (characterLattice.congr P.torusIso (P.pinning.rootDatum.root j)) =
        characterLattice.congr P.torusIso
          (P.pinning.rootDatum.root (P.pinning.rootDatum.reflectionPerm a j)) := by
  let B := splitBuilding P vℓ hG hT ht D C hω
  let X : rationalPoints G_ℓ := (P.rootMaps a).toRootParametrization.rationalPoint 1
  have hX : X ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) :=
    rootMap_mem P a 1
  have hX1 : X ≠ 1 :=
    (P.rootMaps a).toRootParametrization.rationalPoint_ne_one one_ne_zero
  have hα := transportedRoot_mem P a.val
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs _ hα X hX hX1
  have hXH : X ∈ fixedPoints G H := by
    intro σ hσ
    dsimp only [X]
    rw [rationalConjugate_rootMap P (hH σ hσ), map_one]
  have hzero : (origin P vℓ hv hG hT ht D).val
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) X = 0 := by
    dsimp only [X]
    rw [origin_simpleRoot P vℓ hv hG hT ht D a 1, AddValuation.map_one]
  exact ⟨⟨p.1 * X * p.2, hp.2.2⟩,
    oppositePair_fixed P hT (fun σ hσ => hH σ hσ _) hα.1 hX hX1 hXH hp,
    oppositePair_fixes_origin P vℓ hv hG hT ht D C hω a hX hX1 hp hzero,
    oppositePair_weyl P hG hT ht a hX hX1 hp⟩

/-- Let `H ≤ Gal(ℓ/k)` act trivially on the characters of the descended torus, and let every
nonzero `H`-fixed scalar have order in `Z`. Then at the Chevalley origin, every nontrivial
`H`-fixed point of a root group has value in `Z`. The case of simple roots is the order of the
coefficient of a simple-root map; the general case follows by reflection induction, using the
products `m(x_a(1))` of opposite factor pairs, which are `H`-fixed by uniqueness of such pairs
and fix the origin since `x_a(1)` has value `0` there. -/
theorem origin_val_mem (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (Z : Set (WithTop ℝ))
    (hZ : ∀ c : ℓ, c ≠ 0 → (∀ σ ∈ H, σ c = c) → IntegerValuation.additiveOrder vℓ c ∈ Z)
    (j : P.pinning.rootIndex) {X : rationalPoints G_ℓ}
    (hX : X ∈ rootGroupPoints t_ℓ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root j)))
    (hXH : X ∈ fixedPoints G H) (hX1 : X ≠ 1) :
    (origin P vℓ hv hG hT ht D).val
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root j)) X ∈ Z := by
  have : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  refine KPApartmentData.val_mem_of_simple D (origin P vℓ hv hG hT ht D) (fixedPoints G H) Z
    P.pinning.rootDatum P.pinning.base
    (fun j => characterLattice.congr P.torusIso (P.pinning.rootDatum.root j))
    ?_ ?_ ?_ j hX hXH hX1
  · intro j
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    exact (characterLattice.congr P.torusIso).map_neg _
  · intro a ha Y hY hYH hY1
    exact origin_val_simple_mem P vℓ hv hG hT ht D H hH Z hZ ⟨a, ha⟩ hY hYH hY1
  · intro a ha
    exact exists_fixed_reflection P vℓ hv hG hT ht D C hω H hH ⟨a, ha⟩

end ChevalleyOrigin

end Langlands.Geometry.Building
