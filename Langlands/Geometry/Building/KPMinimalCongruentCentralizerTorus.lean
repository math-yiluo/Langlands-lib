import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorusStatement
import Langlands.Geometry.Building.TorusFiltration.BaseMoyPrasadStatement
import Langlands.GroupScheme.IntegralModel.LieLatticeDescentStatement
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.Geometry.Building.KPMinimalCongruentCentralizer
import Langlands.Geometry.Building.UnramifiedZeroCentralizer
import Langlands.Geometry.Building.UnramifiedSharpTorusConjugacyProof
import Langlands.Geometry.Building.CentralizerDatumBaseChange
import Langlands.Geometry.Building.TorusValuationBuildingConstruction
import Langlands.Geometry.Building.TorusFiltration.FunctorialityProof
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # The centralizer Moy–Prasad isomorphism when the centralizer is a torus

Let `P` be a parahoric building datum of `G` over a nonarchimedean local field `F` whose
centralizer `Z = Z_G(S)` is a torus. This module identifies the centralizer filtrations of
`P` with the minimal congruent filtrations of the torus `Z` over `F`:

* `Z(F)_r = P.minimalCongruentCentralizerPoints r` is `minimalCongruentBasePoints` of `Z`
  (`minimalCongruentCentralizerPoints_eq_basePoints`);
* `𝔷_r = Lie(𝒵_r)` is `minimalCongruentBaseLie` of `Z`
  (`centralizerModelLie_eq_baseLie`);
* each alternative of KP §13.5 for `G` gives the corresponding alternative for the torus `Z`
  (`centralizerTorus_alternative`).

Hence the torus case over the base field, `MinimalCongruentBaseMoyPrasadStatement`, together
with unramified descent of Lie lattices, `IntegralModel.LieLatticeDescentStatement`, implies
`MinimalCongruentCentralizerTorusIsomorphismStatement`
(`minimalCongruentCentralizerTorusIsomorphism_of_base`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-! ### Isomorphism invariance -/

section Invariance

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An isomorphism `e : T ≅ U` of tori over `K = F^ur` carries `T(K)_r` onto `U(K)_r`. -/
theorem minimalCongruentPoints_map_iso
    (T U : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (e : T.toGrp ≅ U.toGrp) (r : ℝ≥0) :
    (minimalCongruentPoints F T hT r).map (rationalPoints.map e.hom) =
      minimalCongruentPoints F U hU r := by
  apply le_antisymm
  · exact minimalCongruentFunctoriality F T U hT hU (Additive.ofMul e.hom) r
  · intro z hz
    refine ⟨rationalPoints.map e.inv z,
      minimalCongruentFunctoriality F U T hU hT (Additive.ofMul e.inv) r ⟨z, hz, rfl⟩, ?_⟩
    change (z ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = z
    simp only [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]

end Invariance

/-- A torus is a maximal torus of itself. -/
theorem isMaximalTorus_id_of_isTorus {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsTorus T.toGrp) :
    IsMaximalTorus (𝟙 T.toGrp) := by
  refine ⟨hT, IsClosedSubgroup.of_iso (Iso.refl _), ?_⟩
  intro T' i' f _ hi' hf
  have : Mono i'.hom.hom := hi'.mono_overHom
  have : Mono i' := (Grp.forget _).mono_of_mono_map (inferInstanceAs (Mono i'.hom.hom))
  refine ⟨⟨i', hf, ?_⟩⟩
  apply (cancel_mono i').mp
  rw [Category.assoc, hf, Category.comp_id, Category.id_comp]

/-! ### Groups `G(K)_{x,r}` of a commutative group over `K` -/

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- If the ambient group over `K = F^ur` is a commutative torus `U`, then
`G(K)_{x,r} = U(K)_r`: there are no relative roots, and the centralizer of the maximal split
torus is all of `U`. -/
theorem minimalCongruentMoyPrasad_eq_of_commutative
    (U : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffine U.X.left] [IsAffineHom U.toGrp.X.hom] (hU : IsTorus U.toGrp)
    (B : BuildingData F U.toGrp) (hB : IsTorus B.centralizer.Z) (x : B.Apartment)
    (r : ℝ≥0) :
    B.minimalCongruentMoyPrasad hB x r = minimalCongruentPoints F U hU r := by
  have : Smooth U.toGrp.X.hom := B.isConnectedReductive.smooth
  have hΦ : relativeRoots B.i = ∅ :=
    ValuationBuildingData.relativeRoots_eq_empty_of_commutative (T := U) B.i
      B.isMaximalSplitTorus.1
  have hempty : IsEmpty (relativeRoots B.i) := Set.isEmpty_coe_sort.mpr hΦ
  have hsharp : B.apartment.sharpFiltration x (fun _ => (r : ℝ)) = ⊥ := iSup_of_empty _
  have hc : IsCentral B.i := isCentral_to_commGroupScheme (H := U) B.i
  have htop : torusCentralizer B.i = ⊤ := (isCentral_iff_torusCentralizer_eq_top B.i).mp hc
  have hrep : (⊤ : SubgroupFunctor U.toGrp).IsRepresentedBy B.centralizer.j :=
    htop ▸ B.centralizer.isRepresentedBy
  let e : B.centralizer.Z ≅ U.toGrp :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hrep
      (SubgroupFunctor.top_isRepresentedBy_id U.toGrp)
  have he : e.hom = B.centralizer.j := by
    have h := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hrep
      (SubgroupFunctor.top_isRepresentedBy_id U.toGrp)
    rwa [Category.comp_id] at h
  show (B.minimalCongruentTorusFiltration hB r).map (rationalPoints.map B.centralizer.j) ⊔
    B.apartment.sharpFiltration x (fun _ => (r : ℝ)) = _
  rw [hsharp, sup_bot_eq, ← he]
  exact minimalCongruentPoints_map_iso F (B.centralizerTorus hB) U hB hU e r

end MaximalUnramified.BuildingData

/-! ### The Lie lattice of a model of a torus over `F` -/

section Lie

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom S.toGrp.X.hom]
  [IsAffine S.X.left] [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

omit [IsAffine S.X.left] [IsAffine (torusUnramifiedBaseChange F S).X.left] in
/-- Unramified descent of Lie lattices from `IntegralModel.LieLatticeDescentStatement`: for a
model `𝒮` of `S` over `𝒪[F]`, `X ∈ Lie(𝒮)` if and only if the base change of `X` lies in the
Lie lattice of the base change of `𝒮` to the integers of `K = F^ur`. -/
theorem baseChangeMap_mem_lieLattice_baseChangeUnramified_iff_of_descent
    (hL : IntegralModel.LieLatticeDescentStatement.{u}) (M : IntegralModel ↥𝒪[F] F S.toGrp)
    (X : GenericLie ↥𝒪[F] S.toGrp) :
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) S.toGrp X ∈
        M.baseChangeUnramified.lieLattice ↔ X ∈ M.lieLattice :=
  ⟨hL ↥𝒪[F] F S.toGrp M (fixedFieldIntegers F) (inertiaFixedField F)
      (fun x => (IntegralModel.unramifiedIntegerRange_intersection x).mp) X,
    M.baseChangeMap_mem_lieLattice (fixedFieldIntegers F) (inertiaFixedField F)⟩

/-- Let `𝒮` be a smooth model of the torus `S` over `𝒪[F]` whose integral points over the
integers of `K = F^ur` are `S(K)_r`. Then `Lie(𝒮) = 𝔰_r = minimalCongruentBaseLie F S hS r`,
given unramified descent of Lie lattices. -/
theorem lieLattice_eq_minimalCongruentBaseLie
    (hL : IntegralModel.LieLatticeDescentStatement.{u}) (M : IntegralModel ↥𝒪[F] F S.toGrp)
    (hM : M.IsSmooth) (r : ℝ≥0)
    (hp : M.baseChangeUnramified.integralPoints =
      minimalCongruentPoints F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r) :
    M.lieLattice.toAddSubgroup = minimalCongruentBaseLie F S hS r := by
  have hLie : M.baseChangeUnramified.lieLattice =
      minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r :=
    lieLattice_eq_minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS)
      r (M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM) hp
  ext X
  have h1 := baseChangeMap_mem_lieLattice_baseChangeUnramified_iff_of_descent F S hL M X
  rw [hLie] at h1
  exact h1.symm

end Lie

/-! ### The centralizer of `P` when it is a torus -/

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hT : IsTorus P.centralizer.Z)

/-- The centralizer `Z = Z_G(S)` of `P`, assumed to be a torus, as a commutative group scheme.
Its commutativity is `IsTorus.isCommMonObj`, so no structure is chosen. -/
def centralizerCommGroup : CommGroupScheme (Spec (CommRingCat.of F)) where
  toGrp := P.centralizer.Z
  comm := hT.isCommMonObj

instance centralizerCommGroup_isAffineHom :
    IsAffineHom (P.centralizerCommGroup hT).toGrp.X.hom :=
  P.centralizerAffineHom

instance centralizerCommGroup_isAffine : IsAffine (P.centralizerCommGroup hT).X.left :=
  isAffine_of_isAffineHom (P.centralizerCommGroup hT).toGrp.X.hom

instance centralizerCommGroup_baseChange_isAffine :
    IsAffine (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)).X.left := by
  change IsAffine (Limits.pullback (P.centralizerCommGroup hT).X.hom
    (baseMap F (inertiaFixedField F)))
  infer_instance

instance centralizerCommGroup_baseChange_isAffineHom :
    IsAffineHom (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)).toGrp.X.hom := by
  change IsAffineHom (Limits.pullback.snd (P.centralizerCommGroup hT).X.hom
    (baseMap F (inertiaFixedField F)))
  infer_instance

/-- **`Z(F)_r` for a torus centralizer.** If `Z` is a torus, the minimal congruent centralizer
subgroup `Z(F)_r` of KP §9.8 is the minimal congruent subgroup `S(F)_r` of the torus `Z`
over `F`. -/
theorem minimalCongruentCentralizerPoints_eq_basePoints (r : ℝ≥0) :
    P.minimalCongruentCentralizerPoints r =
      minimalCongruentBasePoints F (P.centralizerCommGroup hT) (IsTorus.baseChange hT) r := by
  have h := MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_eq_of_commutative
    (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)) (IsTorus.baseChange hT)
    P.centralizerUnramifiedApartmentLift.2.buildingData
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
    (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) r
  exact congrArg
    (fun H => Subgroup.comap (rationalExtend F (UnramifiedClosure F) P.centralizer.Z) H) h

/-- **`𝔷_r` for a torus centralizer.** If `Z` is a torus, the lattice `𝔷_r = Lie(𝒵_r)` of
the centralizer model chosen from `hZ` is the Lie filtration `𝔰_r` of the torus `Z` over
`F`. -/
theorem centralizerModelLie_eq_baseLie (hL : IntegralModel.LieLatticeDescentStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (r : ℝ≥0) :
    (P.centralizerModelLie hZ r).toAddSubgroup =
      minimalCongruentBaseLie F (P.centralizerCommGroup hT) hT r :=
  lieLattice_eq_minimalCongruentBaseLie F (P.centralizerCommGroup hT) hT hL
    (P.centralizerModel hZ r) (P.centralizerModel_isSmooth hZ r) r
    ((P.centralizerModel_unramifiedIntegralPoints hZ r).trans
      (MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_eq_of_commutative
        (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)) (IsTorus.baseChange hT)
        P.centralizerUnramifiedApartmentLift.2.buildingData
        P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus
        (P.centralizerUnramifiedApartmentLift.2.e P.centralizerBuildingPoint) r))

/-- If `Z` is a torus, then `Z_K` is a maximally split maximal torus of `G_K`. -/
theorem isMaximallySplitMaximalTorus_centralizer_baseChange :
    IsMaximallySplitMaximalTorus (T := torusUnramifiedBaseChange F (P.centralizerCommGroup hT))
      ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map
        P.centralizer.j) := by
  let b := algebraBaseMap F (UnramifiedClosure F)
  have hSK : IsSplitSubtorus (T := (CommGroupScheme.baseChange b).obj P.S)
      ((GroupScheme.baseChange b).map P.i) :=
    ⟨P.isMaximalSplitTorus.isSplitSubtorus.1.baseChange b,
      P.isMaximalSplitTorus.isSplitSubtorus.2.baseChange b⟩
  have hGK : IsConnectedReductive (baseChanged F (UnramifiedClosure F) G) :=
    connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) G P.isConnectedReductive
  have hZred : IsConnectedReductive P.centralizer.Z :=
    P.isMaximalSplitTorus.isSplitSubtorus.1.isConnectedReductive_centralizer_of_dynamic
      dynamicCentralizerReductive P.isConnectedReductive P.i P.centralizer.j
      P.centralizer.isRepresentedBy P.centralizer.isClosedSubgroup
  have hZK : IsConnectedReductive (baseChanged F (UnramifiedClosure F) P.centralizer.Z) :=
    connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) P.centralizer.Z hZred
  let t := P.centralizerUnramifiedApartmentLift.1
  have ht : IsMaximallySplitMaximalTorus
      (T := torusUnramifiedBaseChange F (P.centralizerCommGroup hT))
      (𝟙 (baseChanged F (UnramifiedClosure F) P.centralizer.Z)) :=
    ⟨isMaximalTorus_id_of_isTorus (IsTorus.baseChange hT),
      t.upstairsTorus, t.upstairsInclusion, t.upstairsInclusion, t.isMaximalSplitTorus,
      Category.comp_id _⟩
  have h := isMaximallySplitMaximalTorus_comp_centralizer hSK
    P.centralizer.isRepresentedBy_baseChange hGK hZK ht
  convert h using 1
  exact (Category.id_comp _).symm

/-- If `Z` is a torus and a maximally split maximal torus of `G_K` is weakly induced, then
`Z_K` is weakly induced: all maximally split maximal tori of `G_K` are conjugate. -/
theorem isWeaklyInducedTorus_centralizer (h : HasWeaklyInducedMaximallySplitTorus F G) :
    IsWeaklyInducedTorus F (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)) := by
  obtain ⟨T', i', hi', hW⟩ := h
  have hGK : IsConnectedReductive (baseChanged F (UnramifiedClosure F) G) :=
    connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) G P.isConnectedReductive
  obtain ⟨D, C, d, π, hcov⟩ :=
    simplyConnectedDerivedCoverExistence (UnramifiedClosure F) _ hGK
  obtain ⟨g, -, e, -⟩ := unramifiedSharpTorusConjugacy F
    (baseChanged F (UnramifiedClosure F) G) D C d π hcov
    (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)) T' _ i'
    (P.isMaximallySplitMaximalTorus_centralizer_baseChange hT) hi'
  exact IsWeaklyInducedTorus.of_iso F e hW

/-- Each alternative of KP §13.5 for `G` gives the corresponding alternative for the torus
`Z`. -/
theorem centralizerTorus_alternative {r s : ℝ≥0} (h : MoyPrasadAlternative F G r s) :
    (IsWeaklyInducedTorus F (torusUnramifiedBaseChange F (P.centralizerCommGroup hT)) ∧
        s ≤ 2 * r) ∨
      (∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2 * n) ∨
      (s ≤ 2 * r ∧ 2 * r ≤ r + 1) :=
  h.imp_left fun h1 => ⟨P.isWeaklyInducedTorus_centralizer hT h1.1, h1.2⟩

end ParahoricBuildingData

/-- **The centralizer component of KP Theorem 13.5.1 (1) for a torus centralizer, from the
torus case over the base field** and unramified descent of Lie lattices. -/
theorem minimalCongruentCentralizerTorusIsomorphism_of_base
    (hL : IntegralModel.LieLatticeDescentStatement.{u})
    (h : MinimalCongruentBaseMoyPrasadStatement.{u}) :
    MinimalCongruentCentralizerTorusIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hZ hT r s hr hrs halt
  have hb := h F (P.centralizerCommGroup hT) hT r s hr hrs (P.centralizerTorus_alternative hT halt)
  rw [P.minimalCongruentCentralizerPoints_eq_basePoints hT r,
    P.minimalCongruentCentralizerPoints_eq_basePoints hT s,
    P.centralizerModelLie_eq_baseLie hT hL hZ r, P.centralizerModelLie_eq_baseLie hT hL hZ s]
  exact hb

end Langlands.Geometry.Building
