import Langlands.Geometry.Building.QuasiSplitAbsolutelySpecialStatement
import Langlands.Geometry.Building.QuasiSplitAdjointTorusLatticeProof
import Langlands.Geometry.Building.QuasiSplitChevalleyTranslationProof
import Langlands.Geometry.Building.QuasiSplitChevalleyAffineRootsProof
import Langlands.Geometry.Building.QuasiSplitAdjustedChevalleyJumpsSpecialness
import Langlands.Geometry.Building.BuildingSpecialPointComparison
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.GroupScheme.Lie.RootOrbitCharacterDescent
import Langlands.GroupScheme.Rational.MultipliableRootNoncommutation
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.RootSupportBaseChange

/-! # Absolutely special points on a quasi-split apartment -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom
  GaloisPinningData.baseChangeLocallyOfFiniteType

section Tower

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]

local notation "F₁" => CommGroupScheme.baseChange (algebraBaseMap k ℓ)
local notation "F₂" => CommGroupScheme.baseChange (algebraBaseMap ℓ K)
local notation "F" => CommGroupScheme.baseChange (algebraBaseMap k K)

private theorem characterTowerEquiv_baseChange
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (χ : characterLattice T) :
    characterTowerEquiv k ℓ K T (characterLattice.baseChange (algebraBaseMap k K) T χ) =
      characterLattice.baseChange (algebraBaseMap ℓ K) ((F₁).obj T)
        (characterLattice.baseChange (algebraBaseMap k ℓ) T χ) := by
  have h := StarActionFiniteStage.towerCharacterOf_baseChange (algebraBaseMap k ℓ)
    (algebraBaseMap ℓ K) (algebraBaseMap k K) (algebraBaseMap_comp_algebraBaseMap k ℓ K) T χ
  rw [characterTowerEquiv_apply, ← h]
  exact Iso.inv_hom_id_assoc (torusTowerIso k ℓ K T) _

private theorem restrict_baseChange_eq
    {S T : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (s : S ⟶ T) (β : characterLattice ((F).obj T)) (α : characterLattice S)
    (χ : characterLattice ((F₁).obj T))
    (hχ : characterLattice.baseChange (algebraBaseMap ℓ K) ((F₁).obj T) χ =
      characterTowerEquiv k ℓ K T β)
    (hα : (F).map s ≫ β = characterLattice.baseChange (algebraBaseMap k K) S α) :
    (F₁).map s ≫ χ = characterLattice.baseChange (algebraBaseMap k ℓ) S α := by
  apply (characterLattice.baseChangeEquiv (algebraBaseMap ℓ K) ((F₁).obj S)
    (hS.baseChange (algebraBaseMap k ℓ))).injective
  simp only [characterLattice.baseChangeEquiv_apply, characterLattice.baseChange_precomp]
  rw [hχ, ← characterTowerEquiv_comp, hα, characterTowerEquiv_baseChange]

variable [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "hjcℓ" => baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "t" => (Additive.ofMul (torusCentralizerFactor C.i hjℓ) :
  C.S ⟶ Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) P.torus)
local notation "e" => (henselianRamificationIndex hv hH ℓ : ℝ)

omit [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] in
include hj ha hCa in
private theorem exists_splitPartMap :
    ∃ s₀ : (F₁).obj B.S ⟶ C.S,
      CommGroupScheme.groupHom s₀ ≫ C.i =
        (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i := by
  obtain ⟨f, hf, _⟩ := ha.2 ((F₁).obj B.S)
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map (torusCentralizerFactor B.i hj))
    (B.isMaximalSplitTorus.isSplitSubtorus.1.baseChange (algebraBaseMap k ℓ))
  refine ⟨Additive.ofMul f, ?_⟩
  change f ≫ C.i = _
  rw [← hCa, ← Category.assoc, hf, ← Functor.map_comp, torusCentralizerFactor_comp]

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] in
private theorem restrict_eq_of_tower (s₀ : (F₁).obj B.S ⟶ C.S)
    (hf : s₀ ≫ t = (F₁).map s)
    (β : characterLattice ((F).obj P.torus)) (α : characterLattice B.S)
    (χℓ : characterLattice C.S)
    (hχℓ : (F₂).map t ≫ characterTowerEquiv k ℓ K P.torus β =
      characterLattice.baseChange (algebraBaseMap ℓ K) C.S χℓ)
    (hα : (F).map s ≫ β = characterLattice.baseChange (algebraBaseMap k K) B.S α) :
    s₀ ≫ χℓ = characterLattice.baseChange (algebraBaseMap k ℓ) B.S α := by
  apply (characterLattice.baseChangeEquiv (algebraBaseMap ℓ K) ((F₁).obj B.S)
    (B.isMaximalSplitTorus.isSplitSubtorus.1.baseChange (algebraBaseMap k ℓ))).injective
  simp only [characterLattice.baseChangeEquiv_apply, characterLattice.baseChange_precomp]
  calc
    (F₂).map s₀ ≫ characterLattice.baseChange (algebraBaseMap ℓ K) C.S χℓ =
        (F₂).map ((F₁).map s) ≫ characterTowerEquiv k ℓ K P.torus β := by
      rw [← hχℓ, ← Category.assoc, ← Functor.map_comp, hf]
    _ = characterLattice.baseChange (algebraBaseMap ℓ K) ((F₁).obj B.S)
        (characterLattice.baseChange (algebraBaseMap k ℓ) B.S α) := by
      rw [← characterTowerEquiv_comp, hα, characterTowerEquiv_baseChange]

private theorem eval_scaled_splitPartMap (s₀ : (F₁).obj B.S ⟶ C.S)
    (χℓ : characterLattice C.S) (α : characterLattice B.S)
    (h : s₀ ≫ χℓ = characterLattice.baseChange (algebraBaseMap k ℓ) B.S α) (w : V B.S) :
    eval C.S χℓ (e • cocharacterMapReal s₀
      (splitCocharacterBaseChange (K := ℓ) B.S B.isMaximalSplitTorus.isSplitSubtorus.1 w)) =
      e * eval B.S α w := by
  rw [map_smul, eval_cocharacterMapReal, h, eval_splitCocharacterBaseChange]
  rfl

omit [FiniteDimensional k K] in
include hjc in
private theorem adjointTorusTranslation_tower (s₀ : (F₁).obj B.S ⟶ C.S)
    (hs₀ : CommGroupScheme.groupHom s₀ ≫ C.i =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i)
    (w : V B.S) (hw : B.IsAdjointTorusTranslation hH P hj w) :
    C.IsAdjointTorusTranslation hHℓ Pℓ hjℓ
      (e • cocharacterMapReal s₀ (splitCocharacterBaseChange (K := ℓ) B.S
        B.isMaximalSplitTorus.isSplitSubtorus.1 w)) := by
  obtain ⟨c, hc, hcw⟩ := hw
  refine ⟨c, fun σ δ => hc (σ.restrictScalars k) δ, ?_⟩
  intro δ χℓ hχℓ
  let α := QuasiSplitAdjointTorusLattice.simpleRestriction B P hj δ
  have hα := (QuasiSplitAdjointTorusLattice.baseChange_simpleRestriction B P hj δ).symm
  have hβ : QuasiSplitAdjointTorusLattice.simpleChar Pℓ δ =
      characterTowerEquiv k ℓ K P.torus (QuasiSplitAdjointTorusLattice.simpleChar P δ) := by
    let b : P.pinning.base.support := δ
    change (P.towerTorusIso ℓ).inv ≫ P.pinning.rootDatum.root b =
      (torusTowerIso k ℓ K P.torus).inv ≫ P.torusIso.inv ≫ P.pinning.rootDatum.root b
    simp [GaloisCompatiblePinningData.towerTorusIso, Category.assoc]
  change (F₂).map t ≫ QuasiSplitAdjointTorusLattice.simpleChar Pℓ δ =
    characterLattice.baseChange (algebraBaseMap ℓ K) C.S χℓ at hχℓ
  rw [hβ] at hχℓ
  have h := restrict_eq_of_tower hv hH B P hj C a ha hCa s₀
    (splitPartFactor_comp hv hH P B hj hjc C a ha hCa s₀ hs₀) _ α χℓ hχℓ hα
  rw [eval_scaled_splitPartMap hv hH B C s₀ χℓ α h w,
    henselianExtensionValuation_tower hv hH ℓ K, ← hcw δ α hα, SU3Root.scaleTop_coe]

end Tower

section RootTransport

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

set_option maxHeartbeats 1200000 in
private theorem exists_rootOrbitCharacter [FiniteDimensional k K] [IsGalois k K]
    (P : GaloisCompatiblePinningData k K G) (hjc : IsClosedSubgroup P.inclusion)
    (β : roots (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus)
      (G := baseChanged k K G) ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)) :
    let ℓ := rootOrbitField k K P.inclusion β
    ∃ χ : characterLattice ((P.baseChangeTower ℓ).torus),
      characterLattice.baseChange (algebraBaseMap ℓ K) (P.baseChangeTower ℓ).torus χ =
        characterTowerEquiv k ℓ K P.torus β.val := by
  intro ℓ
  let T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus
  have : IsAffineHom T.X.hom := (baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc).isAffineHom
  let β' := characterTowerEquiv k ℓ K P.torus β.val
  have hβ' : β' ∈ (characterLattice.galoisRepresentation ℓ K T).invariants := by
    intro σ
    change characterLattice.galoisRepresentation ℓ K T σ β' = β'
    exact (characterTowerEquiv_galoisRepresentation k ℓ K P.torus σ β.val).symm.trans
      (congrArg (characterTowerEquiv k ℓ K P.torus)
        (galoisRepresentation_rootOrbitField k K P.inclusion β σ))
  obtain ⟨χ, hχ⟩ := (galoisInvariantLattices ℓ K T).1.surjective ⟨β', hβ'⟩
  exact ⟨χ, congrArg Subtype.val hχ⟩

private theorem mem_roots_commonExtension_iff [Algebra K L] [IsScalarTower k K L]
    [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
    (χ : characterLattice T) :
    characterLattice.baseChange (algebraBaseMap k L) T χ ∈
        roots ((GroupScheme.baseChange (algebraBaseMap k L)).map j) ↔
      characterLattice.baseChange (algebraBaseMap k K) T χ ∈
        roots ((GroupScheme.baseChange (algebraBaseMap k K)).map j) := by
  have : LocallyOfFiniteType (baseChanged k K G).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom (algebraBaseMap k K))
    infer_instance
  have h := roots_mem_of_transport_iff (torusTowerIso k K L T)
    (towerBaseChangeIso k K L G).symm (towerBaseChangeIso_square k K L j)
    (characterLattice.baseChange (algebraBaseMap k L) T χ)
  refine h.symm.trans ?_
  change characterTowerEquiv k K L T (characterLattice.baseChange (algebraBaseMap k L) T χ) ∈
    roots _ ↔ _
  rw [characterTowerEquiv_baseChange]
  exact mem_roots_baseChange_iff (baseChanged k K G) _ hT _ _

private theorem mem_roots_otherSplittingField [FiniteDimensional k K] [FiniteDimensional k L]
    [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)
    (hK : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
    (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).toGrp)
    (χ : characterLattice T)
    (hχ : characterLattice.baseChange (algebraBaseMap k K) T χ ∈
      roots ((GroupScheme.baseChange (algebraBaseMap k K)).map j)) :
    characterLattice.baseChange (algebraBaseMap k L) T χ ∈
      roots ((GroupScheme.baseChange (algebraBaseMap k L)).map j) := by
  let f : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let g : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure k) := f.toAlgebra
  let : Algebra L (AlgebraicClosure k) := g.toAlgebra
  let : IsScalarTower k K (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : IsScalarTower k L (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  exact (mem_roots_commonExtension_iff (L := AlgebraicClosure k) j hL χ).mp
    ((mem_roots_commonExtension_iff (L := AlgebraicClosure k) j hK χ).mpr hχ)

private theorem mem_roots_otherSplittingField_congr [FiniteDimensional k K] [FiniteDimensional k L]
    [LocallyOfFiniteType G.X.hom]
    {T U : CommGroupScheme (Spec (CommRingCat.of k))} (e : T ≅ U)
    (j : T.toGrp ⟶ G) (j' : U.toGrp ⟶ G) (he : CommGroupScheme.groupHom e.hom ≫ j' = j)
    (hK : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
    (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj U).toGrp)
    (χ : characterLattice T)
    (hχ : characterLattice.baseChange (algebraBaseMap k K) T χ ∈
      roots ((GroupScheme.baseChange (algebraBaseMap k K)).map j)) :
    characterLattice.baseChange (algebraBaseMap k L) U (characterLattice.congr e χ) ∈
      roots ((GroupScheme.baseChange (algebraBaseMap k L)).map j') := by
  let F := CommGroupScheme.baseChange (algebraBaseMap k L)
  let Fg := GroupScheme.baseChange (algebraBaseMap k L)
  let eL := F.mapIso e
  have hsq : Fg.map j ≫ (Iso.refl (Fg.obj G)).hom =
      CommGroupScheme.groupHom eL.hom ≫ Fg.map j' := by
    change Fg.map j ≫ 𝟙 _ = Fg.map (CommGroupScheme.groupHom e.hom) ≫ Fg.map j'
    rw [Category.comp_id, ← Fg.map_comp, he]
  have hχL := mem_roots_otherSplittingField j hK
    (IsSplitTorus.of_iso (CommGroupScheme.groupIso eL) hL) χ hχ
  have h := (roots_mem_of_transport_iff eL (Iso.refl (Fg.obj G)) hsq
    (characterLattice.baseChange (algebraBaseMap k L) T χ)).mpr hχL
  rw [characterLattice.congr_apply, characterLattice.baseChange_precomp]
  exact h

end RootTransport

section RationalRoot

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "F" => CommGroupScheme.baseChange b
local notation "GK" => baseChanged k K G
local notation "jK" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "TK" => CategoryTheory.Functor.obj F P.torus
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)

attribute [local instance] rootsGaloisAction

omit [FiniteDimensional k K] [IsGalois k K] in
private theorem restrict_rationalRoot_mem (hjc : IsClosedSubgroup P.inclusion)
    (χ : characterLattice P.torus) (β : roots (T := TK) (G := GK) jK)
    (hβ : β.val = characterLattice.baseChange b P.torus χ) :
    s ≫ χ ∈ relativeRoots B.i := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let hT := P.isSplitTorus_baseChange
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
    P.inclusion := hs.symm ▸ hj
  have hjK : CommGroupScheme.groupHom ((F).map s) ≫ jK = (GroupScheme.baseChange b).map B.i :=
    ((GroupScheme.baseChange b).map_comp (CommGroupScheme.groupHom s) P.inclusion).symm.trans
      (congrArg (GroupScheme.baseChange b).map hs)
  have hres : characterLattice.baseChange b B.S (s ≫ χ) = (F).map s ≫ β.val :=
    (characterLattice.baseChange_precomp b s χ).trans
      (congrArg (fun z : characterLattice TK => (F).map s ≫ z) hβ.symm)
  have hroot := (mem_roots_comp_iff hT (hS.baseChange b) ((F).map s) jK _).mpr
    ⟨root_restrict_ne_zero_of_torusCentralizer k K s P.inclusion hS hT hcent β,
      β.val, β.property, rfl⟩
  rw [relativeRoots_eq_roots]
  apply (mem_roots_baseChange_iff (K := K) G B.S hS B.i _).mp
  exact hres.symm ▸ hjK ▸ hroot

set_option maxHeartbeats 800000 in
private theorem nonmultipliable_of_rationalRoot (hjc : IsClosedSubgroup P.inclusion)
    (a : relativeRoots B.i) (χ : characterLattice P.torus)
    (β : roots (T := TK) (G := GK) jK)
    (hβ : β.val = characterLattice.baseChange b P.torus χ)
    (ha : (F).map s ≫ β.val = characterLattice.baseChange b B.S a.val) :
    2 • a.val ∉ relativeRoots B.i := by
  intro h₂
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) :=
    hs.symm ▸ B.isMaximalSplitTorus
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
    P.inclusion := hs.symm ▸ hj
  let Q := torusTransportRootDatum P.torusIso P.pinning.rootDatum
  have hQ : IsRootDatumOf (T := TK) jK Q :=
    P.pinning.isRootDatum.torusTransport P.torusIso (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, P.inclusion_eq])
  let hT := P.isSplitTorus_baseChange
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  let : HasUniqueDiv (ℚ ⊗[ℤ] characterLattice P.pinning.torus) := HasUniqueDiv.of_module_rat _
  let : HasUniqueDiv (characterLattice P.pinning.torus) :=
    P.pinning.isSplitTorus.character_toRat_injective.hasUniqueDiv
      Langlands.LinearAlgebra.RationalSpan.toRat
  have hred (r : P.pinning.rootIndex) : Q.root r + Q.root r ∉ Set.range Q.root := by
    rintro ⟨r', hr'⟩
    refine P.pinning.rootDatum.nsmul_notMem_range_root (n := 2) (i := r) ?_
    refine ⟨r', (characterLattice.congr P.torusIso).injective ?_⟩
    rw [two_nsmul, map_add]
    exact hr'
  have hzero := root_restrict_ne_zero_of_torusCentralizer k K s P.inclusion hS hT hcent
  obtain ⟨r, r', _, ⟨hr, hr', hp, _⟩, _, _⟩ :=
    MultipliableRootNoncommutation.exists_partner k K s P.inclusion hS
      (hmax.of_comp hjc).isLargestSplitSubtorus hT (hjc.baseChange b) hQ hzero hred
      (a := a.val) (by rw [hs]; exact a.property) (by rwa [hs])
  have horbit := rootOrbit_eq_restrictionFiber_of_torusCentralizer k K s P.inclusion
    hmax hjc hcent hT hQ a.val (β := β) ha
  have hr_eq (m : P.pinning.rootIndex)
      (hm : (F).map s ≫ Q.root m = characterLattice.baseChange b B.S a.val) : Q.root m = β.val := by
    let βm : roots (T := TK) (G := GK) jK := ⟨Q.root m, hQ.2.1 ▸ ⟨m, rfl⟩⟩
    have hγ : βm ∈ rootRestrictionFiber k K P.inclusion s a.val := hm
    rw [← horbit] at hγ
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hγ
    calc
      Q.root m = characterLattice.galoisRepresentation k K P.torus σ β.val :=
        (congrArg Subtype.val hσ).symm
      _ = β.val := by rw [hβ, characterLattice.galoisRepresentation_baseChange]
  have hr_eq' := Q.root.injective ((hr_eq r hr).trans (hr_eq r' hr').symm)
  rw [← hr_eq', Q.pairing_same] at hp
  norm_num at hp

omit [IsGalois k K] in
private theorem henselianValueStep_eq_one_of_finrank_one [Algebra.IsSeparable k K]
    (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
    (hK : Module.finrank k K = 1) : henselianValueStep hv hH K = 1 := by
  obtain ⟨hc, hvalues⟩ := henselianValueStep_spec hv hH K
  obtain ⟨he, hec⟩ := henselianRamificationIndex_spec hv hH K
  have hmem : henselianValueStep hv hH K ∈ valueLattice (henselianValueStep hv hH K) :=
    ⟨1, by simp⟩
  rw [← hvalues] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  obtain ⟨n, hn⟩ := henselianSeparableAddValuation_exists_lattice_value v hH K hx0
  rw [hK, Nat.cast_one, div_one, hx, WithTop.coe_inj] at hn
  have hn' : 0 < n := by exact_mod_cast hn ▸ hc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have heR : (1 : ℝ) ≤ (henselianRamificationIndex hv hH K : ℝ) := by
    exact_mod_cast (show 1 ≤ henselianRamificationIndex hv hH K by omega)
  apply le_antisymm _ (hn ▸ hnR)
  calc
    henselianValueStep hv hH K = 1 * henselianValueStep hv hH K := (one_mul _).symm
    _ ≤ (henselianRamificationIndex hv hH K : ℝ) * henselianValueStep hv hH K :=
      mul_le_mul_of_nonneg_right heR hc.le
    _ = 1 := hec

set_option maxHeartbeats 800000 in
private theorem henselianValueStep_rationalRoot
    (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
    (χ : characterLattice P.torus) (β : roots (T := TK) (G := GK) jK)
    (hβ : β.val = characterLattice.baseChange b P.torus χ) :
    henselianValueStep hv hH (rootOrbitField k K P.inclusion β) = 1 := by
  have horbit : MulAction.stabilizer (K ≃ₐ[k] K) β = ⊤ := by
    apply top_unique
    intro σ _
    apply MulAction.mem_stabilizer_iff.mpr
    apply Subtype.ext
    rw [rootsGaloisAction_coe, hβ, characterLattice.galoisRepresentation_baseChange]
  have hfield : rootOrbitField k K P.inclusion β = ⊥ := by
    change IntermediateField.fixedField (MulAction.stabilizer (K ≃ₐ[k] K) β) = ⊥
    rw [horbit, IsGalois.fixedField_top]
  have hfin := congrArg (fun E : IntermediateField k K => Module.finrank k E) hfield
  exact henselianValueStep_eq_one_of_finrank_one hv hH (hfin.trans IntermediateField.finrank_bot)

end RationalRoot

section RelativeDirection

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)

private theorem no_half_of_splitPartMap
    {vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))}
    (C : IntegerValuationBuildingData vℓ (baseChanged k ℓ G))
    (s₀ : (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj B.S ⟶ C.S)
    (hs₀ : CommGroupScheme.groupHom s₀ ≫ C.i =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i)
    (a : relativeRoots B.i) (ha : ∀ b ∈ relativeRoots B.i, 2 • b ≠ a.val)
    (c : characterLattice C.S)
    (hc : s₀ ≫ c = characterLattice.baseChange (algebraBaseMap k ℓ) B.S a.val) :
    ∀ d ∈ relativeRoots C.i, 2 • d ≠ c := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let e := characterLattice.baseChangeEquiv (algebraBaseMap k ℓ) B.S hS
  intro d hd he
  obtain ⟨d₀, hd₀⟩ := e.surjective (s₀ ≫ d)
  change characterLattice.baseChange (algebraBaseMap k ℓ) B.S d₀ = s₀ ≫ d at hd₀
  have hd_eq : 2 • d₀ = a.val := by
    apply e.injective
    change characterLattice.baseChange (algebraBaseMap k ℓ) B.S (2 • d₀) =
      characterLattice.baseChange (algebraBaseMap k ℓ) B.S a.val
    rw [map_nsmul, hd₀, ← Preadditive.comp_nsmul, he, hc]
  have hd_ne : s₀ ≫ d ≠ 0 := by
    intro hz
    have hd₀_zero : d₀ = 0 := e.map_eq_zero_iff.mp (hd₀.trans hz)
    rw [hd₀_zero, nsmul_zero] at hd_eq
    exact (mem_relativeRoots.mp a.property).1 hd_eq.symm
  have hd_root : d₀ ∈ relativeRoots B.i := by
    rw [relativeRoots_eq_roots]
    apply (mem_roots_baseChange_iff (K := ℓ) G B.S hS B.i d₀).mp
    rw [← hs₀, hd₀]
    exact (mem_roots_comp_iff C.isMaximalSplitTorus.isSplitSubtorus.1
      (hS.baseChange (algebraBaseMap k ℓ)) s₀ C.i _).mpr
      ⟨hd_ne, d, (relativeRoots_eq_roots C.i) ▸ hd, rfl⟩
  exact ha d₀ hd_root hd_eq

omit [Field ℓ] [Algebra k ℓ] in
private theorem exists_vanishing_affineRoot_of_R1 (x : B.Apartment)
    (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (c : relativeRoots B.i) (hdouble : 2 • c.val ∉ relativeRoots B.i)
    (hhalf : ∀ d ∈ relativeRoots B.i, 2 • d ≠ c.val) :
    ∃ ψ ∈ B.affineRoots, ψ.linear = rootForm B.i c ∧ ψ x = 0 := by
  obtain ⟨ψ, hψ, hlin, hvan⟩ := (B.isSpecialPoint_iff_indivisible x).mp hx c
    ((B.mem_indivisibleRoots_iff_no_half c).mpr hhalf)
  refine ⟨ψ, ?_, hlin, hvan⟩
  rcases B.mem_or_two_smul_mem_affineRoots hψ with hψ | hψ
  · exact hψ
  · exfalso
    obtain ⟨d, hd, _⟩ := B.apartment.affineRoots_subset_extendedAffineRoots hψ
    rw [AffineMap.smul_linear, hlin] at hd
    have he : d.val = 2 • c.val := by
      apply eval_injective B.isMaximalSplitTorus.isSplitSubtorus.1
      apply LinearMap.ext
      intro w
      have hw := LinearMap.congr_fun hd.symm (Submodule.Quotient.mk w)
      simpa only [rootForm_mk, eval_eq_pair, two_smul, TensorProduct.tmul_add, map_add,
        LinearMap.smul_apply, LinearMap.add_apply] using hw
    exact hdouble (he ▸ d.property)

end RelativeDirection

section Chevalley

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) {B : IntegerValuationBuildingData v G}

private theorem isSpecialPoint_of_chevalley (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (x : B.Apartment) (hx : B.IsChevalleyPoint hv hH x) :
    B.IsSpecialPoint (B.apartmentMap x) := by
  obtain ⟨K, _, _, _, _, P, hj, hjc, rfl⟩ := hx
  exact (B.apartment.isSpecialBuildingPoint_apartmentMap_iff _).mpr
    (hAff k K G v hv hH B P hj hjc).2

section ScalarExtension

variable {ℓ : Type u} [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 500000 in
set_option linter.style.haveILetI false in
private theorem on_quasiSplitScalarExtension
    (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G)
    (Q : FiniteSeparableBuildingExtension B ℓ → Prop)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
      [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
      (P : GaloisCompatiblePinningData k K G)
      (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
      (hjc : IsClosedSubgroup P.inclusion) (C : SplitPartBuildingData hv hH P.inclusion ℓ),
      Q (quasiSplitFiniteSeparableExtension hv hH P B hj hjc C.building
        C.splitPart C.isLargest C.comp_eq)) :
    Q (quasiSplitScalarExtensions hv hH Z hG ℓ) := by
  let τ := Classical.choice (nonempty_splittingTower Z ℓ)
  letI := τ.field
  letI := τ.algebra
  letI := τ.algebraTop
  letI := τ.tower
  letI := τ.finite
  letI := τ.galois
  letI : FiniteDimensional ℓ τ.K := FiniteDimensional.right k ℓ τ.K
  letI : IsGalois ℓ τ.K := IsGalois.tower_top_of_isGalois k ℓ τ.K
  let P := Z.galoisCompatiblePinningData (K := τ.K) B.isMaximalSplitTorus.isSplitSubtorus.1
    B.isConnectedReductive rootDatumExistence τ.split
  have hrep : (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
      Z.inclusion := by
    rw [torusCentralizerFactor_comp]
    exact Z.represents
  let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
    B.isMaximalSplitTorus.isSplitSubtorus.1 (torusCentralizerFactor B.i Z.represents)
    Z.isClosedSubgroup hrep)
  exact h τ.K P Z.represents Z.isClosedSubgroup C

private theorem isSpecialPoint_extension_of_chevalley
    {K : Type u} [Field K] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
    [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
    (hTrans : QuasiSplitChevalleyTranslationStatement.{u})
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion) (C : SplitPartBuildingData hv hH P.inclusion ℓ)
    (x : B.Apartment) (hx : B.IsChevalleyPoint hv hH x) :
    C.building.IsSpecialPoint
      ((quasiSplitFiniteSeparableExtension hv hH P B hj hjc C.building
        C.splitPart C.isLargest C.comp_eq).embedding (B.apartmentMap x)) := by
  let o := B.chevalleyPoint hv hH P hj hjc
  obtain ⟨w, hw⟩ := (rootAnnihilator B.i).mkQ_surjective (x -ᵥ o)
  have hxw : x = (rootAnnihilator B.i).mkQ w +ᵥ o := by rw [hw, vsub_vadd]
  have htw : B.IsAdjointTorusTranslation hH P hj w :=
    (hTrans k K G v hv hH B P hj hjc w).mp (hxw ▸ hx)
  obtain ⟨s₀, hs₀⟩ := exists_splitPartMap hv hH B P hj C.building C.splitPart C.isLargest C.comp_eq
  have htwℓ := adjointTorusTranslation_tower hv hH B P hj hjc C.building C.splitPart
    C.isLargest C.comp_eq s₀ hs₀ w htw
  rw [hxw, quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH P B hj hjc
    C.building C.splitPart C.isLargest C.comp_eq s₀ hs₀ w]
  exact isSpecialPoint_of_chevalley _ _ hAff _
    ((hTrans ℓ K (baseChanged k ℓ G) (henselianExtensionValuation hv hH ℓ)
      (henselianExtensionValuation_surjective hv hH ℓ)
      (henselianExtensionValuation_henselian hv hH ℓ)
      C.building (P.baseChangeTower ℓ)
      (baseChangeTower_represents hv hH P B hj C.building C.splitPart C.isLargest C.comp_eq)
      (baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc) _).mpr htwℓ)

end ScalarExtension

set_option linter.style.haveILetI false in
private theorem isAbsolutelySpecial_of_chevalley
    (hTrans : QuasiSplitChevalleyTranslationStatement.{u})
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G) (x : B.Apartment)
    (hx : B.IsChevalleyPoint hv hH x) :
    B.IsAbsolutelySpecial (quasiSplitScalarExtensions hv hH Z hG) (B.apartmentMap x) := by
  intro ℓ _ _ _ _
  letI : Smooth G.X.hom := B.isConnectedReductive.smooth
  letI : LocallyOfFiniteType G.X.hom := inferInstance
  exact on_quasiSplitScalarExtension hv hH Z hG
    (fun E => E.target.IsSpecialPoint (E.embedding (B.apartmentMap x)))
    (fun _ _ _ _ _ _ _ _ _ P hj hjc C =>
      isSpecialPoint_extension_of_chevalley hv hH hTrans hAff P hj hjc C x hx)

section NecessaryLattice

variable {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "TK" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "jK" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)

set_option maxHeartbeats 800000 in
private theorem eval_integer_of_special_rationalRoot
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (a : relativeRoots B.i) (hhalf : ∀ c ∈ relativeRoots B.i, 2 • c ≠ a.val)
    (χ : characterLattice P.torus) (β : roots (T := TK) (G := baseChanged k K G) jK)
    (hβ : β.val = characterLattice.baseChange b P.torus χ)
    (ha : (CommGroupScheme.baseChange b).map s ≫ β.val =
      characterLattice.baseChange b B.S a.val)
    (w : V B.S)
    (hx : B.IsSpecialPoint
      (B.apartmentMap ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc))) :
    ∃ n : ℤ, eval B.S a.val w = n := by
  let o := B.chevalleyPoint hv hH P hj hjc
  let x := (rootAnnihilator B.i).mkQ w +ᵥ o
  have hx' := (B.apartment.isSpecialBuildingPoint_apartmentMap_iff x).mp hx
  have hdouble := nonmultipliable_of_rationalRoot B P hj hjc a χ β hβ ha
  obtain ⟨ψ, hψ, hlin, hvan⟩ := exists_vanishing_affineRoot_of_R1 B x hx' a hdouble hhalf
  obtain ⟨n, hn⟩ := ((hAff k K G v hv hH B P hj hjc).1 a hdouble hhalf β ha ψ hlin).mp hψ
  rw [henselianValueStep_rationalRoot P hv hH χ β hβ, mul_one] at hn
  change ψ o = (n : ℝ) at hn
  change ψ ((rootAnnihilator B.i).mkQ w +ᵥ o) = 0 at hvan
  rw [AffineMap.map_vadd, hlin] at hvan
  change rootForm B.i a (Submodule.Quotient.mk w) + ψ o = 0 at hvan
  rw [rootForm_mk, hn] at hvan
  exact ⟨-n, by rw [Int.cast_neg]; linarith⟩

section Tower

variable {ℓ K₀ : Type u} [Field ℓ] [Field K₀] [Algebra k ℓ] [Algebra k K₀]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [Algebra ℓ K₀] [IsScalarTower k ℓ K₀] [FiniteDimensional k K₀] [IsGalois k K₀]
  [FiniteDimensional ℓ K] [IsGalois ℓ K] [FiniteDimensional ℓ K₀] [IsGalois ℓ K₀]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Fℓ" => CommGroupScheme.baseChange (algebraBaseMap k ℓ)
local notation "Gℓ" => baseChanged k ℓ G
local notation "e" => (henselianRamificationIndex hv hH ℓ : ℝ)

set_option maxHeartbeats 1600000 in
include hj in
omit [FiniteDimensional k K] [IsGalois k K] [IsGalois ℓ K] in
private theorem eval_integer_of_special_pinnedExtension
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (P₀ : GaloisCompatiblePinningData k K₀ G)
    (hj₀ : (torusCentralizer B.i).IsRepresentedBy P₀.inclusion)
    (hjc₀ : IsClosedSubgroup P₀.inclusion)
    (C : SplitPartBuildingData hv hH P₀.inclusion ℓ)
    (a : relativeRoots B.i) (hhalf : ∀ c ∈ relativeRoots B.i, 2 • c ≠ a.val)
    (β : roots (T := TK) (G := baseChanged k K G) jK)
    (ha : (CommGroupScheme.baseChange b).map s ≫ β.val =
      characterLattice.baseChange b B.S a.val)
    (χ : characterLattice (CategoryTheory.Functor.obj Fℓ P.torus))
    (hχ : characterLattice.baseChange (algebraBaseMap ℓ K) ((Fℓ).obj P.torus) χ =
      characterTowerEquiv k ℓ K P.torus β.val)
    (w : V B.S)
    (hx : C.building.IsSpecialPoint
      ((quasiSplitFiniteSeparableExtension hv hH P₀ B hj₀ hjc₀ C.building C.splitPart
        C.isLargest C.comp_eq).embedding
        (B.apartmentMap ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P₀ hj₀ hjc₀)))) :
    ∃ n : ℤ, e * eval B.S a.val w = n := by
  let D := C.building
  let : Smooth (Gℓ).X.hom := D.isConnectedReductive.smooth
  let : LocallyOfFiniteType (Gℓ).X.hom := inferInstance
  let Pℓ := P.baseChangeTower ℓ
  let Pℓ₀ := P₀.baseChangeTower ℓ
  let hi := baseChangeTower_represents hv hH P₀ B hj₀ D C.splitPart C.isLargest C.comp_eq
  let hic := baseChangeTower_isClosedSubgroup (ℓ := ℓ) P₀ hjc₀
  let q := hj.isoOfIsRepresentedBy hj₀
  let eqT : P.torus ≅ P₀.torus := CommGroupScheme.isoOfGroupIso q
  let eqℓ := (Fℓ).mapIso eqT
  let χ₀ : characterLattice Pℓ₀.torus := characterLattice.congr eqℓ χ
  have hq : q.hom ≫ P₀.inclusion = P.inclusion := hj.isoOfIsRepresentedBy_hom_comp hj₀
  have heℓ : CommGroupScheme.groupHom eqℓ.hom ≫ Pℓ₀.inclusion = Pℓ.inclusion := by
    change (GroupScheme.baseChange (algebraBaseMap k ℓ)).map q.hom ≫
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P₀.inclusion =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion
    rw [← Functor.map_comp, hq]
  have hχβ : characterLattice.baseChange (algebraBaseMap ℓ K) Pℓ.torus χ ∈
      roots (T := (CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj Pℓ.torus)
        ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map Pℓ.inclusion) := by
    have ht := (roots_mem_of_transport_iff (torusTowerIso k ℓ K P.torus)
      (towerBaseChangeIso k ℓ K G).symm (towerBaseChangeIso_square k ℓ K P.inclusion)
      β.val).mpr β.property
    exact hχ.symm ▸ ht
  have hχ₀β := mem_roots_otherSplittingField_congr (k := ℓ) (K := K) (L := K₀)
    eqℓ Pℓ.inclusion Pℓ₀.inclusion heℓ Pℓ.isSplitTorus_baseChange
    Pℓ₀.isSplitTorus_baseChange χ hχβ
  let β₀ : roots (T := (CommGroupScheme.baseChange (algebraBaseMap ℓ K₀)).obj Pℓ₀.torus)
      (G := baseChanged ℓ K₀ Gℓ) ((GroupScheme.baseChange (algebraBaseMap ℓ K₀)).map
        Pℓ₀.inclusion) := ⟨_, hχ₀β⟩
  let t₀ : D.S ⟶ Pℓ₀.torus := Additive.ofMul (torusCentralizerFactor D.i hi)
  let c : relativeRoots D.i := ⟨t₀ ≫ χ₀, restrict_rationalRoot_mem D Pℓ₀ hi hic χ₀ β₀ rfl⟩
  obtain ⟨s₀, hs₀⟩ := exists_splitPartMap hv hH B P₀ hj₀ D C.splitPart C.isLargest C.comp_eq
  let sP₀ : B.S ⟶ P₀.torus := Additive.ofMul (torusCentralizerFactor B.i hj₀)
  have hsf : sP₀ ≫ eqT.inv = s := by
    change Additive.ofMul (torusCentralizerFactor B.i hj₀ ≫ q.inv) =
      Additive.ofMul (torusCentralizerFactor B.i hj)
    apply congrArg Additive.ofMul
    apply hj.hom_ext
    have hq' : q.inv ≫ P.inclusion = P₀.inclusion := hj₀.isoOfIsRepresentedBy_hom_comp hj
    rw [Category.assoc, hq', torusCentralizerFactor_comp, torusCentralizerFactor_comp]
  have ht := splitPartFactor_comp hv hH P₀ B hj₀ hjc₀ D C.splitPart C.isLargest C.comp_eq s₀ hs₀
  change s₀ ≫ t₀ = (Fℓ).map sP₀ at ht
  have hc : s₀ ≫ c.val = characterLattice.baseChange (algebraBaseMap k ℓ) B.S a.val := by
    calc
      s₀ ≫ c.val = (Fℓ).map s ≫ χ := by
        change s₀ ≫ t₀ ≫ ((Fℓ).map eqT.inv ≫ χ) = _
        rw [← Category.assoc s₀ t₀, ht, ← Category.assoc, ← Functor.map_comp, hsf]
      _ = _ := restrict_baseChange_eq B.isMaximalSplitTorus.isSplitSubtorus.1
        s β.val a.val χ hχ ha
  have hhalf₀ := no_half_of_splitPartMap B D s₀ hs₀ a hhalf c.val hc
  have hcβ : (CommGroupScheme.baseChange (algebraBaseMap ℓ K₀)).map t₀ ≫ β₀.val =
      characterLattice.baseChange (algebraBaseMap ℓ K₀) D.S c.val :=
    (characterLattice.baseChange_precomp (algebraBaseMap ℓ K₀) t₀ χ₀).symm
  rw [quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH P₀ B hj₀ hjc₀ D
    C.splitPart C.isLargest C.comp_eq s₀ hs₀ w] at hx
  obtain ⟨n, hn⟩ := eval_integer_of_special_rationalRoot
    (henselianExtensionValuation_surjective hv hH ℓ) (henselianExtensionValuation_henselian hv hH ℓ)
    Pℓ₀ hi hic hAff c hhalf₀ χ₀ β₀ rfl hcβ _ hx
  exact ⟨n, (eval_scaled_splitPartMap hv hH B D s₀ c.val a.val hc w).symm.trans hn⟩

end Tower

set_option maxHeartbeats 1600000 in
private theorem isRootFieldLatticeTranslation_of_isAbsolutelySpecial
    (hTrans : QuasiSplitChevalleyTranslationStatement.{u})
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u})
    (Z : TorusCentralizerTorusData B.i) (hG : IsQuasiSplit G) (w : V B.S)
    (hx : B.IsAbsolutelySpecial (quasiSplitScalarExtensions hv hH Z hG)
      (B.apartmentMap ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc))) :
    B.IsRootFieldLatticeTranslation hv hH P hj w := by
  intro a ha hhalf β hβ
  let α : relativeRoots B.i := ⟨a, ha⟩
  let ℓ := rootOrbitField k K P.inclusion β
  let o := B.chevalleyPoint hv hH P hj hjc
  let x := (rootAnnihilator B.i).mkQ w +ᵥ o
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨χ, hχ⟩ := exists_rootOrbitCharacter P hjc β
  refine (on_quasiSplitScalarExtension hv hH Z hG (ℓ := ℓ)
    (fun E => E.target.IsSpecialPoint (E.embedding (B.apartmentMap x)) →
      ∃ n : ℤ, eval B.S a w = n * henselianValueStep hv hH ℓ) ?_) (hx ℓ)
  intro K₀ _ _ _ _ _ _ _ _ P₀ hj₀ hjc₀ C hx₀
  let o₀ := B.chevalleyPoint hv hH P₀ hj₀ hjc₀
  obtain ⟨δ, hδ⟩ := (rootAnnihilator B.i).mkQ_surjective (o₀ -ᵥ o)
  have ho : (rootAnnihilator B.i).mkQ δ +ᵥ o = o₀ := by rw [hδ, vsub_vadd]
  have hpoint : (rootAnnihilator B.i).mkQ (w - δ) +ᵥ o₀ = x := by
    rw [← ho, vadd_vadd, ← map_add, sub_add_cancel]
  have hchev : B.IsChevalleyPoint hv hH o₀ := ⟨K₀, _, _, _, _, P₀, hj₀, hjc₀, rfl⟩
  have htrans := (hTrans k K G v hv hH B P hj hjc δ).mp (ho.symm ▸ hchev)
  have hlat := QuasiSplitAdjointTorusLattice.isRootFieldLatticeTranslation_of_isAdjointTorusTranslation
    B P hj hv hH δ htrans
  obtain ⟨nδ, hnδ⟩ := hlat a ha hhalf β hβ
  obtain ⟨n, hn⟩ := eval_integer_of_special_pinnedExtension hv hH P hj hAff
    P₀ hj₀ hjc₀ C α hhalf β hβ χ hχ (w - δ) (hpoint.symm ▸ hx₀)
  let step := henselianValueStep hv hH ℓ
  have hscale := (henselianRamificationIndex_spec hv hH ℓ).2
  have hn' : eval B.S a (w - δ) = (n : ℝ) * step := by
    calc
      _ = ((henselianRamificationIndex hv hH ℓ : ℝ) * eval B.S a (w - δ)) * step := by
        rw [mul_comm (henselianRamificationIndex hv hH ℓ : ℝ), mul_assoc, hscale, mul_one]
      _ = _ := congrArg (· * step) hn
  exact ⟨n + nδ, by rw [Int.cast_add, add_mul, ← hn', ← hnδ, ← map_add, sub_add_cancel]⟩

end NecessaryLattice

end Chevalley

set_option maxHeartbeats 800000 in
private theorem quasiSplitAbsolutelySpecial_of_chevalleyCriteria
    (hTrans : QuasiSplitChevalleyTranslationStatement.{u})
    (hAff : QuasiSplitChevalleyAffineRootsStatement.{u}) :
    QuasiSplitAbsolutelySpecialStatement.{u} := by
  intro k _ G _ v hv hH hG B Z
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  constructor
  · intro K _ _ _ _ P hj hjc w
    let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
    let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
    let x := (rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc
    have h₁ := isRootFieldLatticeTranslation_of_isAbsolutelySpecial hv hH P hj hjc
      hTrans hAff Z hG w
    have h₂ (hw : B.IsRootFieldLatticeTranslation hv hH P hj w) :
        B.IsChevalleyPoint hv hH x :=
      (hTrans k K G v hv hH B P hj hjc w).mpr
        (QuasiSplitAdjointTorusLattice.isAdjointTorusTranslation_of_isRootFieldLatticeTranslation
          B P hj hv hH hjc w hw)
    have h₃ := isAbsolutelySpecial_of_chevalley hv hH hTrans hAff Z hG x
    exact ⟨⟨h₁, fun hw => h₃ (h₂ hw)⟩, ⟨fun hx => h₂ (h₁ hx), h₃⟩⟩
  · obtain ⟨K, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting k Z.torus.toGrp Z.isTorus
    let P := Z.galoisCompatiblePinningData (K := K) B.isMaximalSplitTorus.isSplitSubtorus.1
      B.isConnectedReductive rootDatumExistence hs
    let o := B.chevalleyPoint hv hH P Z.represents Z.isClosedSubgroup
    exact ⟨B.apartmentMap o, isAbsolutelySpecial_of_chevalley hv hH hTrans hAff Z hG o
      ⟨K, _, _, _, _, P, Z.represents, Z.isClosedSubgroup, rfl⟩⟩

/-- KP Proposition 7.11.4, conditions (1), (2) and (4), with existence: for `x = o + w` with `o`
the unadjusted Chevalley point of a Galois-compatible pinning, `x` is absolutely special exactly
when `a(w) ∈ v_a ℤ` for every nondivisible relative root `a`, exactly when `x` is a Chevalley
point, and absolutely special points exist. -/
theorem quasiSplitAbsolutelySpecial : QuasiSplitAbsolutelySpecialStatement.{u} :=
  quasiSplitAbsolutelySpecial_of_chevalleyCriteria quasiSplitChevalleyTranslation
    quasiSplitChevalleyAffineRoots

end Langlands.Geometry.Building
