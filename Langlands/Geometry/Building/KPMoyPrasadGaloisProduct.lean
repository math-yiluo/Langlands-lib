import Langlands.Geometry.Building.KPMoyPrasadGaloisTransport
import Langlands.Geometry.Building.KPMoyPrasadTorusGalois
import Langlands.Geometry.Building.KPMoyPrasadMatchedProduct
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGaloisInvariance

/-! # Coefficient equivariance of the product comparison from its factors

Coefficient conjugation by `σ ∈ Aut(K/F)` preserves the depth groups and the depth Lie
lattices at every lifted apartment point. The product comparison is therefore
`σ`-equivariant as soon as compatible representatives exist on the torus image and on
every indivisible root block. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The value of a product comparison on the image of a torus point, from a representative
of the weakly induced torus comparison. -/
theorem IsMoyPrasadProductHom.torus_value {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {hT : IsTorus B.centralizer.Z} {x : B.Apartment}
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (g : B.minimalCongruentMoyPrasad hT x r) (z : B.minimalCongruentTorusFiltration hT r)
    (hzg : (g : rationalPoints H) = rationalPoints.map B.centralizer.j z)
    (A : (minimalCongruentLie F (B.centralizerTorus hT) hT r).toAddSubgroup)
    (hA : moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak z =
      Multiplicative.ofAdd (QuotientAddGroup.mk A)) :
    φ g = Multiplicative.ofAdd (QuotientAddGroup.mk
      (⟨GenericLie.map (fixedFieldIntegers F) B.centralizer.j A.val,
        B.minimalCongruentTorusLie_le_moyPrasadDepthLie hT x r ⟨A.val, A.2, rfl⟩⟩ :
        (B.moyPrasadDepthLie hT x r).toAddSubgroup)) :=
  hφ.1 z g hzg A _ rfl hA

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (L : t.ApartmentLift)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Coefficient conjugation maps `G(K)ᵐᶜ_{e x, r}` into itself. -/
theorem rationalConjugate_mem_minimalCongruentMoyPrasad (σ : K ≃ₐ[F] K) (x : P.Apartment)
    (r : ℝ≥0) {g : rationalPoints (baseChanged F K G)}
    (hg : g ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r) :
    rationalConjugate F K G σ g ∈
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r :=
  L.map_rationalConjugate_minimalCongruentMoyPrasad_le σ x r ⟨g, hg, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- On the torus image, a product comparison and its coefficient conjugate have
representatives related by the coefficient action on the Lie algebra. -/
theorem galois_torus_representatives (hGal : WeaklyInducedMoyPrasadGaloisStatement.{u})
    (x : P.Apartment) {r s : ℝ≥0}
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus)}
    {φ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    (hφ : L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φ)
    (σ : K ≃ₐ[F] K)
    (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
    (hg : (g : rationalPoints (baseChanged F K G)) ∈
      (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus r).map
        (rationalPoints.map L.buildingData.centralizer.j)) :
    ∃ (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
      (Y : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup),
      Y.val = genericLieGaloisConjugate G σ X.val ∧
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
      φ ⟨rationalConjugate F K G σ g,
        L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk Y) := by
  -- An `F`-model of the centralizer of the special torus.
  have hTK : IsAffineHom t.upstairsTorus.X.hom :=
    t.isMaximalSplitTorus.isSplitSubtorus.1.isAffineHom
  have hTt : IsAffineHom t.T.X.hom := by
    obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc F (inertiaFixedField F)
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := t.T.X.hom) (g := algebraBaseMap F (inertiaFixedField F)) ⟨⟨h1, h2⟩, h3⟩ hTK
  obtain ⟨Z, j, hj, hjc⟩ := fieldCentralizerRepresentability F t.T G hTt t.iT
  have hcl : IsClosedSubgroup
      ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j) :=
    hjc.baseChange _
  have hrep : (torusCentralizer t.upstairsInclusion).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j) := by
    rw [torusCentralizer_baseChange]
    exact hj.baseChange _
  set jK := (GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j with hjK
  let q := L.centralizer.isRepresentedBy.isoOfIsRepresentedBy hrep
  have hq : q.hom ≫ jK = L.centralizer.j :=
    L.centralizer.isRepresentedBy.isoOfIsRepresentedBy_hom_comp hrep
  have hZK : IsTorus ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).obj Z) :=
    IsTorus.of_iso q.symm L.centralizer_isTorus
  have hZ : IsTorus Z := IsTorus.of_baseChange hZK
  let Zc : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := Z, comm := hZ.isCommMonObj }
  have : IsAffine (torusUnramifiedBaseChange F Zc).X.left := by
    have : IsAffine (baseChanged F (UnramifiedClosure F) G).X.left :=
      isAffine_of_isAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom
    have : IsClosedImmersion jK.hom.hom.left := hcl
    exact isAffine_of_isAffineHom jK.hom.hom.left
  have hZaff : IsAffine Z.X.left := by
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    have : IsClosedImmersion j.hom.hom.left := hjc
    exact isAffine_of_isAffineHom j.hom.hom.left
  have : IsAffine Zc.X.left := hZaff
  -- The torus factor and its representative.
  have hq' : q.hom ≫ jK = L.buildingData.centralizer.j := hq
  obtain ⟨z, hz, hzg⟩ := Subgroup.mem_map.mp hg
  let z₁ : minimalCongruentPoints F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      L.centralizer_isTorus r := ⟨z, hz⟩
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd
    (moyPrasadWeaklyInducedTorusHom F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      L.centralizer_isTorus hr hrs hs hWeak z₁))
  have hA₁ : moyPrasadWeaklyInducedTorusHom F
      (L.buildingData.centralizerTorus L.centralizer_isTorus) L.centralizer_isTorus hr hrs hs
      hWeak z₁ = Multiplicative.ofAdd (QuotientAddGroup.mk A) := hA.symm
  let A' : minimalCongruentLie F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      L.centralizer_isTorus r := ⟨A.val, A.2⟩
  have hA₁' : minimalCongruentMoyPrasadOfWeaklyInduced F
      (L.buildingData.centralizerTorus L.centralizer_isTorus) L.centralizer_isTorus r s hr hrs hs
      hWeak (QuotientGroup.mk z₁) = Multiplicative.ofAdd (Submodule.Quotient.mk A') := hA₁
  refine (minimalCongruentMoyPrasadOfWeaklyInduced_torusConjugate
    (T := L.buildingData.centralizerTorus L.centralizer_isTorus) (S := Zc) hZ q hGal
    hWeak hr hrs hs σ z₁ A' hA₁').elim fun hA₂m hc => ?_
  let z₂ : minimalCongruentPoints F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      L.centralizer_isTorus r :=
    ⟨_, torusConjugate_mem (T := L.buildingData.centralizerTorus L.centralizer_isTorus)
      (S := Zc) hZ q σ z₁.2⟩
  let A₂ : (minimalCongruentLie F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      L.centralizer_isTorus r).toAddSubgroup := ⟨_, hA₂m⟩
  have hA₂ : moyPrasadWeaklyInducedTorusHom F
      (L.buildingData.centralizerTorus L.centralizer_isTorus) L.centralizer_isTorus hr hrs hs
      hWeak z₂ = Multiplicative.ofAdd (QuotientAddGroup.mk A₂) := hc
  -- The conjugated point is the image of the transported torus point.
  have hinv : rationalPoints.map q.hom (rationalPoints.map q.inv
      (rationalConjugate F K Z σ (rationalPoints.map q.hom z))) =
      rationalConjugate F K Z σ (rationalPoints.map q.hom z) := by
    change ((rationalConjugate F K Z σ (rationalPoints.map q.hom z)) ≫ q.inv.hom.hom) ≫
      q.hom.hom.hom = _
    simp only [Category.assoc, ← Grp.comp_hom_hom, q.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]
  have hjz : rationalPoints.map L.buildingData.centralizer.j z₂.val =
      rationalConjugate F K G σ g := by
    calc rationalPoints.map L.buildingData.centralizer.j z₂.val
        = rationalPoints.map jK (rationalPoints.map q.hom z₂.val) := by
          rw [← hq', rationalPoints.map_comp_apply]
      _ = rationalPoints.map jK (rationalConjugate F K Z σ (rationalPoints.map q.hom z)) :=
          congrArg (rationalPoints.map jK) hinv
      _ = rationalConjugate F K G σ (rationalPoints.map jK (rationalPoints.map q.hom z)) :=
          (rationalConjugate_naturality F K j σ _).symm
      _ = rationalConjugate F K G σ g := by
          rw [← rationalPoints.map_comp_apply, hq', hzg]
  -- The Lie representatives.
  have : IsAffine L.buildingData.centralizer.Z.X.left :=
    MaximalUnramified.BuildingData.centralizerTorus_isAffine L.buildingData L.centralizer_isTorus
  have : IsAffineHom L.buildingData.centralizer.Z.X.hom := isAffineHom_of_isAffine _
  have hlie : GenericLie.map O L.buildingData.centralizer.j A₂.val =
      genericLieGaloisConjugate G σ (GenericLie.map O L.buildingData.centralizer.j A.val) := by
    change GenericLie.map O L.buildingData.centralizer.j (GenericLie.map O q.inv
      (genericLieGaloisConjugate Z σ (GenericLie.map O q.hom A.val))) = _
    rw [← hq', GenericLie.map_comp, GenericLie.map_comp, ← GenericLie.map_comp O q.inv q.hom,
      q.inv_hom_id, GenericLie.map_id]
    have hnat := genericLie_map_baseChange_galoisConjugate j σ (GenericLie.map O q.hom A.val)
    with_reducible exact hnat
  let X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup :=
    ⟨GenericLie.map O L.buildingData.centralizer.j A.val,
      L.buildingData.minimalCongruentTorusLie_le_moyPrasadDepthLie
        L.centralizer_isTorus (L.e x) r ⟨A.val, A.2, rfl⟩⟩
  let Y : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup :=
    ⟨GenericLie.map O L.buildingData.centralizer.j A₂.val,
      L.buildingData.minimalCongruentTorusLie_le_moyPrasadDepthLie
        L.centralizer_isTorus (L.e x) r ⟨A₂.val, A₂.2, rfl⟩⟩
  have h₁ : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
    hφ.torus_value g z₁ hzg.symm A hA₁
  have h₂ : φ ⟨rationalConjugate F K G σ g,
      L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) :=
    hφ.torus_value _ z₂ hjz.symm A₂ hA₂
  exact ⟨X, Y, hlie, h₁, h₂⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
/-- Coefficient equivariance of a comparison on the depth group follows from compatible
representatives on the torus image and on the indivisible root blocks. -/
theorem moyPrasadGalois_of_representatives (x : P.Apartment) {r s : ℝ≥0}
    (φ : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s)
    (σ : K ≃ₐ[F] K)
    (htorus : ∀ (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r),
      (g : rationalPoints (baseChanged F K G)) ∈
        (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus r).map
          (rationalPoints.map L.buildingData.centralizer.j) →
      ∃ (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
        (Y : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup),
        Y.val = genericLieGaloisConjugate G σ X.val ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
        φ ⟨rationalConjugate F K G σ g,
          L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ =
          Multiplicative.ofAdd (QuotientAddGroup.mk Y))
    (hroot : ∀ (a : L.buildingData.IndivisibleRoot)
      (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r),
      (g : rationalPoints (baseChanged F K G)) ∈ L.buildingData.rootBlockSubgroup (L.e x) r a.1 →
      ∃ (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
        (Y : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup),
        Y.val = genericLieGaloisConjugate G σ X.val ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) ∧
        φ ⟨rationalConjugate F K G σ g,
          L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r g.2⟩ =
          Multiplicative.ofAdd (QuotientAddGroup.mk Y))
    (g : L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
    (X : (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
    (hgX : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
    ∃ (hg : rationalConjugate F K G σ g ∈
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
      (hX : genericLieGaloisConjugate G σ X ∈
        L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r),
      φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  have hJ (g) (hg : g ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus
      (L.e x) r) :
      (rationalConjugate F K G σ).toMonoidHom g ∈
        L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r :=
    L.rationalConjugate_mem_minimalCongruentMoyPrasad σ x r hg
  have hL : ∀ v ∈ ({r, s} : Set ℝ≥0),
      ∀ Z ∈ L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v,
        genericLieGaloisMap G σ Z ∈
          L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v :=
    fun v _ Z hZ => L.genericLieGaloisConjugate_mem_moyPrasadDepthLie x v σ hZ
  have hcomm := MaximalUnramified.BuildingData.commutes_of_product_representatives
    (φ := φ) (φ' := φ) hJ hL htorus hroot
  have hX : genericLieGaloisConjugate G σ X.val ∈
      L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r :=
    L.genericLieGaloisConjugate_mem_moyPrasadDepthLie x r σ X.2
  exact ⟨hJ g g.2, hX, hcomm g ⟨_, hJ g g.2⟩ rfl X ⟨_, hX⟩ rfl hgX⟩

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
