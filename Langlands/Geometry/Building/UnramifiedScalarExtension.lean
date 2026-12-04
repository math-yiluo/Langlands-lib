import Langlands.Geometry.Building.ScalarExtensionTower
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.Geometry.Building.KPLocalCoordinateCharacterCongruence

/-! # Scalar extension through the unramified fixed buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

private instance scalarChangeAffine {k U : Type u} [Field k] [Field U] [Algebra k U]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k U G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k U))
  infer_instance

/-- The fixed-image and rational-point assertions of unramified descent for the
chosen two reduced buildings. The action is semilinear for coefficient conjugation. -/
structure UnramifiedBuildingFixedLocus {k U : Type u} [Field k] [Field U] [Algebra k U]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} {vU : Valuation U (WithZero (Multiplicative ℤ))}
    (B : IntegerValuationBuildingData v G) (C : IntegerValuationBuildingData vU (baseChanged k U G)) where
  action : (U ≃ₐ[k] U) →* Equiv.Perm C.ReducedBuilding
  action_smul : ∀ (σ : U ≃ₐ[k] U) (g : rationalPoints (baseChanged k U G)) (x : C.ReducedBuilding),
    action σ (g • x) = rationalConjugate k U G σ g • action σ x
  embedding : B.ReducedBuilding ↪ C.ReducedBuilding
  equivariant : ∀ (g : rationalPoints G) (x : B.ReducedBuilding),
    embedding (g • x) = rationalExtend k U G g • embedding x
  range_fixed : Set.range embedding = {x | ∀ σ, action σ x = x}

section PointExtension

variable {k ℓ K L : Type u} [Field k] [Field ℓ] [Field K] [Field L]
  [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ L] [Algebra K L]
  [IsScalarTower k ℓ L] [IsScalarTower k K L]

/-- The point map over `K → L`, presented on the iterated pullback over `ℓ`. -/
def unramifiedScalarPointExtension (G : GroupScheme (Spec (CommRingCat.of k))) :
    rationalPoints (baseChanged k K G) →* rationalPoints (baseChanged ℓ L (baseChanged k ℓ G)) :=
  (rationalPoints.map (towerBaseChangeIso k ℓ L G).inv).comp (fieldEmbeddingSectionHom k K L G)

/-- On extensions of rational points of `G` the point map is successive extension
through `ℓ`. -/
theorem unramifiedScalarPointExtension_rationalExtend
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (g : rationalPoints G) :
    unramifiedScalarPointExtension (ℓ := ℓ) (L := L) G (rationalExtend k K G g) =
      rationalExtend ℓ L (baseChanged k ℓ G) (rationalExtend k ℓ G g) := by
  rw [unramifiedScalarPointExtension, MonoidHom.comp_apply,
    fieldEmbeddingSectionHom_rationalExtend, towerBaseChangeIso_inv_rationalExtend]

end PointExtension

section Descend

variable {k ℓ K L : Type u} [Field k] [Field ℓ] [Field K] [Field L]
  [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ L] [Algebra K L]
  [IsScalarTower k ℓ L] [IsScalarTower k K L] [Normal k K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)

local notation "Gℓ" => baseChanged k ℓ G
local notation "G_K" => baseChanged k K G
local notation "Gℓ_L" => baseChanged ℓ L Gℓ
local notation "vℓ" => henselianExtensionValuation hv hH ℓ
local notation "e" => henselianRamificationIndex hv hH ℓ

variable (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  {vK : Valuation K (WithZero (Multiplicative ℤ))} {vL : Valuation L (WithZero (Multiplicative ℤ))}
  (BK : IntegerValuationBuildingData vK (baseChanged k K G))
  (CL : IntegerValuationBuildingData vL (baseChanged ℓ L (baseChanged k ℓ G)))
  (dK : UnramifiedBuildingFixedLocus B BK) (dL : UnramifiedBuildingFixedLocus C CL)
  (U : BK.ReducedBuilding ↪ CL.ReducedBuilding)

variable (hU : ∀ (g : rationalPoints (baseChanged k K G)) (x : BK.ReducedBuilding),
    U (g • x) = unramifiedScalarPointExtension (ℓ := ℓ) (L := L) G g • U x)
  (hσ : ∀ (σ : L ≃ₐ[ℓ] L) (x : BK.ReducedBuilding),
    dL.action σ (U x) = U (dK.action ((σ.restrictScalars k).restrictNormal K) x))

include hσ in
private theorem unramifiedScalarExtension_range :
    Set.range (dK.embedding.trans U) ⊆ Set.range dL.embedding := by
  rintro _ ⟨x, rfl⟩
  rw [dL.range_fixed]
  intro σ
  change dL.action σ (U (dK.embedding x)) = U (dK.embedding x)
  rw [hσ]
  have hx : dK.embedding x ∈ {y | ∀ σ, dK.action σ y = y} := by
    rw [← dK.range_fixed]
    exact Set.mem_range_self x
  exact congrArg U (hx ((σ.restrictScalars k).restrictNormal K))

/-- Descend the upper scalar extension through the fixed images over the two
maximal unramified fields. The upper map intertwines coefficient restriction. -/
def scalarExtensionOfUnramifiedDescent : FiniteSeparableBuildingExtension B ℓ where
  valuation := vℓ
  valuation_surjective := henselianExtensionValuation_surjective hv hH ℓ
  ramificationIndex := e
  ramificationIndex_pos := (henselianRamificationIndex_spec hv hH ℓ).1
  valuation_base := henselianExtensionValuation_algebraMap hv hH ℓ
  target := C
  embedding := embeddingThroughRange (dK.embedding.trans U) dL.embedding
    (unramifiedScalarExtension_range hv hH B C BK CL dK dL U hσ)
  equivariant g x := by
    apply dL.embedding.injective
    rw [embeddingThroughRange_comp, dL.equivariant, embeddingThroughRange_comp]
    change U (dK.embedding (g • x)) = rationalExtend ℓ L Gℓ (rationalExtend k ℓ G g) • U (dK.embedding x)
    rw [dK.equivariant, hU, unramifiedScalarPointExtension_rationalExtend]

local notation "θ" => scalarExtensionOfUnramifiedDescent hv hH B C BK CL dK dL U hU hσ

/-- The descended extension commutes with the embeddings into the upper fields. -/
@[simp]
theorem scalarExtensionOfUnramifiedDescent_comp (x : B.ReducedBuilding) :
    dL.embedding ((θ).embedding x) = U (dK.embedding x) :=
  embeddingThroughRange_comp _ _ (unramifiedScalarExtension_range hv hH B C BK CL dK dL U hσ) x

/-- Any direct map compatible with the unramified square is the descended map. -/
theorem eq_scalarExtensionOfUnramifiedDescent (f : B.ReducedBuilding → C.ReducedBuilding)
    (hf : ∀ x, dL.embedding (f x) = U (dK.embedding x)) : f = (θ).embedding := by
  funext x
  apply dL.embedding.injective
  rw [hf, scalarExtensionOfUnramifiedDescent_comp]

end Descend

section LocalField

set_option maxHeartbeats 800000 in
/-- The completion certificate supplies the fixed-image embedding used by the
scalar extension square over a nonarchimedean local field. -/
theorem exists_unramifiedBuildingFixedLocus_of_localField
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) :
    ∃ (B : IntegerValuationBuildingData (FML.normalizedMultiplicativeValuation F) G)
      (C : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G)),
        Nonempty (UnramifiedBuildingFixedLocus B C) := by
  obtain ⟨A, -, hd⟩ := bruhatTitsCompletionCertificate.{u}
  let D := A.datum F G hG
  have h := hd F G hG
  change D.SatisfiesUnramifiedDescent at h
  obtain ⟨T, iT, f, ht, hGK, AK, Z, h6, hA, ed, he, hequiv, hrange, -, -⟩ := h
  have : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus ht.2.2.2
  let C := UnramifiedBuildingDescent.buildingData iT hGK ht.2.2.2 AK Z h6
  let Γ := UnramifiedBuildingDescent.semilinearData iT hGK ht.2.2.2 Z h6 hA
  let B := IntegerValuationBuildingData.ofLocal D.base.toValuationBuildingData
  let eB := IntegerValuationBuildingData.ofLocalBuildingEquiv D.base.toValuationBuildingData
  refine ⟨B, C, ⟨⟨Γ.action, Γ.action_smul, eB.symm.toEmbedding.trans ⟨ed, he⟩, ?_, ?_⟩⟩⟩
  · intro g x
    change ed (eB.symm (g • x)) = rationalExtend F (inertiaFixedField F) G g • ed (eB.symm x)
    have heB : eB.symm (g • x) = g • eB.symm x := by
      apply eB.injective
      rw [Equiv.apply_symm_apply, IntegerValuationBuildingData.ofLocalBuildingEquiv_smul,
        Equiv.apply_symm_apply]
    rw [heB, hequiv]
  · change Set.range (ed ∘ eB.symm) = _
    rw [Set.range_comp, eB.symm.surjective.range_eq, Set.image_univ]
    exact hrange

end LocalField
end Langlands.Geometry.Building
