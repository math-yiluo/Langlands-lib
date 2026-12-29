import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.BaseChange.PadicCanonicalDataEquality
import Langlands.ClassFieldTheory.Local.Artin.PadicComparison
import Langlands.ClassFieldTheory.Local.FiniteArtinNorm
import Langlands.ClassFieldTheory.Local.NormSubgroupsSeparatePointsProof
import Langlands.LocalFactor.CommonClosureSurjectivity
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.PadicTowerModuleTopology
import Langlands.LocalField.SuppliedPadicExtension

/-! # Geometric reciprocity on the actual nonarchimedean Weil subgroups -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TorusLLC

open LocalClassField Weil.Local ClassFieldTheory.Local ClassFieldTheory.Local.Artin

namespace NonarchReciprocity

/-- The finite geometric symbols inside any algebraically closed overfield separate units. -/
theorem eq_of_symbols (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (a b : Kˣ)
    (h : ∀ (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L],
      geometricFiniteArtin K L a = geometricFiniteArtin K L b) : a = b := by
  by_contra hne
  have hsep : ∃ D : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K D ∧ IsAbelianGalois K D ∧
        a / b ∉ (Units.map (Algebra.norm K (S := D))).range :=
    normSubgroupsSeparatePoints _ (CharZeroLocalField.padicField K) (a / b) (div_ne_one.mpr hne)
  obtain ⟨D, hD, hAb, hnot⟩ := hsep
  let j : D →ₐ[K] Ω := IsAlgClosed.lift
  let L := j.fieldRange
  let : FiniteDimensional K L := Module.Finite.equiv j.equivFieldRange.toLinearEquiv
  let : IsAbelianGalois K L := IsAbelianGalois.of_algHom j.equivFieldRange.symm.toAlgHom
  let : Algebra D L := j.equivFieldRange.toAlgHom.toRingHom.toAlgebra
  let : IsScalarTower K D L := IsScalarTower.of_algHom j.equivFieldRange.toAlgHom
  apply hnot
  change a / b ∈ normSubgroup K D
  rw [← geometricFiniteArtin_ker]
  change geometricFiniteArtin K D (a / b) = 1
  rw [← restrictNormalHom_geometricFiniteArtin K D L, map_div, h L, div_self', map_one]

variable {p : ℕ} [Fact p.Prime]

/-- For a finite abelian field embedded in the closure, the standalone Weil map
has the geometric finite symbol in any supplied topological data. -/
theorem standalone (K : PadicField.{0} p) (T : K.TopologicalData)
    (L : Type) [Field L] [Algebra K.Carrier L] [FiniteDimensional K.Carrier L]
    [IsAbelianGalois K.Carrier L] (w : localWeilGroup K)
    (j : L →ₐ[K.Carrier] AlgebraicClosure K.Carrier) (x : L) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    j (geometricFiniteArtin K.Carrier L
        (LocalFactor.RankOne.reciprocityUnits K (canonicalStandaloneReciprocity K) w) x) =
      AlgEquiv.toAlgHom (localProjection K w) (j x) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : Algebra L (AlgebraicClosure K.Carrier) := j.toRingHom.toAlgebra
  let : IsScalarTower K.Carrier L (AlgebraicClosure K.Carrier) := IsScalarTower.of_algHom j
  have hh := FiniteQuotientTransport.closureFiniteRestriction_reciprocityUnits K L _
    (canonicalStandaloneReciprocity_geometric K) w
  rw [FiniteArtinSymbol.abelianizedArtinSymbol_eq_of_comm] at hh
  have he : AlgEquiv.restrictNormalHom L (localProjection K w) = geometricFiniteArtin K.Carrier L
      (LocalFactor.RankOne.reciprocityUnits K (canonicalStandaloneReciprocity K) w) := by
    refine Eq.trans ?_ (geometricSymbol_eq_geometricFiniteArtin K T L _)
    exact congrArg (Abelianization.lift (MonoidHom.id Gal(L/K.Carrier))) hh
  rw [← he]
  exact AlgEquiv.restrictNormal_commutes (localProjection K w) L x

end NonarchReciprocity

set_option maxHeartbeats 1200000 in
/-- The geometric Artin condition determines every component pointwise. -/
theorem IsGeometricReciprocity.unique {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {r s : Reciprocity (nonarchProjection F)} (hr : IsGeometricReciprocity F r)
    (hs : IsGeometricReciprocity F s) : r = s := by
  funext E hE
  apply MonoidHom.ext
  intro w
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.isLocalField F E
  apply NonarchReciprocity.eq_of_symbols E (AlgebraicClosure F)
  intro L _ _
  exact (hr E L w).symm.trans (hs E L w)

variable {p : ℕ} [Fact p.Prime]

section Padic

variable (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

open LocalClassField.CommonClosure LocalField.FiniteExtension

private theorem canonical_topology (E : FiniteIntermediateExtension F.Carrier) :
    (canonicalData F E).topology = moduleTopology F.Carrier E.field := by
  let : Algebra (Padic p) E.field := (E.asPadicField (p := p)).algebra
  let : IsScalarTower (Padic p) F.Carrier E.field := IsScalarTower.of_algebraMap_eq' rfl
  let : TopologicalSpace E.field := (canonicalData F E).topology
  have : IsModuleTopology F.Carrier E.field :=
    PadicField.padicTowerModuleTopology p F (E.asPadicField (p := p))
  exact eq_moduleTopology F.Carrier E.field

/-- The constructed common-closure family on the Weil subgroups of the actual
projection. The component is the quotient map followed by the corresponding
common-closure isomorphism. -/
def padicReciprocity : Reciprocity (nonarchProjection F.Carrier) := fun E hE =>
  letI := (canonicalData F ⟨E, hE⟩).topology
  (LocalFactor.CommonClosure.reciprocityUnits F (constructedReciprocityFamily F)
    ⟨E, hE⟩).toMonoidHom

theorem padicReciprocity_apply (E : FiniteIntermediateExtension F.Carrier)
    (w : weilSubgroup (nonarchProjection F.Carrier) E.field) :
    padicReciprocity F E.field w = LocalFactor.CommonClosure.reciprocityUnits F
      (constructedReciprocityFamily F) E w := rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2500 in
/-- Transport the geometric symbol along the isomorphism between the algebraic
closure of the intermediate field and the prescribed common closure. -/
private theorem padicReciprocity_geometric_at (E : FiniteIntermediateExtension F.Carrier) :
    IsGeometricReciprocityAt F.Carrier E.field (padicReciprocity F E.field) := by
  let := LocalField.FiniteExtension.valuativeRel F.Carrier E.field
  let := normedField F.Carrier E.field
  let := isLocalField F.Carrier E.field
  let K := E.asPadicField (p := p)
  let : Algebra (Padic p) E.field := K.algebra
  let : IsScalarTower (Padic p) F.Carrier E.field := IsScalarTower.of_algebraMap_eq' rfl
  have hc : Continuous (algebraMap F.Carrier E.field) := by
    let := LocalGalois.localNormedField F.Carrier
    let := LocalField.FiniteExtension.normedAlgebra F.Carrier E.field
    exact continuous_algebraMap _ _
  let T : K.TopologicalData :=
    LocalField.suppliedPadicExtension F.canonicalTopologicalData E.field hc
  intro L _ _ w
  let v := (intermediateWeilEquiv F E).symm w
  let θ := intermediateClosureEquiv F E
  let f := θ.symm.toAlgHom.comp L.val
  let σ := E.field.fixingSubgroupEquiv ⟨nonarchProjection F.Carrier w, w.2⟩
  apply AlgEquiv.ext
  intro x
  apply L.val.injective
  refine (AlgEquiv.restrictNormal_commutes σ L x).trans ?_
  change AlgEquiv.toAlgHom (localProjection F w.1) (L.val x) = _
  rw [← intermediateWeilEquiv_symm_projection F E w, intermediateGaloisMap_apply]
  apply θ.symm.injective
  refine (θ.symm_apply_apply _).trans ?_
  exact (NonarchReciprocity.standalone K T L v f x).symm

/-- On the canonical p-adic realization, the constructed family has the
geometric normalization on every intermediate field. -/
theorem isGeometricReciprocity_padic :
    IsGeometricReciprocity F.Carrier (padicReciprocity F) :=
  fun E hE => padicReciprocity_geometric_at F ⟨E, hE⟩

/-- Each component realizes the closed-commutator quotient with the specified
module topology on the field. -/
theorem isWeilReciprocity_padic :
    IsWeilReciprocity (nonarchProjection F.Carrier) (padicReciprocity F) := by
  intro E hE
  let B : FiniteIntermediateExtension F.Carrier := ⟨E, hE⟩
  let e := constructedReciprocityFamily F
  let := (canonicalData F B).topology
  refine ⟨?_, LocalFactor.CommonClosure.reciprocityUnits_surjective F e B, ?_⟩
  · rw [← canonical_topology F B]
    exact (LocalFactor.CommonClosure.reciprocityUnits F e B).continuous
  · ext w
    change e B (abelianizationProjection _ w) = 1 ↔ _
    rw [map_eq_one_iff (e B) (e B).injective]
    exact QuotientGroup.eq_one_iff
      (N := (commutator (weilSubgroup (nonarchProjection F.Carrier) E)).topologicalClosure) w

end Padic

/-- Transfer the result to any supplied topological realization of the same
p-adic field. -/
private theorem padic_exists (F : PadicField.{0} p) (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∃ r : Reciprocity (nonarchProjection F.Carrier), IsGeometricReciprocity F.Carrier r ∧
      IsWeilReciprocity (nonarchProjection F.Carrier) r := by
  rw [T.eq_of_same_padicField F.canonicalTopologicalData]
  exact ⟨padicReciprocity F, isGeometricReciprocity_padic F, isWeilReciprocity_padic F⟩

/-- Local reciprocity for the actual nonarchimedean Weil projection and all
finite subextensions, in the geometric normalization. -/
theorem nonarchReciprocity : NonarchReciprocityStatement := by
  intro F _ _ _ _ _
  have hex : ∃ r : Reciprocity (nonarchProjection F), IsGeometricReciprocity F r ∧
      IsWeilReciprocity (nonarchProjection F) r :=
    padic_exists (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F)
  obtain ⟨r, hr, hw⟩ := hex
  refine ⟨⟨r, hr, fun s hs => hs.unique hr⟩, ?_⟩
  intro s hs
  rw [hs.unique hr]
  exact hw

end Langlands.Endoscopy.TorusLLC
