import Langlands.Endoscopy.Weighted.DiagramConjugateTorus.Tower
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetConjugation
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.Descent.RelativeQuasiSplitDatum
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.GroupScheme.NormalQuotientReductiveGluing
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.Geometry.Building.Kottwitz.TorusNormNaturality
import Langlands.Geometry.Building.TameDescent.TowerAction

/-! # Reductivity of the closed model of the conjugate torus

A closed integral model `P` of a subgroup `s` of `G` is reductive when, over the maximal
unramified extension and after conjugation by an unramified integral point, `s` becomes
isomorphic to a subgroup `t` with a reductive closed model `Q` (`isReductive_of_conj`).
The isomorphism extends to the unramified base changes of `P` and `Q` by
`exists_hom_of_isClosedImmersion'`, and reductivity descends along `𝒪_F → 𝒪_{F^nr}`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramConjugateTorus

open GroupScheme LocalGalois.Separable GaloisPointComparison

set_option backward.isDefEq.respectTransparency false

universe u

section Closure

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Transport a model morphism along an equality of generic morphisms. -/
def homOfEq {G H : GroupScheme (Spec (CommRingCat.of K))} {M : IntegralModel R K G}
    {N : IntegralModel R K H} {f f' : G ⟶ H} (φ : M.Hom N f) (h : f = f') : M.Hom N f' :=
  ⟨φ.hom, h ▸ φ.generic_comm⟩

/-- A model morphism extending `t ≫ j` factors through a closed model morphism extending `j`.
This is `CentralizerModelReduction.exists_hom_of_isClosedImmersion` over an arbitrary domain
`R` with fraction field `K`, with the same proof. -/
theorem exists_hom_of_isClosedImmersion' {G H T : GroupScheme (Spec (CommRingCat.of K))}
    {C : IntegralModel R K H} {M : IntegralModel R K T}
    {N : IntegralModel R K G} {j : H ⟶ G} (c : C.Hom N j)
    [IsClosedImmersion c.hom.hom.hom.left] (t : T ⟶ H) (φ : M.Hom N (t ≫ j)) :
    Nonempty (M.Hom C t) := by
  let b := Spec.algebraMap R K
  have : IsSchemeTheoreticallyDominant b := isSchemeTheoreticallyDominant_specAlgebraMap R K
  let p := baseChangePointsEquiv b M.group T.X M.genericIso.inv.hom.hom
  let h := baseChangePointsEquiv b C.group T.X (t.hom.hom ≫ C.genericIso.inv.hom.hom)
  have : IsIso M.genericIso.inv.hom.hom.left :=
    (Over.forget _).map_isIso ((Grp.forget _).map M.genericIso.inv)
  have : IsSchemeTheoreticallyDominant p.left := by
    rw [baseChangePointsEquiv_left]
    infer_instance
  have he : p ≫ φ.hom.hom.hom = h ≫ c.hom.hom.hom := by
    rw [← baseChangePointsEquiv_comp, ← baseChangePointsEquiv_comp, ← Grp.comp_hom_hom,
      Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, φ.genericIso_inv_comp,
      c.genericIso_inv_comp, Category.assoc]
  obtain ⟨a, ha⟩ := exists_over_factor_of_schematic_precomp c.hom.hom.hom p φ.hom.hom.hom h he
  have : Mono c.hom.hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (a ≫ c.hom.hom.hom) := by
    rw [ha]
    infer_instance
  have : IsMonHom a :=
    IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono a c.hom.hom.hom
  let ψhom : M.group ⟶ C.group := Grp.homMk a
  have hψc : ψhom ≫ c.hom = φ.hom := by
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom]
    exact ha
  have hmono : Mono ((GroupScheme.baseChange b).map c.hom).hom.hom := by
    change Mono ((Over.pullback b).map c.hom.hom.hom)
    infer_instance
  have hbc : (GroupScheme.baseChange b).map ψhom = M.genericIso.hom ≫ t ≫ C.genericIso.inv := by
    apply Grp.hom_ext
    apply (cancel_mono ((GroupScheme.baseChange b).map c.hom).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← Functor.map_comp, hψc,
      (Iso.inv_comp_eq _).mp φ.genericIso_inv_comp]
    simp only [Category.assoc]
    rw [c.genericIso_inv_comp]
  exact ⟨⟨ψhom, by rw [hbc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩

end Closure


section Reductive

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance conjModelIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance conjModelIntegerTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

set_option maxHeartbeats 1000000 in
/-- A closed model of a subgroup that is conjugate, over the maximal unramified extension and
by an integral point, to a subgroup with a reductive closed model is itself reductive. -/
theorem isReductive_of_conj {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) {S T : GroupScheme (Spec (CommRingCat.of F))}
    {s : S ⟶ G} {t : T ⟶ G} {P : IntegralModel ↥𝒪[F] F S} {Q : IntegralModel ↥𝒪[F] F T}
    (eP : P.Hom M s) (heP : IsClosedSubgroup eP.hom) (eQ : Q.Hom M t)
    (heQ : IsClosedSubgroup eQ.hom) (hQ : IsReductive Q.group)
    (w : M.baseChangeUnramified.integralSections)
    (cL : baseChanged F (inertiaFixedField F) S ≅ baseChanged F (inertiaFixedField F) T)
    (hcL : cL.hom ≫ (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map t ≫
        ((baseChanged F (inertiaFixedField F) G).innerIso
          (M.baseChangeUnramified.integralPointMap w)⁻¹).hom =
      (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s) :
    IsReductive P.group := by
  let L := inertiaFixedField F
  let O := fixedFieldIntegers F
  let BL := GroupScheme.baseChange (baseMap F L)
  let M' := M.baseChangeUnramified
  let P' := P.baseChangeUnramified
  let Q' := Q.baseChangeUnramified
  let y := M'.integralPointMap w
  let eP' : P'.Hom M' (BL.map s) := eP.baseChangeCoefficients O L
  let eQ' : Q'.Hom M' (BL.map t) := eQ.baseChangeCoefficients O L
  have heP' : IsClosedSubgroup eP'.hom := eP.isClosedImmersion_baseChangeCoefficients O L heP
  have heQ' : IsClosedSubgroup eQ'.hom := eQ.isClosedImmersion_baseChangeCoefficients O L heQ
  -- The two conjugated closed inclusions.
  let a : Q'.Hom M' (BL.map t ≫ ((BL.obj G).innerIso y⁻¹).hom) :=
    homOfEq (eQ'.comp (M'.innerHom w⁻¹)) (by rw [map_inv])
  let b : P'.Hom M' (BL.map s ≫ ((BL.obj G).innerIso y).hom) := eP'.comp (M'.innerHom w)
  have ha : IsClosedImmersion a.hom.hom.hom.left :=
    IsClosedSubgroup.comp_iso heQ' (M'.group.innerIso w⁻¹)
  have hb : IsClosedImmersion b.hom.hom.hom.left :=
    IsClosedSubgroup.comp_iso heP' (M'.group.innerIso w)
  have hst : BL.map t = cL.inv ≫ BL.map s ≫ ((BL.obj G).innerIso y).hom := by
    have h1 := (Iso.eq_inv_comp cL).mpr hcL
    rw [innerIso_inv_hom, Iso.comp_inv_eq, Category.assoc] at h1
    exact h1
  obtain ⟨φ⟩ := exists_hom_of_isClosedImmersion' a cL.hom (homOfEq eP' hcL.symm)
  obtain ⟨ψ⟩ := exists_hom_of_isClosedImmersion' b cL.inv (homOfEq eQ' hst)
  let e := IntegralModel.Iso.ofHoms φ ψ
  have hQ' : IsReductive Q'.group := hQ.baseChange (Spec.algebraMap ↥𝒪[F] O)
  have hP' : IsReductive P'.group := IsReductive.of_iso e.iso hQ'
  obtain ⟨h₁, h₂, h₃⟩ := valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)
  exact IsReductive.of_baseChange (Spec.algebraMap ↥𝒪[F] O) hP'

end Reductive

end Langlands.Endoscopy.Weighted.DiagramConjugateTorus
