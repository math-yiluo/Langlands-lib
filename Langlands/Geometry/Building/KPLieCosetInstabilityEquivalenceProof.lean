import Langlands.Geometry.Building.KPDegenerateCosetInstabilityProof
import Langlands.Geometry.Building.MoyPrasadInstability.ShiftCancel
import Langlands.Geometry.Building.MoyPrasadInstability.PositiveLift
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumfordProof

/-! # The Moy–Prasad Lie coset criterion from rational Hilbert–Mumford -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Matrix

namespace Langlands.Geometry.Building

open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open ParahoricBuildingData.LieFiltrationData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 80000

private theorem baseChangeCocharacter_transport_model
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
    {M M' : IntegralModel R K G} (e : M = M')
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) :
    Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R)
        (χ ≫ eqToHom (congrArg (fun N => IntegralModel.group N) e)) ≫
        eqToHom (congrArg (fun N => IntegralModel.specialFibre N) e).symm =
      Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R) χ := by
  cases e
  simp

/-- Rational Hilbert–Mumford over the finite residue field supplies the
remaining implication in KP Proposition 13.7.4(2). -/
theorem lieCosetUnstableIffDegenerate :
    LieCosetUnstableIffDegenerateStatement.{u} := by
  intro F _ _ _ _ G _ P hG hZ hU hOrder hP h x D hD Q hQ
  dsimp only
  intro r ρ hρ π hπ X hX
  refine ⟨?_, degenerateLieCosetIsUnstable F G P hG hZ hU hOrder hP h x D hD Q hQ
    r ρ hρ π hπ X hX⟩
  intro hu
  obtain ⟨X', hX', hzero⟩ := hu
  let R := ↥𝒪[F]
  let k := 𝓀[F]
  let L := P.lieFiltrationData hZ hU hOrder hP
  let t := shiftedIndex r
  let M := P.moyPrasadModel hG hP h x 0
  let N := P.moyPrasadModel hG hP h x t
  let a := P.moyPrasadModelAction hG hP h x t
  let q := P.moyPrasadSpecialFibreGradedQuotient hG hP h x t
  let c := P.moyPrasadSpecialFibreLieCoordinates hG hP h x t
  let v : Fin q.dimension → k := q.projection *ᵥ N.lieCoordinateReduction c X'
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : Smooth N.group.X.hom := P.moyPrasadModel_isSmooth hG hP h x t
  let : HenselianLocalRing R := henselianLocalRing_integer
  have hL : L.IsPeriodic := (moyPrasadLiePeriodic F G P hG hZ hU hOrder hP h).2
  obtain ⟨ν, hν⟩ := MatrixRepresentation.finiteFieldRationalHilbertMumford
    k Q.quotient hQ.2.2 q.dimension ρ v hzero
  have hDsm : D.neutral.IsSmooth := by
    rw [hD]
    exact P.moyPrasadModel_isSmooth hG hP h x 0
  obtain ⟨χD, hχD⟩ := Q.exists_integral_cocharacter_comp_projection hQ hDsm ν
  let e : D.neutral.specialFibre = M.specialFibre :=
    congrArg (fun N => IntegralModel.specialFibre N) hD
  let φ : M.specialFibre ⟶ Q.quotient := eqToHom e.symm ≫ Q.projection
  let χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group :=
    χD ≫ eqToHom (congrArg (fun N => IntegralModel.group N) hD)
  have hχ : Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R) χ ≫ φ = ν := by
    change Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R) χ ≫
      eqToHom e.symm ≫ Q.projection = _
    rw [← Category.assoc, baseChangeCocharacter_transport_model hD χD, hχD]
  have hφ : ρ.restrict φ = q.representation := by
    change (eqToHom e.symm ≫ Q.projection) ≫ ρ = _
    rw [Category.assoc, hρ]
    simp [q, t]
  let A := LaurentPolynomial k
  let C := CommAlgCat.of (CommRingCat.of k) A
  let l : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A :=
    Dynamic.CocharacterWeights.laurentGmPoint k
  let g := l ≫ (Dynamic.baseChangeCocharacter (IntegralModel.residueBaseMap R) χ).hom.hom
  have hm : q.representation.affineMatrix C g = ρ.affineMatrix C (l ≫ ν.hom.hom) := by
    rw [← hφ, MatrixRepresentation.affineMatrix_restrict]
    dsimp only [g]
    rw [Category.assoc, ← Grp.comp_hom_hom, hχ]
  have hcoeff (i : Fin q.dimension) (j : ℤ) (hj : j ≤ 0) :
      (q.representation.affineAction C g (fun i => LaurentPolynomial.C (v i)) i :
        LaurentPolynomial k).coeff j = 0 := by
    rw [MatrixRepresentation.affineAction_apply, hm, ← MatrixRepresentation.affineAction_apply]
    exact hν i j hj
  obtain ⟨Y', hv, hYpos⟩ := IntegralModel.exists_positive_lieMap_of_projected_laurent_coefficients
    a (P.moyPrasadModelAction_genericPoints hG hP h x t) χ X' c q hcoeff
  let uF : F := algebraMap R F (π ^ indexShift r)
  let Y : GenericLie R G := uF⁻¹ • N.lieMap Y'
  have huF : uF ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (pow_ne_zero _ hπ.ne_zero)
  have hscale : (π ^ indexShift r) • Y = N.lieMap Y' := by
    change uF • (uF⁻¹ • N.lieMap Y') = N.lieMap Y'
    rw [smul_smul, mul_inv_cancel₀ huF, one_smul]
  have hYnil : IsCocharacterNilpotent Y := by
    let ψ := Dynamic.baseChangeCocharacter (Spec.algebraMap R F) χ ≫ M.genericIso.hom
    have hYpos' : GenericLie.equiv R G (N.lieMap Y') ∈ cocharacterPositiveLie ψ := by
      rwa [cocharacterPositiveLie_eq_iSup_succ]
    exact ⟨ψ, by
      change GenericLie.equiv R G (uF⁻¹ • N.lieMap Y') ∈ cocharacterPositiveLie ψ
      rw [(GenericLie.equiv R G).map_smul]
      exact (cocharacterPositiveLie ψ).smul_mem _ hYpos'⟩
  let := L.gradedLieResidueModule hL x (t : ℝ)
  let f := P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x t
  obtain ⟨fQ, hfQ⟩ := P.moyPrasadGradedLieCoordinates hG hZ hU hOrder hP h x hL t
  have hclass : (Submodule.Quotient.mk (f Y') : L.gradedLie x (t : ℝ)) =
      Submodule.Quotient.mk (f X') := by
    apply fQ.injective
    rw [hfQ Y', hfQ X']
    exact hv
  have hd : (π ^ indexShift r) • (Y - X) ∈ L.lieFiltrationPlusReal x (t : ℝ) := by
    rw [smul_sub, hscale, ← hX']
    have hmem : f Y' - f X' ∈
        (L.lieFiltrationPlusReal x (t : ℝ)).comap (L.lieFiltrationReal x (t : ℝ)).subtype :=
      (Submodule.Quotient.eq _).mp hclass
    exact hmem
  exact ⟨Y, hYnil, mem_plusReal_of_pow_smul_mem hL hπ (indexShift r) le_rfl hd⟩

end Langlands.Geometry.Building
