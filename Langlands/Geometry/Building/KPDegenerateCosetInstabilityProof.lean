import Langlands.Geometry.Building.KPDegenerateCosetInstabilityStatement
import Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.Geometry.Building.MoyPrasadInstability.IntegralCocharacter
import Langlands.Geometry.Building.MoyPrasadInstability.ProjectedOrbit

/-! # Degenerate Moy–Prasad Lie cosets are geometrically unstable -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Matrix

namespace Langlands.Geometry.Building

open Langlands.GroupScheme
open ParahoricBuildingData.LieFiltrationData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 80000

private theorem baseChangeCocharacter_comp_integralInner
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (s : M.integralSections) :
    Dynamic.baseChangeCocharacter (Spec.algebraMap R K) (χ ≫ (M.group.innerIso s).hom) ≫
        M.genericIso.hom =
      (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom) ≫
        (G.innerIso (M.integralPointMap s)).hom := by
  rw [Dynamic.baseChangeCocharacter_comp, Category.assoc, baseChange_innerIso_hom,
    innerIso_hom_comp, ← GaloisPointComparison.baseChangeSectionHom_eq_baseChangeBasePoint,
    Category.assoc]
  rfl

section Shifts

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {L : P.LieFiltrationData}

private theorem pow_smul_mem_lieFiltrationReal (hL : L.IsPeriodic) {x : P.Apartment}
    {π : 𝒪[F]} (hπ : π ∈ 𝓂[F]) (n : ℕ) {r : ℝ}
    {X : GenericLie 𝒪[F] G} (hX : X ∈ L.lieFiltrationReal x r) :
    (π ^ n) • X ∈ L.lieFiltrationReal x (r + n) := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, add_zero] using hX
  | succ n ih =>
    simpa only [pow_succ', mul_smul, Nat.cast_succ, ← add_assoc] using
      smul_mem_lieFiltrationReal_add_one hL hπ ih

private theorem pow_smul_mem_lieFiltrationPlusReal (hL : L.IsPeriodic) {x : P.Apartment}
    {π : 𝒪[F]} (hπ : π ∈ 𝓂[F]) (n : ℕ) {r : ℝ}
    {X : GenericLie 𝒪[F] G} (hX : X ∈ L.lieFiltrationPlusReal x r) :
    (π ^ n) • X ∈ L.lieFiltrationPlusReal x (r + n) := by
  obtain ⟨s, hrs, hs⟩ := (L.mem_lieFiltrationPlusReal hL (x := x) (r := r) (X := X)).mp hX
  have hs' : (π ^ n) • X ∈ L.lieFiltrationReal x (s + n) :=
    pow_smul_mem_lieFiltrationReal (L := L) hL (x := x) hπ n (r := s) (X := X) hs
  have hlt : r + (n : ℝ) < s + n := by linarith
  exact L.lieFiltrationReal_le_lieFiltrationPlusReal x hlt hs'

end Shifts

/-- KP Proposition 13.6.7, second assertion, on the constructed Lie grade. -/
theorem degenerateLieCosetIsUnstable : DegenerateLieCosetIsUnstableStatement.{u} := by
  intro F _ _ _ _ G _ P hG hZ hU hOrder hP h x D hD Q _
  dsimp only
  intro r ρ hρ π hπ X hX hdeg
  let R := ↥𝒪[F]
  let L := P.lieFiltrationData hZ hU hOrder hP
  let t := shiftedIndex r
  let M := P.moyPrasadModel hG hP h x 0
  let N := P.moyPrasadModel hG hP h x t
  let a := P.moyPrasadModelAction hG hP h x t
  let q := P.moyPrasadSpecialFibreGradedQuotient hG hP h x t
  let c := P.moyPrasadSpecialFibreLieCoordinates hG hP h x t
  let f := P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x t
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : Smooth N.group.X.hom := P.moyPrasadModel_isSmooth hG hP h x t
  have hL : L.IsPeriodic := (moyPrasadLiePeriodic F G P hG hZ hU hOrder hP h).2
  have hπ' : π ∈ 𝓂[F] := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact Ideal.mem_span_singleton_self π
  obtain ⟨Y, hYnil, hYX⟩ := hdeg
  have hY : Y ∈ L.lieFiltrationReal x r := by
    simpa only [sub_add_cancel] using
      Submodule.add_mem _ (L.lieFiltrationPlusReal_le hL x r hYX) hX
  let X' : N.LieModule :=
    f.symm ⟨(π ^ indexShift r) • X, pow_smul_mem_lieFiltrationReal hL hπ' (indexShift r) hX⟩
  let Y' : N.LieModule :=
    f.symm ⟨(π ^ indexShift r) • Y, pow_smul_mem_lieFiltrationReal hL hπ' (indexShift r) hY⟩
  have hX' : N.lieMap X' = (π ^ indexShift r) • X := by
    rw [← P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x t]
    change (f (f.symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]
  have hY' : N.lieMap Y' = (π ^ indexShift r) • Y := by
    rw [← P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x t]
    change (f (f.symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]
  have hnil : IsCocharacterNilpotent (N.lieMap Y') := by
    obtain ⟨ν, hν⟩ := hYnil
    exact ⟨ν, by
      rw [hY', GenericLie.smul_def, (GenericLie.equiv R G).map_smul]
      exact (cocharacterPositiveLie ν).smul_mem _ hν⟩
  obtain ⟨y, hy, hx⟩ :=
    (P.toValuationBuildingData.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
      P.hasOppositeFactorPairs).exists_regularPoint_closure x
  obtain ⟨p, hp, ν, hν⟩ := parahoricContractionInApartment F G P hP y x hy hx (N.lieMap Y') hnil
  have hp' : p ∈ M.integralPoints := by
    rw [P.moyPrasadModel_integralPoints hG hP h x 0,
      ParahoricBuildingData.minimalCongruentMoyPrasad, ParahoricBuildingData.CentralizerFiltration.moyPrasad_zero]
    exact hp
  obtain ⟨s, hs⟩ := (M.mem_integralPoints p).mp hp'
  obtain ⟨χ, hχ⟩ := P.exists_moyPrasadModelCocharacter hG hP h x ν
  let χ' := χ ≫ (M.group.innerIso s⁻¹).hom
  have hχ' : Dynamic.baseChangeCocharacter (Spec.algebraMap R F) χ' ≫ M.genericIso.hom =
      (CommGroupScheme.groupHom ν ≫ P.i) ≫ (G.innerIso p⁻¹).hom := by
    dsimp only [χ']
    rw [baseChangeCocharacter_comp_integralInner, hχ, map_inv, hs]
  have hpos := adjoint_mem_cocharacterPositiveLie_innerIso
    (CommGroupScheme.groupHom ν ≫ P.i) p⁻¹ hν
  rw [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one,
    ← hχ', cocharacterPositiveLie_eq_iSup_succ] at hpos
  have hcoeff (m : PUnit.{u + 1} → ℤ) (hm : m PUnit.unit ≤ 0) :
      a.cocharacterCoefficients χ' Y' m = 0 := by
    have he : (fun _ : PUnit.{u + 1} => m PUnit.unit) = m := funext fun v => by cases v; rfl
    rw [← he]
    exact IntegralModel.cocharacterCoefficients_eq_zero_of_not_mem_range M N a
      (P.moyPrasadModelAction_genericPoints hG hP h x t) χ' (fun n => (n : ℤ) + 1) Y' hpos
      (m PUnit.unit) (by
        rintro ⟨j, hj⟩
        change (j : ℤ) + 1 = m PUnit.unit at hj
        omega)
  let e : D.neutral.specialFibre = M.specialFibre :=
    congrArg (fun M => IntegralModel.specialFibre M) hD
  let φ : M.specialFibre ⟶ Q.quotient := eqToHom e.symm ≫ Q.projection
  have hφ : ρ.restrict φ = q.representation := by
    change (eqToHom e.symm ≫ Q.projection) ≫ ρ = _
    rw [Category.assoc, hρ]
    simp [q, t]
  have hzero := IntegralModel.zero_mem_closure_projected_lieReduction_of_positive_weights
    a χ' Y' hcoeff c q φ ρ hφ
  let := L.gradedLieResidueModule hL x (t : ℝ)
  obtain ⟨g, hg⟩ := P.moyPrasadGradedLieCoordinates hG hZ hU hOrder hP h x hL t
  have hclass : (Submodule.Quotient.mk (f Y') : L.gradedLie x (t : ℝ)) =
      Submodule.Quotient.mk (f X') := by
    apply (Submodule.Quotient.eq _).mpr
    change (f Y').val - (f X').val ∈ L.lieFiltrationPlusReal x (t : ℝ)
    rw [P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x t,
      P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x t, hY', hX', ← smul_sub]
    exact pow_smul_mem_lieFiltrationPlusReal hL hπ' (indexShift r) hYX
  have hv : q.projection *ᵥ N.lieCoordinateReduction c Y' =
      q.projection *ᵥ N.lieCoordinateReduction c X' :=
    (hg Y').symm.trans ((congrArg g hclass).trans (hg X'))
  refine ⟨X', hX', ?_⟩
  dsimp only at hzero
  rw [hv] at hzero
  exact hzero

end Langlands.Geometry.Building
