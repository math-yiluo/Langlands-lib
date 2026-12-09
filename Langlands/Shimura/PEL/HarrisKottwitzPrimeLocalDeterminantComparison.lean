import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMFullAlgebraDeterminant

/-! # The determinant condition on unit multiples of the prime-local basis -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open Langlands.Shimura.HodgeDeterminant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (B : AbelianScheme S) {O : Type} [Ring O]
    (a : O →+* CategoryTheory.End B)
    (b : Fin Dat.rank → O) (units : Fin Dat.rank → (PrimeLocalIntegers p)ˣ)

/-- The prescribed determinant polynomial after replacing each basis member by a unit multiple. -/
def rescaledOrderDeterminant : MvPolynomial (Fin Dat.rank) (PrimeLocalRingOfIntegers K p) :=
  rescaleVariables (fun k => algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p)
    (units k : PrimeLocalIntegers p)) Dat.determinant

variable (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B)
    (h : ∀ k, homToHomP p (a (b k)).asHom =
      (units k : PrimeLocalIntegers p) • (i (Dat.basis k)).asHom)

include h in
private theorem sectionOrderAction_of_unit_basis {U : S.Opens} (V : Over U) (k : Fin Dat.rank) :
    lieSectionOrderAction B a V (b k) =
      (secHom s V.left).hom (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p)
        (units k : PrimeLocalIntegers p)) •
        liePSectionOrderAction p (baseScalars s) B i.toRingHom V (Dat.basis k) := by
  have hr : Scheme.Modules.restrictScalar V.left (baseScalars s (units k : PrimeLocalIntegers p)) =
      (secHom s V.left).hom (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p)
        (units k : PrimeLocalIntegers p)) := by
    have htop : secHom s ⊤ = (Scheme.ΓSpecIso _).inv ≫ s.appTop := by
      unfold secHom
      exact congrArg ((Scheme.ΓSpecIso _).inv ≫ ·)
        (Scheme.Hom.appLE_eq_app s (U := ⊤))
    unfold baseScalars Scheme.Modules.scalarsFromBase
    rw [← htop]
    change (secHom s ⊤ ≫ S.presheaf.map (homOfLE (le_top (a := V.left))).op).hom _ =
      (secHom s V.left).hom _
    rw [secHom_map]
  ext z
  simp only [lieSectionOrderAction_apply, LinearMap.smul_apply, liePSectionOrderAction_apply]
  rw [← lieMapP_homToHomP p (baseScalars s), h k, lieMapP_smul,
    Scheme.Modules.global_smul_app, hr]
  rfl

include h in
/-- The published determinant condition can be checked on actual endomorphisms lifting unit
multiples of the given prime-local basis. -/
theorem determinantCondition_iff_rescaledOrderDeterminant :
    Dat.DeterminantCondition s B i ↔
      ∀ (U : S.Opens) (I : Type) [Fintype I]
        (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U),
        lieSectionDeterminant B a e b V =
          MvPolynomial.map (Scheme.Modules.restrictScalar V.left)
            (MvPolynomial.map (secHom s ⊤).hom (Dat.rescaledOrderDeterminant units)) := by
  have hchart (U : S.Opens) (I : Type) [Fintype I]
      (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U) :
      liePSectionDeterminant p (baseScalars s) B i.toRingHom e (fun k => Dat.basis k) V =
        Dat.sectionDeterminant s V.left ↔
      lieSectionDeterminant B a e b V =
        MvPolynomial.map (Scheme.Modules.restrictScalar V.left)
          (MvPolynomial.map (secHom s ⊤).hom (Dat.rescaledOrderDeterminant units)) := by
    classical
    let c := Scheme.Modules.localSectionBasis e V
    let r := fun k : Fin Dat.rank => algebraMap (PrimeLocalIntegers p)
      (PrimeLocalRingOfIntegers K p) (units k : PrimeLocalIntegers p)
    have hcomp : (Scheme.Modules.restrictScalar V.left).comp (secHom s ⊤).hom =
        (secHom s V.left).hom :=
      congrArg CommRingCat.Hom.hom (secHom_map s (le_top (a := V.left)))
    rw [MvPolynomial.map_map, hcomp]
    unfold rescaledOrderDeterminant
    rw [map_rescaleVariables, lieSectionDeterminant_eq_basis B a e b V c,
      liePSectionDeterminant_eq_basis p (baseScalars s) B i.toRingHom e _ V c]
    simp_rw [sectionOrderAction_of_unit_basis Dat s B a b units i h V]
    rw [polynomial_smul_family]
    exact (rescaleVariables_injective (fun k => (secHom s V.left).hom (r k))
      (fun k => ((units k).isUnit.map (algebraMap (PrimeLocalIntegers p)
        (PrimeLocalRingOfIntegers K p))).map (secHom s V.left).hom)).eq_iff.symm
  exact ⟨fun hd U I _ e V => (hchart U I e V).mp (hd U I e V),
    fun hd U I _ e V => (hchart U I e V).mpr (hd U I e V)⟩

#print axioms sectionOrderAction_of_unit_basis
#print axioms determinantCondition_iff_rescaledOrderDeterminant

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
