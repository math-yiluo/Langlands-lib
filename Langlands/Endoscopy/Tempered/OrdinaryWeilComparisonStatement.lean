import Langlands.Endoscopy.Tempered.LieWeilTransferStatement
import Langlands.Endoscopy.Tempered.OrdinaryWhittakerSignStatement
import Langlands.GroupScheme.Lie.BilinearFormExtension
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Weil indices and the first factor on an ordinary Lie diagram -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm Weighted LieTrace LieTrace.OrdinaryContext
open HarmonicAnalysis LieKernel Theta LocalDuality
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
open scoped LieKernel.Instances Classical

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 300000

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- On a compatible ordinary diagram, the product of the kernel gamma ratio
and the Whittaker-normalized quotient is one under the two Kottwitz identities. -/
def OrdinaryWeilComparisonStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) [IsAffineHom C.pinSC.torus.toGrp.X.hom],
    IsConnectedReductive S → IsConnectedReductive H →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (U : Kernel S ψ) (V : Kernel H ψ),
    C.Compatible P U V →
    let A := GroupScheme.baseChange (algebraBaseMap F K)
    let π := targetMapLinear (A.map (C.sc.covering ≫ C.sc.derivedInclusion)) K
    let d := C.pinSC
    let p := d.toSplitPinning
    let e := (kernelBaseChangeLinearEquiv F K S K).toLinearMap
    let B := (formExtension U.pairing.form K).compl₁₂ e e
    ∀ Y₀ : RationalLie.Space C.sc.cover,
      let Y := (kernelBaseChangeLinearEquiv F K C.sc.cover K).symm
        (GeometricLie.extend K C.sc.cover Y₀).val
      Y ∈ (⨆ j : p.base.support, weightSpace p.inclusion (-p.rootDatum.root j)) →
      (∀ j, B (π (p.pinning.rootVector j)) (π Y) = 1) →
      ∃ t : RootPinning p.inclusion p.rootDatum p.base,
        (∀ j : p.base.support, let h := corootVector p.inclusion (p.rootDatum.coroot j)
          t.rootVector j = (B (π h) (π h) / 2) • p.pinning.rootVector j) ∧
        let q : GaloisPinningData F K C.sc.cover := {d with pinning := t}
        ∃ hq : IsRationalSplitting q,
          let C' : OrdinaryContext K G S H := {C with pinSC := q, split := ⟨C.split.1, C.split.2.1, hq⟩}
          ∀ {y : RationalLie.Space H} {x : RationalLie.Space G} (D : C'.Diagram y x)
            (c : FactorChoice D),
            let D₀ : C.Diagram y x := {D with target := {D.target with}}
            let a := D.choice
            letI : IsAffineHom a.torus.toGrp.X.hom := a.isMaximal.2.1.isAffineHom
            let i' := CommGroupScheme.groupHom D.target.a.inv ≫ D.target.Y.i
            let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus
            let ρ := characterLattice.galoisRepresentation F K a.torus
            let R := rootFinset K a.inclusion
            let RH := rootFinset K (T := a.torus) i'
            ∀ {I J : Type} [Finite I] [Finite J]
              (L : RootDatum I (splitCharacters F K a.torus) (a.lattice K))
              (L' : RootDatum J (splitCharacters F K a.torus) (a.lattice K)),
              IsRootDatumOf (T := TK) (A.map a.inclusion) L →
              IsRootDatumOf (T := TK) (A.map i') L' →
              IsGaloisRootPairing ρ (torusAction F K a.torus) L → IsRootSubpairing L L' →
              (∀ j : I, c.sT (Multiplicative.ofAdd (L.coroot j)) = 1 ↔ L.root j ∈ RH) →
              ∀ χ : splitCharacters F K a.torus → Kˣ → ℂˣ, IsChiDatum ρ R χ →
                ∃ (c₀ : FactorChoice D₀) (W : Submodule F (RationalLie.Space S))
                  (W' : Submodule F (RationalLie.Space H)) (M : RationalRootSpace ρ R W)
                  (N : RationalRootSpace ρ RH W') (Q : QuadraticForm F W) (Q' : QuadraticForm F W'),
                  c₀.aData = c.aData ∧ c₀.sT = c.sT ∧
                  IsCompl (LinearMap.range (targetMapLinear a.inclusion F)) W ∧
                  IsCompl (LinearMap.range (targetMapLinear i' F)) W' ∧
                  M.Canonical Q ∧ N.Canonical Q' ∧
                  ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) (w : ℂˣ),
                    let Δw := (εT ψ : ℂ) / (εT' ψ : ℂ) * (((c.I * w)⁻¹ : ℂˣ) : ℂ)
                    let Δopp := (((c₀.I * w)⁻¹ : ℂˣ) : ℂ)
                    let gammaQ := weilIndex (fun z => ψ.complex (Q z))
                    let gammaQ' := weilIndex (fun z => ψ.complex (Q' z))
                    let k := U.gamma / V.gamma * normalizedNilpotentFactor Δw Δopp 1
                    k = gammaQ / gammaQ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) ∧
                      (gammaQ = (εS ψ : ℂ) / (εT ψ : ℂ) →
                        gammaQ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → k = 1)

end Langlands.Endoscopy.Tempered
