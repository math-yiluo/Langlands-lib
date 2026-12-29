import Langlands.Endoscopy.Tempered.OrdinaryWeilComparisonStatement
import Langlands.Endoscopy.Tempered.WhittakerRayValueStatement

/-! # The Weil-normalized ordinary Lie coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm Weighted LieTrace LieTrace.OrdinaryContext
open ChartRows Filter _root_.Topology GaloisPointComparison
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

/-- On a quasi-split diagram the gamma ratio times the Lie value equals
the first factor of the scaled splitting under the two Kottwitz identities. -/
def WhittakerWeilCoefficientStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [Algebra F K] [IsAlgClosure F K], Continuous (algebraMap F K) →
    ∀ {S H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K S S H} [IsAffineHom C.pinSC.torus.toGrp.X.hom]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (B₀ : GroupFactors C Γ),
    IsConnectedReductive S → IsConnectedReductive H →
    ∀ {ψ : UnitaryAdditiveCharacter F} (U : Kernel S ψ) (V : Kernel H ψ),
    C.Compatible U U V →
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
          let C' : OrdinaryContext K S S H := {C with pinSC := q, split := ⟨C.split.1, C.split.2.1, hq⟩}
          ∀ {y : RationalLie.Space H} {x : RationalLie.Space S} (D : C'.Diagram y x)
            (c : FactorChoice D),
            let D₀ : C.Diagram y x := {D with target := {D.target with}}
            D.z = x → B₀.AuxiliaryOn D₀ →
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
              IsRootSubpairing L L' →
              (∀ j : I, c.sT (Multiplicative.ofAdd (L.coroot j)) = 1 ↔ L.root j ∈ RH) →
              ∃ (W : Submodule F (RationalLie.Space S)) (W' : Submodule F (RationalLie.Space H))
                (M : RationalRootSpace ρ R W) (N : RationalRootSpace ρ RH W')
                (Q : QuadraticForm F W) (Q' : QuadraticForm F W'),
                IsCompl (LinearMap.range (targetMapLinear a.inclusion F)) W ∧
                IsCompl (LinearMap.range (targetMapLinear i' F)) W' ∧ M.Canonical Q ∧ N.Canonical Q' ∧
                ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) Δ,
                  let ε := (εT ψ : ℂ) / (εT' ψ : ℂ)
                  IsWhittakerNormalized B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
                    B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH (LocalField.residueNormalizedAbsoluteValue F) ε Δ →
                  ∀ E : OrdinaryData S H, KernelRows.Homogeneous E →
                    (∀ᶠ v in 𝓝 (0 : RationalLie.Space H), v ∈ E.rows → ∀ u, E.image v u →
                      ∀ h g, IsLieExponential H v h → IsLieExponential S u g →
                        Δ (rationalCoeffEquiv F H h) (rationalCoeffEquiv F S g) *
                          (lieDiscriminantFactor F v : ℂ) = E.Δ v u * (lieDiscriminantFactor F u : ℂ)) →
                    y ∈ E.rows → E.image y x →
                    let gammaQ := weilIndex (fun z => ψ.complex (Q z))
                    let gammaQ' := weilIndex (fun z => ψ.complex (Q' z))
                    let k := U.gamma / V.gamma * E.Δ y x
                    k / (c.I : ℂ) = gammaQ / gammaQ' * ε ∧
                      (gammaQ = (εS ψ : ℂ) / (εT ψ : ℂ) →
                        gammaQ' = (εS ψ : ℂ) / (εT' ψ : ℂ) →
                        k = (c.I : ℂ) ∧ (c.I = 1 → k = 1))

end Langlands.Endoscopy.Tempered
