import Langlands.Endoscopy.Tempered.ToralSpecializationStatement
import Langlands.Endoscopy.TransferFactor.Whittaker
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.Tempered.LieWeilTransferStatement
import Langlands.Endoscopy.Tempered.OrdinaryWhittakerSignStatement
import Langlands.GroupScheme.Lie.BilinearFormExtension
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # The Whittaker quotient on a strongly regular toral image -/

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

open ChartRows

/-- Compare the actual Whittaker factor with the splitting factor of the
rescaled pinning, using the Weil indices of the ordinary kernels. -/
def GroupWeilComparisonStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) [IsAffineHom C.pinSC.torus.toGrp.X.hom]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (B₀ : GroupFactors C Γ),
    Weil.IsQuasiSplitTransferData B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
      B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH →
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
            let a := D.choice
            letI : IsAffineHom a.torus.toGrp.X.hom := a.isMaximal.2.1.isAffineHom
            let i' := CommGroupScheme.groupHom D.target.a.inv ≫ D.target.Y.i
            let TK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus
            let ρ := characterLattice.galoisRepresentation F K a.torus
            let R := rootFinset K a.inclusion
            let RH := rootFinset K (T := a.torus) i'
            ∀ h u χ χW L b L' b' j r r',
              let Z : QuasiSplitChoice F K B₀.L.untwisted S H :=
                ⟨_, D.target.Z.i, D.target.Z.maximal, _, D.target.Y.i, D.target.a.hom,
                  u, c.aData, χ, χW, c.sT, L, b, L', b', j, r, r'⟩
              B₀.Valid h Z → IsStronglyRegularPoint F K Z.imageInG →
              IsRootDatumOf (T := TK) (A.map i') Z.rootDatumH →
              (∀ k, c.sT (Multiplicative.ofAdd (Z.rootDatum.coroot k)) = 1 ↔
                Z.rootDatum.root k ∈ RH) →
              let v := LocalField.residueNormalizedAbsoluteValue F
              let δ := deltaZero B₀.D B₀.q C.sc q B₀.pair B₀.s₀ B₀.sH v Z.imageInG Z
              IsQuasiSplitChoice B₀.D B₀.q C.sc q C.pinS C.pinH C.ell.toAddMonoidHom
                B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH h Z.imageInG Z ∧ δ ≠ 0 ∧
              ∃ (W : Submodule F (RationalLie.Space S)) (W' : Submodule F (RationalLie.Space H))
                (M : RationalRootSpace ρ R W) (N : RationalRootSpace ρ RH W')
                (Q : QuadraticForm F W) (Q' : QuadraticForm F W'),
                IsCompl (LinearMap.range (targetMapLinear a.inclusion F)) W ∧
                IsCompl (LinearMap.range (targetMapLinear i' F)) W' ∧ M.Canonical Q ∧ N.Canonical Q' ∧
                ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) Δ,
                  let ε := (εT ψ : ℂ) / (εT' ψ : ℂ)
                  IsWhittakerNormalized B₀.D B₀.q C.sc C.pinSC C.pinS C.pinH C.ell.toAddMonoidHom
                    B₀.pair B₀.art B₀.j B₀.s₀ B₀.sH v ε Δ →
                  let gammaQ := weilIndex (fun z => ψ.complex (Q z))
                  let gammaQ' := weilIndex (fun z => ψ.complex (Q' z))
                  let k := U.gamma / V.gamma * normalizedNilpotentFactor (Δ h Z.imageInG) δ 1
                  k = gammaQ / gammaQ' * ε ∧
                    (gammaQ = (εS ψ : ℂ) / (εT ψ : ℂ) →
                      gammaQ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → k = 1)

end Langlands.Endoscopy.Tempered
