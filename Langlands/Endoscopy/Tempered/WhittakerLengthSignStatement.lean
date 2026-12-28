import Langlands.Endoscopy.Tempered.OrdinaryWhittakerSignStatement
import Langlands.GroupScheme.Reductive.SplitKillingForm

/-! # The Whittaker change of splitting with lengths on the ambient group -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open GroupScheme.Lie GroupScheme.SplitKillingForm Weighted LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 2600000 in
open Classical LocalDuality in
/-- The first-factor ratio is the product of root norm signs computed on
coroots of the maximal torus in the quasi-split group. -/
def WhittakerLengthSignStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) [IsAffineHom C.pinSC.torus.toGrp.X.hom],
    IsConnectedReductive S →
    let A := GroupScheme.baseChange (algebraBaseMap F K)
    let π := targetMapLinear (A.map (C.sc.covering ≫ C.sc.derivedInclusion)) K
    let d := C.pinSC
    let p := d.toSplitPinning
    let X := p.pinning.rootVector
    ∀ B : LinearMap.BilinForm K (Additive (lieKernel (A.obj S) K)),
      (∀ (g : AffinePoints (A.obj S) K) x y,
        B (adjoint (A.obj S) K g x) (adjoint (A.obj S) K g y) = B x y) →
      ∀ Y₀ : RationalLie.Space C.sc.cover,
        let Y := (kernelBaseChangeLinearEquiv F K C.sc.cover K).symm
          (GeometricLie.extend K C.sc.cover Y₀).val
        Y ∈ (⨆ a : p.base.support, weightSpace p.inclusion (-p.rootDatum.root a)) →
        (∀ a, B (π (X a)) (π Y) = 1) →
        ∃ t : RootPinning p.inclusion p.rootDatum p.base,
          (∀ j : p.base.support, let h := corootVector p.inclusion (p.rootDatum.coroot j)
            t.rootVector j = (B (π h) (π h) / 2) • X j) ∧
          let q : GaloisPinningData F K C.sc.cover := {d with pinning := t}
          ∃ hq : IsRationalSplitting q,
            let C' : OrdinaryContext K G S H := {C with pinSC := q, split := ⟨C.split.1, C.split.2.1, hq⟩}
            ∀ {y : RationalLie.Space H} {x : RationalLie.Space G} (D : C'.Diagram y x)
              (c : FactorChoice D),
              let D₀ : C.Diagram y x := {D with target := {D.target with}}
              let a := D.choice
              let ρ := characterLattice.galoisRepresentation F K a.torus
              let R := rootFinset K a.inclusion
              ∀ {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K)),
                IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
                  (A.map a.inclusion) P →
                IsGaloisRootPairing ρ (torusAction F K a.torus) P →
                ∀ RH : Finset (splitCharacters F K a.torus),
                  (∀ j : I, c.sT (Multiplicative.ofAdd (P.coroot j)) = 1 ↔ P.root j ∈ RH) →
                  ∀ χ : splitCharacters F K a.torus → Kˣ → ℂˣ, IsChiDatum ρ R χ →
                  ∀ l : splitCharacters F K a.torus → Kˣ,
                    (∀ j, let h := corootVector
                              (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
                              (A.map a.inclusion) (P.coroot j)
                          (l (P.root j) : K) = B h h / 2) →
                    let ε : ℤˣ := ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
                      if IsRootNorm ρ O.out (l O.out) then 1 else -1
                    ∃ c₀ : FactorChoice D₀, c₀.aData = c.aData ∧ c₀.sT = c.sT ∧
                      (c₀.I : ℂ) = (c.I : ℂ) * ((ε : ℤ) : ℂ)

end Langlands.Endoscopy.Tempered
