import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # The norm signs attached to the Whittaker vector -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

open LieTrace LieTrace.OrdinaryContext Weighted GroupScheme.Lie
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

set_option maxHeartbeats 2200000 in
open Classical LocalDuality in
/-- The inverse first factor relative to the pinning attached to the Whittaker
vector, with the common factor cancelled, is a product of root norm signs. -/
def OrdinaryWhittakerSignStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) [IsAffineHom C.pinSC.torus.toGrp.X.hom],
    IsConnectedReductive S →
    let d := C.pinSC
    let p := d.toSplitPinning
    let V := Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.sc.cover) K)
    let X := p.pinning.rootVector
    let h := fun i => cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot i) ≫
      p.inclusion)
    ∀ β : LinearMap.BilinForm K V, (∀ z v w, β ⁅z, v⁆ w = β z ⁅v, w⁆) →
    ∀ Y₀ : RationalLie.Space C.sc.cover,
      let Y := (kernelBaseChangeLinearEquiv F K C.sc.cover K).symm
        (GeometricLie.extend K C.sc.cover Y₀).val
      Y ∈ (⨆ a : p.base.support, weightSpace p.inclusion (-p.rootDatum.root a)) →
      (∀ a, β (X a) Y = 1) →
      ∃ (b : p.rootIndex → Kˣ) (t : RootPinning p.inclusion p.rootDatum p.base),
        (∀ i, (b i : K) = β (h i) (h i) / 2) ∧
        (∀ j, t.rootVector j = (b j : K) • X j) ∧
        let q : GaloisPinningData F K C.sc.cover := {d with pinning := t}
        ∃ hq : IsRationalSplitting q,
          let C' : OrdinaryContext K G S H := {C with pinSC := q, split := ⟨C.split.1, C.split.2.1, hq⟩}
          ∀ {y : RationalLie.Space H} {x : RationalLie.Space G} (D : C'.Diagram y x) (c : FactorChoice D),
            let D₀ : C.Diagram y x := {D with target := {D.target with}}
            let a := D.choice
            let ρ := characterLattice.galoisRepresentation F K a.torus
            let R := rootFinset K a.inclusion
            ∀ {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K)),
              IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
                ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P →
              IsGaloisRootPairing ρ (torusAction F K a.torus) P →
              ∀ RH : Finset (splitCharacters F K a.torus),
                (∀ j : I, c.sT (Multiplicative.ofAdd (P.coroot j)) = 1 ↔ P.root j ∈ RH) →
                ∀ χ : splitCharacters F K a.torus → Kˣ → ℂˣ, IsChiDatum ρ R χ →
                  ∃ B : splitCharacters F K a.scTorus → Kˣ,
                    (∀ h e, IsConjugatingIso d a.scInclusion h e →
                      ∀ j, B (transportedRoot d e j) = b j) ∧
                    let bT := fun α => B (characterLattice.precompose
                      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α)
                    (∀ α ∈ R, bT α ∈ pmRootFieldUnits ρ α) ∧
                    let ε : ℤˣ := ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
                      if IsRootNorm ρ O.out (bT O.out) then 1 else -1
                    ∃ c₀ : FactorChoice D₀, c₀.aData = c.aData ∧ c₀.sT = c.sT ∧
                      (c₀.I : ℂ) = (c.I : ℂ) * ((ε : ℤ) : ℂ) ∧
                      ∀ L w : ℂˣ, (((L * (c₀.I * w)⁻¹) / (c.I * w)⁻¹ : ℂˣ) : ℂ) =
                        (L : ℂ) * ((ε : ℤ) : ℂ)

end Langlands.Endoscopy.Tempered
