import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # Rescaling the splitting in an ordinary Lie algebra diagram -/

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

open LieTrace LieTrace.OrdinaryContext Weighted.RationalLie

set_option maxHeartbeats 1500000 in
open Classical LocalDuality in
/-- Rescaling the pinning of the simply connected cover changes the first factor
by the symmetric-orbit sign and preserves the remaining factor choices. -/
def OrdinaryPinningSignStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive S →
    let d := C.pinSC
    let p := d.toSplitPinning
    ∀ b : p.rootIndex → Kˣ, (∀ (w : p.rootDatum.weylGroup) j, b (w.val.indexEquiv j) = b j) →
    (∀ (σ : K ≃ₐ[F] K) j, (b ((d.galoisAction σ).indexEquiv j) : K) = σ (b j : K)) →
    ∀ t : RootPinning p.inclusion p.rootDatum p.base,
      (∀ j, t.rootVector j = (b j : K) • p.pinning.rootVector j) →
      let q : GaloisPinningData F K C.sc.cover := {d with pinning := t}
      ∀ hq : IsRationalSplitting q,
        let C' : OrdinaryContext K G S H := {C with pinSC := q, split := ⟨C.split.1, C.split.2.1, hq⟩}
        ∀ {y : Space H} {x : Space G} (D : C'.Diagram y x) (c : FactorChoice D),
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
                  ∃ ε : ℤˣ,
                    ((ε : ℤ) : ℂ) = ((∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
                      χ O.out (B (characterLattice.precompose
                        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) O.out))) : ℂˣ) ∧
                    ∃ c₀ : FactorChoice D₀, c₀.aData = c.aData ∧ c₀.sT = c.sT ∧
                      (c₀.I : ℂ) = (c.I : ℂ) * ((ε : ℤ) : ℂ) ∧
                      ∀ w : ℂˣ, (((c₀.I * w)⁻¹ : ℂˣ) : ℂ) =
                        ((ε : ℤ) : ℂ) * (((c.I * w)⁻¹ : ℂˣ) : ℂ)

end Langlands.Endoscopy.Tempered
