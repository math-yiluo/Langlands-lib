import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # First-factor values for two rational pinnings -/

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

open Classical LocalDuality in
/-- Given a first-factor value for the rescaled pinning, transport the
root scalars and recover a value for the original pinning with the same `a`-data. -/
def PinningSignValueStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover),
    IsRationalSplitting d →
    let p := d.toSplitPinning
    ∀ b : p.rootIndex → Kˣ, (∀ (w : p.rootDatum.weylGroup) j, b (w.val.indexEquiv j) = b j) →
    (∀ (σ : K ≃ₐ[F] K) j, (b ((d.galoisAction σ).indexEquiv j) : K) = σ (b j : K)) →
    ∀ t : RootPinning p.inclusion p.rootDatum p.base,
      (∀ j, t.rootVector j = (b j : K) • p.pinning.rootVector j) →
      let q : GaloisPinningData F K a.cover := {d with pinning := t}
      ∀ A : splitCharacters F K a.torus → Kˣ,
        let ρ := characterLattice.galoisRepresentation F K a.torus
        let R := rootFinset K a.inclusion
        ∀ {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K)),
          IsConnectedReductive G →
          IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
            ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P →
          IsGaloisRootPairing ρ (torusAction F K a.torus) P →
          ∀ (sT : Multiplicative (a.lattice K) →* ℂˣ) (RH : Finset (splitCharacters F K a.torus)),
            (∀ j : I, sT (Multiplicative.ofAdd (P.coroot j)) = 1 ↔ P.root j ∈ RH) →
            ∀ χ : splitCharacters F K a.torus → Kˣ → ℂˣ, IsChiDatum ρ R χ →
              ∀ v, IsDeltaIValue F K a q A sT v →
                ∃ B : splitCharacters F K a.scTorus → Kˣ,
                  (∀ h e, IsConjugatingIso d a.scInclusion h e →
                    ∀ j, B (transportedRoot d e j) = b j) ∧
                  ∃ ε : ℤˣ,
                    ((ε : ℤ) : ℂ) = ((∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
                      χ O.out (B (characterLattice.precompose
                        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) O.out))) : ℂˣ) ∧
                    ∃ u, IsDeltaIValue F K a d A sT u ∧ (u : ℂ) = (v : ℂ) * ((ε : ℤ) : ℂ)

end Langlands.Endoscopy.Tempered
