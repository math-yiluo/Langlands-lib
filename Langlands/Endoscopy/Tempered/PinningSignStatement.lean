import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # The sign of a rescaling of the rational pinning -/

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
/-- The symmetric-orbit sign for the change of pinning in the first factor.
The original and rescaled splittings use the same `a`-data in the conclusion. -/
def PinningSignStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover),
    IsRationalSplitting d →
    let p := d.toSplitPinning
    ∀ b : p.rootIndex → Kˣ, (∀ (w : p.rootDatum.weylGroup) j, b (w.val.indexEquiv j) = b j) →
    ∀ t : RootPinning p.inclusion p.rootDatum p.base,
      (∀ j, t.rootVector j = (b j : K) • p.pinning.rootVector j) →
      let q : GaloisPinningData F K a.cover := {d with pinning := t}
      IsRationalSplitting q →
      ∀ B : splitCharacters F K a.scTorus → Kˣ,
        (∀ h e, IsConjugatingIso d a.scInclusion h e → ∀ j, B (transportedRoot d e j) = b j) →
        ∀ A A' : splitCharacters F K a.torus → Kˣ,
          IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion) A →
          IsADatum (characterLattice.galoisRepresentation F K a.torus) (rootFinset K a.inclusion) A' →
          (∀ α ∈ rootFinset K a.inclusion, A' α = A α * B (characterLattice.precompose
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) α)) →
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
                ∃ ε : ℤˣ,
                  ((ε : ℤ) : ℂ) = (aDataChangeFactor ρ R RH χ A A' : ℂ) ∧
                  ((ε : ℤ) : ℂ) = ((∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
                    χ O.out (B (characterLattice.precompose
                      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus) O.out))) : ℂˣ) ∧
                  ∀ v, IsDeltaIValue F K a q A sT v ↔
                    IsDeltaIValue F K a d A sT (v * aDataChangeFactor ρ R RH χ A A')

end Langlands.Endoscopy.Tempered
