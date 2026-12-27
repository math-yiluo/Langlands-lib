import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Comparing the values of the first factor after rescaling -/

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

/-- On the simply connected cover, the change of pinning can be moved to the
`a`-data. This preserves the value relation and hence also the total function. -/
def DeltaIScalingStatement : Prop :=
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
          ∀ sT : Multiplicative (a.lattice K) →* ℂˣ,
            (∀ v, IsDeltaIValue F K a q A sT v ↔ IsDeltaIValue F K a d A' sT v) ∧
            deltaI F K a q A sT = deltaI F K a d A' sT

end Langlands.Endoscopy.Tempered
