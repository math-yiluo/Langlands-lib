import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Rescaling the pinning in the Langlands–Shelstad splitting invariant -/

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

/-- A Weyl-invariant rescaling of the simple vectors has the same effect as
multiplying the coefficients of the splitting invariant by the transported scalars. -/
def SplittingScalingStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G), IsRationalSplitting d →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G), IsMaximalTorus i →
    let p := d.toSplitPinning
    ∀ b : p.rootIndex → Kˣ, (∀ (w : p.rootDatum.weylGroup) j, b (w.val.indexEquiv j) = b j) →
    ∀ t : RootPinning p.inclusion p.rootDatum p.base,
      (∀ a, t.rootVector a = (b a : K) • p.pinning.rootVector a) →
      let q : GaloisPinningData F K G := {d with pinning := t}
      ∀ B : splitCharacters F K T → Kˣ,
        (∀ h e, IsConjugatingIso d i h e → ∀ j, B (transportedRoot d e j) = b j) →
        ∀ A : splitCharacters F K T → Kˣ,
          (∀ z, IsSplittingCocycle q i A z ↔ IsSplittingCocycle d i (A * B) z) ∧
          (∀ c, IsSplittingInvariant q i A c ↔ IsSplittingInvariant d i (A * B) c)

end Langlands.Endoscopy.Tempered
