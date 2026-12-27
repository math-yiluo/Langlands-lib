import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Transporting invariant scalars to a maximal torus -/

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

/-- Transport a Weyl-invariant Galois-equivariant family to any torus
occurring in a splitting cocycle. Extend the family by one off the roots. -/
def TransportScalarsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G), IsMaximalTorus i →
    let p := d.toSplitPinning
    ∀ b : p.rootIndex → Kˣ, (∀ (w : p.rootDatum.weylGroup) j, b (w.val.indexEquiv j) = b j) →
    (∀ (σ : K ≃ₐ[F] K) j, (b ((d.galoisAction σ).indexEquiv j) : K) = σ (b j : K)) →
    ∀ A z, IsSplittingCocycle d i A z →
      ∃ B : splitCharacters F K T → Kˣ,
        (∀ h e, IsConjugatingIso d i h e → ∀ j, B (transportedRoot d e j) = b j) ∧
        (∀ h e, IsConjugatingIso d i h e → ∀ α, α ∉ Set.range (transportedRoot d e) → B α = 1) ∧
        (∀ α, B (-α) = B α) ∧
        ∀ (σ : K ≃ₐ[F] K) α,
          (B (characterLattice.galoisRepresentation F K T σ α) : K) = σ (B α : K)

end Langlands.Endoscopy.Tempered
