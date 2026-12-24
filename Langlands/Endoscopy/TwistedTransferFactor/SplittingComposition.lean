import Langlands.Endoscopy.TwistedTransferFactor.SplittingFormula

/-! # Composition of twisted splitting paths -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Equivariance of the section for the pinned Galois action. -/
def TwistedPinning.GaloisEquivariant {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F K G} {α : G ≅ G}
    (B : TwistedPinning d α) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (w : d.toSplitPinning.rootDatum.weylGroup),
    ∃ v : d.toSplitPinning.rootDatum.weylGroup,
    v.val = d.galoisAction σ * w.val * (d.galoisAction σ)⁻¹ ∧
    σ • basePoints F K G (B.n w).val = basePoints F K G (B.n v).val

/-- Composition of the Weyl labels is semilinear. The same holds for the values
of the paths when the section intertwines the pinned Galois action. -/
def SplittingCompositionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    {X Y Z : SplittingFrame B θ i a} {σ τ : K ≃ₐ[F] K}
    (P : SplittingPath X Y σ) (Q : SplittingPath Y Z τ) (R : SplittingPath X Z (σ * τ)),
    let δ : d.rootDatum.Aut := d.galoisAction σ
    R.w.val = P.w.val * (δ * Q.w.val * δ⁻¹) ∧
    (B.GaloisEquivariant → R.value = P.value * σ • Q.value)

end Langlands.Endoscopy.TwistedTransferFactor
