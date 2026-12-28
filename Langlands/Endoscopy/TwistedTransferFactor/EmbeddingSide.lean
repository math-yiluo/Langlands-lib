import Langlands.Endoscopy.TwistedTransferFactor.RatioPairing
import Langlands.Endoscopy.TwistedTransferFactor.RelativeQuotient

/-! # Restriction of a relative parameter to an embedding comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor Principal Parameter
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "W" => WeilSide F
local notation "q" => weilProjection F
local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Data at one match, common to the χ-data being compared. The two model groups
map over W into the ambient group and have the same smaller dual torus map. -/
structure EmbeddingSide (art : Subgroup W → W → Kˣ) (pair : TorusPairingFamily F K W) where
  U : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus U.toGrp
  d : Lie.AffinePoints U.toGrp F
  V : Type u
  [add : AddCommGroup V]
  ρ : Representation ℤ (K ≃ₐ[F] K) V
  D : RootValues K V
  A : V → Kˣ
  N : V → splitCharacters F K U
  C : OrbitChoices V W
  signedG : SignedIndex ρ (characterLattice.galoisRepresentation F K U)
    (indivisible D.R) D.gScale (scaledRoot N D.gScale)
  signedH : SignedIndex ρ (characterLattice.galoisRepresentation F K U)
    (indivisible D.R) D.hScale (scaledRoot N D.hScale)
  choices : IsChiChoice q ρ (indivisible D.R) C.reps C.S C.v₀ C.v₁
  paired : D.PairedChange q art pair ρ A U d N C
  n₁ : ℕ
  n₂ : ℕ
  j₁ : RelativeQuotient.Dual U →* ComplexGL n₁
  j₂ : RelativeQuotient.Dual U →* ComplexGL n₂
  M₁ : NormModel q (characterLattice.galoisRepresentation F K U)
    (cocharacterLattice.galoisRepresentation F K U) (latticePairing ((bc).obj U))
    (indivisible D.R) N D.gScale j₁
  M₂ : NormModel q (characterLattice.galoisRepresentation F K U)
    (cocharacterLattice.galoisRepresentation F K U) (latticePairing ((bc).obj U))
    (indivisible D.R) N D.hScale j₂
  E : Type u
  [ambientGroup : Group E]
  π : E →* W
  i : RelativeQuotient.Dual U →* E
  B : Type u
  [largeGroup : CommGroup B]
  T : RatioTorus π i B
  injective : Function.Injective T.ι
  G : M₁.InAmbient π i
  H : M₂.InAmbient π i

attribute [instance] EmbeddingSide.add EmbeddingSide.ambientGroup EmbeddingSide.largeGroup

namespace EmbeddingSide

variable {art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ}
    {pair : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)}
    (S : EmbeddingSide art pair) {p : PairingTerm F} {Q : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The second root product and the inverse of the restricted Weil component come
from the same χ-data. The inverse reflects the cycle `(A⁻¹,s_U)` of KS §4.4. -/
def Realizes (P : RootProduct F) (b : W → S.B) : Prop :=
  ∃ x : ChiForms q art S.ρ (indivisible S.D.R),
    S.D.IsSecond S.ρ S.A x.χ P ∧ S.T.FromEmbeddings S.G S.H x.χw b⁻¹

/-- Compatibility of restriction to this side with the dual of the torus map to Q. -/
def Compatible (D : RelativeQuotient p Q pair) (f : S.U ⟶ Q) (r : p.Sdual →* S.B) : Prop :=
  ∀ t, r (D.includeDual.f₀ t) = S.T.ι (t.comp (cocharacterMap F K f).toMultiplicative)

/-- The contribution of this side to the point of the common quotient. -/
def point (f : S.U ⟶ Q) : Lie.AffinePoints Q.toGrp F :=
  affinePointsTarget S.U.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) S.d

end EmbeddingSide

/-- Evaluation of a lifted change on the point from one side. -/
def EmbeddingSideStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ}
    {pair : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)},
    Toral.IsTorusCorrespondence F (AlgebraicClosure F) (weilProjection F) art pair →
    ∀ (S : EmbeddingSide art pair),
    (∀ x : ChiForms (weilProjection F) art S.ρ (indivisible S.D.R),
      ∃ P b, S.D.IsSecond S.ρ S.A x.χ P ∧ S.T.FromEmbeddings S.G S.H x.χw b⁻¹ ∧ S.Realizes P b) ∧
    ∀ {p : PairingTerm F} {Q : CommGroupScheme (Spec (CommRingCat.of F))}
      (D : RelativeQuotient p Q pair) (f : S.U ⟶ Q) (r : p.Sdual →* S.B), S.Compatible D f r →
      ∀ (b b' : WeilSide F → p.Sdual) P P', S.Realizes P (r ∘ b) → S.Realizes P' (r ∘ b') →
      ∀ δ, IsDualCocycle (weilProjection F)
        (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) Q) δ →
        (∀ w, D.includeDual.f₀ (δ w) = b' w / b w) →
        let c := fun w => (δ w).comp (cocharacterMap F (AlgebraicClosure F) f).toMultiplicative
        S.T.Measures (r ∘ b)⁻¹ (r ∘ b')⁻¹ c⁻¹ ∧
        pair Q δ (Abelianization.of (S.point f)) = P'.deltaII / P.deltaII

end Langlands.Endoscopy.TwistedTransferFactor
