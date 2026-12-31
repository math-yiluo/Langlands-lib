import Langlands.Endoscopy.TwistedTransferFactor.ComparisonTwist
import Langlands.Endoscopy.TwistedTransferFactor.Omega

/-! # The twisting character on a fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data ZPair Intermediary TransferFactor CentralPairing
open Langlands.GroupScheme AlgebraicFundamentalGroup CentreLattice
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "T[" Y "]" => (Multiplicative Y →* ℂˣ)

/-- Restriction of the conjugation cocycle and of the twisting character to any torus
mapping into the fixed points, in compatible original torus coordinates. -/
def FixedRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {Y : Type u} [AddCommGroup Y] {i : T[Y] →* D.group} {α : W →* MulAut T[Y]}
    {C : Type u} [CommGroup C] [TopologicalSpace C] [MulDistribMulAction W C]
    (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C)
    (θ : MulAut C) (s : C), V.Adapted θ s → Realizable (source D) i α →
    ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (σ : W →* (K ≃ₐ[F] K)) {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (e : CentreChart σ hG L)
      {T : CommGroupScheme (Spec (CommRingCat.of F))} (ht : IsTorus T.toGrp)
      (j : T.toGrp ⟶ G) (β : T.toGrp ≅ T.toGrp),
    let hT := ht.isConnectedReductive_of_fieldSplitting
    ∀ q : C ≃* Points (fundamentalGroup F T.toGrp K hT),
    (∀ w y, q (w • y) = dualAct σ (fundamentalGroupGalois F T.toGrp K hT) w (q y)) →
    (∀ y, q (θ y) = pull (fundamentalGroupMap F K _ _ hT hT β.hom) (q y)) →
    (∀ t, (V.R.k (q.symm (pull (fundamentalGroupMap F K _ _ hT hG j) t))).val = (e.j t, 1)) →
    ∀ {I : CommGroupScheme (Spec (CommRingCat.of F))} (hi : IsTorus I.toGrp)
      (f : I.toGrp ⟶ T.toGrp), f ≫ β.hom = f →
    let hI := hi.isConnectedReductive_of_fieldSplitting
    (∀ c, Represents e D.cocycle c → restrict hI hG (f ≫ j) c =
      boundary σ hI (pull (fundamentalGroupMap F K _ _ hI hT f) (q s)⁻¹)) ∧
    ∀ (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
    Toral.IsTorusCorrespondence F K σ art P → ∀ n χ, Omega P n e a χ →
      χ.comp (rationalPoints.map (f ≫ j)) = 1

end Langlands.Endoscopy.TwistedTransferFactor
