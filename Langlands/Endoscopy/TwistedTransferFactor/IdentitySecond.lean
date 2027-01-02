import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # Ordinary choices and the second twisted term -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme Data Parameter SimultaneousTransfer
open TransferFactor hiding rootArgument
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Roots
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (c : QuasiSplitChoice F K L G H)

local notation "ρ" => characterLattice.galoisRepresentation F K c.torus
local notation "R" => rootFinset K c.inclusion
local notation "s" => dualRootValue c.rootDatum c.sT
local notation "t" => pointValues F K c.torus (pointImage c.embedding c.point)

/-- Coroot evaluation and regularity for the ordinary torus choice. -/
structure IdentityRootConditions : Prop where
  stable : IsGaloisRootSet ρ R
  adata : IsADatum ρ R c.aData
  fixed : ∀ σ, ∀ α ∈ R, s (ρ σ α) = s α
  neg : ∀ α ∈ R, s (-α) = (s α)⁻¹
  detects : ∀ α ∈ R, s α = 1 ↔ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
  regular : ∀ α ∈ R, rootValue t α ≠ 1

/-- Restriction along the identity leaves each root unchanged and takes
its dual norm to the value of the corresponding coroot at `s_T`. -/
def identityRoots [IsGalois F K] (h : IdentityRootConditions c) : RestrictedRoots F where
  K := K
  X := splitCharacters F K c.torus
  «ρ» := ρ
  «R» := R
  stable := h.stable
  a := c.aData
  adata := h.adata
  b := fun _ => false
  «s» := s
  z := fun α => t (ofAdd α)
  flag_fixed _ _ _ := rfl
  dual_fixed := h.fixed
  norm_galois σ α _ := isRationalPoint_pointValues F K c.torus _ σ α
  flag_neg _ _ := rfl
  dual_neg := h.neg
  norm_neg α _ := by rw [ofAdd_neg, map_inv]
  regular α hα := by
    by_cases hs : s α = 1
    · simp [rootArgument, hs]
    · simp only [rootArgument, ite_eq_right hs, Bool.false_eq_true, ↓reduceIte]
      exact div_ne_zero (sub_ne_zero.mpr (h.regular α hα)) (Units.ne_zero _)
end Roots

/-- Admissible ordinary choices give restricted roots with the required
coroot evaluations, and the two orbit products agree for all χ-data. -/
def IdentitySecondStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    ∃ h : IdentityRootConditions c, ∀ (χ : splitCharacters F K c.torus → Kˣ → ℂˣ)
      (hχ : IsChiDatum (characterLattice.galoisRepresentation F K c.torus)
        (rootFinset K c.inclusion) χ),
      ((RestrictedRoots.product (D := identityRoots c h) hχ).deltaII : ℂ) =
        deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData χ c.point

end Langlands.Endoscopy.TwistedTransferFactor
