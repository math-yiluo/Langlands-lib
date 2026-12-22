import Langlands.Endoscopy.EllipticSL2.CorootCoordinates
import Langlands.Endoscopy.EllipticSL2.QuadraticADatum

/-! # The splitting presentation with the oriented a-data -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus LocalClassField
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)

local notation "H" => schemeTorus d
local notation "X" => splitCharacters F K (H)
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)
local notation "u" => τ ω
local notation "ch" => ellipticChoice F d

theorem orientedADatum_lift (α : X) {p : rootCover d} {x : (Extension d)ˣ}
    (hx : QuotientGroup.mk x = p.val.2) (hz : (rootProjection d p).val.val.im ≠ 0) :
    (orientedADatum τ (rootScale hx hz) α α : K) = τ (liftDatum hx hz).val := by
  have he : (liftDatum hx hz).val = 2 * ω * algebraMap F (Extension d)
      (rootScale hx hz : F) := (coverDatum x.val).symm
  rw [orientedADatum_self, he, map_mul, map_mul, map_ofNat, τ.commutes]

local notation "T" => AlgebraicFundamentalGroup.Choice.scTorus (ch)
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)
local notation "bc" => algebraBaseMap F K
local notation "c" => characterLattice.congr
  (Functor.mapIso (CommGroupScheme.baseChange bc) (ellipticProjectionIso d))

attribute [local instance] coverAffine coverSmooth

/-- Transport of the positive simple root chooses the orientation of the `a`-data.
The splitting presentation now requires only the pinning and conjugation inputs. -/
theorem splittingPresentation_oriented (s t : Fˣ) (pin : GaloisPinningData F K (C))
    (hr : IsRationalSplitting pin) (h : affinePoints (C) (CommAlgCat.of F K))
    (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange bc).obj (T))
    (a : pin.toSplitPinning.base.support)
    (hc : IsConjugatingIso pin (ch).scInclusion h e)
    (hb : coverMatrix d K h = eigenbasis (u) (eval_omega_ne_zero τ))
    (hm : HasUpperRootMaps pin (coverMatrix d K) t a) :
    IsSplittingPresentation τ s t pin
      (orientedADatum τ s (c (transportedRoot pin e a.val))) :=
  isSplittingPresentation_of_rootMaps τ s t pin _ hr (isADatum_oriented τ s _ (ch).inclusion)
    h e a hc hb hm (orientedADatum_self τ s _)

/-- The pinning and change of basis, independent of the regular orbit and its lift. -/
structure UpperRootPresentation (τ : Extension d →ₐ[F] K) (t : Fˣ) where
  pin : GaloisPinningData F K (C)
  rational : IsRationalSplitting pin
  h : affinePoints (C) (CommAlgCat.of F K)
  e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange bc).obj (T)
  a : pin.toSplitPinning.base.support
  conjugating : IsConjugatingIso pin (ch).scInclusion h e
  basis : coverMatrix d K h = eigenbasis (τ ω) (eval_omega_ne_zero τ)
  maps : HasUpperRootMaps pin (coverMatrix d K) t a

namespace UpperRootPresentation

variable {τ} {t : Fˣ} (P : UpperRootPresentation τ t)

/-- The orientation character on the multiplication torus. -/
def orientation : X := c (transportedRoot P.pin P.e P.a.val)

omit [IsSepClosure F K] in
theorem orientation_ne_zero : P.orientation ≠ 0 := by
  intro he
  have h₁ := (c).injective (he.trans (c).map_zero.symm)
  have h₂ := (characterLattice.congr P.e).injective
    (h₁.trans (characterLattice.congr P.e).map_zero.symm)
  exact P.pin.toSplitPinning.rootDatum.ne_zero P.a h₂

theorem presentation (s : Fˣ) :
    IsSplittingPresentation τ s t P.pin (orientedADatum τ s P.orientation) :=
  splittingPresentation_oriented τ s t P.pin P.rational P.h P.e P.a P.conjugating P.basis P.maps

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  {p : rootCover d} {x : (Extension d)ˣ} {δ : SL(2, F)}

local notation "eT" => quadraticMatchedTorus F (Extension d) K (deg) τ q hq (ch) (Iso.refl (H))

/-- The splitting and relative factors for the `a`-data of any chosen regular lift.
The first value is the explicit norm-boundary sign. -/
theorem lift_factors (hx : QuotientGroup.mk x = p.val.2)
    (hm : Matches (rootProjection d p) δ) :
    let s := rootScale hx hm.1
    let v := splittingValue τ (s * t)
    IsDeltaIValue F K (ch) P.pin (orientedADatum τ s P.orientation) (eT).sT v ∧
      ∃! w : ℂˣ, IsDeltaIIIOneValue F K (ch) (matrixPoint δ)
        (torusPoint (rootProjection d p)) (eT).sT w ∧
          (↑(v * w) : ℂ) = pinnedRoot t p δ := by
  intro s v
  refine ⟨isDeltaIValue_splittingValue τ s t P.pin _ q hq (P.presentation s), ?_⟩
  obtain ⟨w, hw, hu⟩ := existsUnique_deltaIIIOne τ _ _ q hq hm
  refine ⟨w, ⟨hw, ?_⟩, fun w' hw' => hu w' hw'.1⟩
  have hl := (localStatement.1 F d).1
  unfold v
  rw [Units.val_mul, splittingValue_eq τ hl,
    (isDeltaIIIOneValue_iff_classSign τ _ _ q hq hm w).mp hw,
    pinnedRoot_representative hl t hx hm, ← normWeight_splitting hl]
  rfl

include P q hq in
/-- Changing the representative of a fixed regular lift does not change the
splitting value, even though the chosen `a`-datum may change. -/
theorem splittingValue_independent {y : (Extension d)ˣ} (hx : QuotientGroup.mk x = p.val.2)
    (hy : QuotientGroup.mk y = p.val.2) (hm : Matches (rootProjection d p) δ) :
    splittingValue τ (rootScale hx hm.1 * t) = splittingValue τ (rootScale hy hm.1 * t) := by
  obtain ⟨w, ⟨hw, hw'⟩, -⟩ := (P.lift_factors q hq hx hm).2
  obtain ⟨z, ⟨hz, hz'⟩, -⟩ := (P.lift_factors q hq hy hm).2
  have he := (existsUnique_deltaIIIOne τ _ _ q hq hm).unique hw hz
  subst z
  exact mul_right_cancel (Units.ext (hw'.trans hz'.symm))

/-- In the classical coordinate formula the product acquires precisely the lift sign. -/
theorem lift_classical {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {θ : Torus d →* ℂˣ} (hθ : ∀ y, rootParameter χ y * θ (hilbertMap d y) = 1)
    (hx : QuotientGroup.mk x = p.val.2) (hm : Matches (rootProjection d p) δ) :
    let s := rootScale hx hm.1
    let v := splittingValue τ (s * t)
    IsDeltaIValue F K (ch) P.pin (orientedADatum τ s P.orientation) (eT).sT v ∧
      ∃ w : ℂˣ, IsDeltaIIIOneValue F K (ch) (matrixPoint δ)
        (torusPoint (rootProjection d p)) (eT).sT w ∧
        ∀ r : Fˣ, pinnedClassical χ θ r t (rootProjection d p) δ =
          (↑(v * w) : ℂ) * (liftSign (localStatement.1 F d).1 p : ℂ) := by
  obtain ⟨hv, w, ⟨hw, he⟩, -⟩ := P.lift_factors q hq hx hm
  refine ⟨hv, w, hw, fun r => ?_⟩
  rw [he, pinnedRoot_comparison (localStatement.1 F d).1 hχ hθ]

end UpperRootPresentation

end Langlands.Endoscopy.EllipticSL2
