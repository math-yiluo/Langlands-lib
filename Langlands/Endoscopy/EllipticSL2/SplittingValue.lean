import Langlands.Endoscopy.EllipticSL2.PinningCoordinates
import Langlands.Endoscopy.EllipticSL2.OrbitalInvariant

/-! # The splitting factor and the pinned root-cover sign for elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus LocalClassField
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)

local notation "H" => schemeTorus d
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)
local notation "ch" => ellipticChoice F d
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)
local notation "T" => AlgebraicFundamentalGroup.Choice.scTorus (ch)
local notation "pushH" => torusH1Map F K (AlgebraicFundamentalGroup.Choice.scToTorus (ch))

attribute [local instance] coverAffine coverSmooth

/-- The sign of the splitting boundary with combined scale `r`. -/
def splittingValue (r : Fˣ) : ℂˣ :=
  letI := (H).comm
  Data.SL2EllipticTorus.classSign F (Extension d) K (splittingBoundaryClass τ r) 1

theorem splittingValue_eq (hl : LocalClasses d) (r : Fˣ) :
    (splittingValue τ r : ℂ) = normWeight d (-1) * normWeight d r := by
  let := (H).comm
  have h₁ : IsNormBoundary F (Extension d) K 1 1 := by
    obtain ⟨e, he, -⟩ := normBoundary F (Extension d) K
    exact (he 1 1).mp (map_one e)
  rw [splittingValue, classSign_boundary F (Extension d) K (splittingBoundaryClass_spec τ r) h₁,
    div_one, ← normWeight_unit, ← normWeight_splitting hl]
  rfl

variable [CharZero K] (s t : Fˣ) (pin : GaloisPinningData F K (ellipticChoice F d).cover)
  (aData : splitCharacters F K (ellipticChoice F d).torus → Kˣ)

/-- A rational splitting and a-data with the indicated upper pinning and torus coordinates
on the preimage torus of the multiplication representation. -/
def IsSplittingPresentation : Prop :=
  IsRationalSplitting pin ∧
    IsADatum (characterLattice.galoisRepresentation F K (ch).torus)
      (rootFinset K (ch).inclusion) aData ∧
    ∃ (h : affinePoints (C) (CommAlgCat.of F K))
      (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj (T))
      (aSc : splitCharacters F K (T) → Kˣ),
      (∀ α ∈ rootFinset K (ch).inclusion, aSc (characterLattice.precompose
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (ch).scToTorus) α) = aData α) ∧
      IsUpperPinning τ (ch).scInclusion (coverMatrix d K) t pin h e ∧
      HasSplittingCoordinates τ (ch).scInclusion (coverMatrix d K) s pin e aSc

theorem IsSplittingPresentation.exists_class (hp : IsSplittingPresentation τ s t pin aData) :
    ∃ x : TorusH1 F K (T), IsSplittingClass F K (ch) pin aData x ∧
      pushH x = splittingBoundaryClass τ (s * t) := by
  obtain ⟨hr, ha, h, e, aSc, he, hu, hc⟩ := hp
  obtain ⟨x, hx, hproj⟩ := exists_splittingInvariant_of_coordinates τ s t pin h e aSc hu hc
  exact ⟨x, ⟨hr, ha, aSc, he, hx⟩, hproj⟩

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)

local notation "eT" => quadraticMatchedTorus F (Extension d) K (deg) τ q hq (ch) (Iso.refl (H))
local notation "κ" => quadraticKappa F (Extension d) K (deg) τ

omit [CharZero K] in
theorem splittingValue_pairing (r : Fˣ) :
    HasTorusValue F K H (κ) (splittingBoundaryClass τ r) (splittingValue τ r) := by
  let := (H).comm
  have h := (quadraticKappa_pairing_div F (Extension d) K (deg) τ
    (splittingBoundaryClass τ r) 1 (splittingValue τ r)).mpr rfl
  rwa [div_one] at h

/-- The ordinary quasi-split factor admits the sign of `4dst` as its value. -/
theorem isDeltaIValue_splittingValue (hp : IsSplittingPresentation τ s t pin aData) :
    IsDeltaIValue F K (ch) pin aData (eT).sT (splittingValue τ (s * t)) := by
  obtain ⟨x, hx, hproj⟩ := hp.exists_class τ s t pin aData
  rw [quadratic_isDeltaIValue_iff F (Extension d) K (deg) τ q hq (ch) pin aData (Iso.refl (H))]
  refine ⟨x, hx, ?_⟩
  have hi : (ch).scToTorus ≫ (Iso.refl (H)).hom = (ch).scToTorus := Category.comp_id _
  rw [hi]
  exact (congrArg (fun y : NormOneH1 F (Extension d) K =>
    HasTorusValue F K H (κ) y (splittingValue τ (s * t))) hproj).mpr (splittingValue_pairing τ _)

variable {p : rootCover d} {x : (Extension d)ˣ} {δ : SL(2, F)}

/-- For data attached to a regular lift, the cohomological product gives its pinned sign. -/
theorem deltaI_mul_deltaIIIOne_root (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ)
    (hp : IsSplittingPresentation τ (rootScale hx h.1) t pin aData) :
    ∃ v : ℂˣ, IsDeltaIValue F K (ch) pin aData (eT).sT v ∧
      ∀ w : ℂˣ, IsDeltaIIIOneValue F K (ch) (matrixPoint δ) (torusPoint (rootProjection d p))
        (eT).sT w → (↑(v * w) : ℂ) = pinnedRoot t p δ := by
  refine ⟨_, isDeltaIValue_splittingValue τ _ t pin aData q hq hp, fun w hw => ?_⟩
  have hl := (localStatement.1 F d).1
  rw [Units.val_mul, splittingValue_eq τ hl,
    (isDeltaIIIOneValue_iff_classSign τ _ _ q hq h w).mp hw,
    pinnedRoot_representative hl t hx h, ← normWeight_splitting hl]
  rfl

/-- With the auxiliary character comparison, the classical factor differs from this
product by the sign of the lift. -/
theorem deltaI_mul_deltaIIIOne_classical {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {θ : Torus d →* ℂˣ} (hθ : ∀ y, rootParameter χ y * θ (hilbertMap d y) = 1)
    (hx : QuotientGroup.mk x = p.val.2) (h : Matches (rootProjection d p) δ)
    (hp : IsSplittingPresentation τ (rootScale hx h.1) t pin aData) :
    ∃ v w : ℂˣ, IsDeltaIValue F K (ch) pin aData (eT).sT v ∧
      IsDeltaIIIOneValue F K (ch) (matrixPoint δ) (torusPoint (rootProjection d p)) (eT).sT w ∧
      ∀ r : Fˣ, pinnedClassical χ θ r t (rootProjection d p) δ =
        (↑(v * w) : ℂ) * (liftSign (localStatement.1 F d).1 p : ℂ) := by
  obtain ⟨v, hv, he⟩ := deltaI_mul_deltaIIIOne_root τ t pin aData q hq hx h hp
  obtain ⟨w, hw, -⟩ := existsUnique_deltaIIIOne τ _ _ q hq h
  refine ⟨v, w, hv, hw, fun r => ?_⟩
  rw [he w hw, pinnedRoot_comparison (localStatement.1 F d).1 hχ hθ]

end Langlands.Endoscopy.EllipticSL2
