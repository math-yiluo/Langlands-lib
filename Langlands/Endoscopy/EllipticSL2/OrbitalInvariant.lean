import Langlands.Endoscopy.EllipticSL2.BoundaryPairing
import Langlands.Endoscopy.EllipticSL2.InvariantCoordinates
import Langlands.Endoscopy.EllipticSL2.TransporterProof
import Langlands.Endoscopy.TransferFactor.SimplyConnectedInvariant

/-! # The relative invariant and Δ_III₁ on a regular elliptic SL₂ trace fibre -/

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
  {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K) (hl : LocalClasses d)
  (z : Torus d) (δ : SL(2, F))

local notation "H" => schemeTorus d
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)
local notation "ch" => ellipticChoice F d
local notation "pushH" => torusH1Map F K (AlgebraicFundamentalGroup.Choice.scToTorus (ch))

/-- The norm boundary of the upper right entry relative to the base point. -/
def orbitalClass (h : Matches z δ) : NormOneH1 F (Extension d) K :=
  quadraticBoundaryClass F (Extension d) K (deg) τ (orbitalUnit hl z δ h)

theorem orbitalClass_spec (h : Matches z δ) :
    IsNormBoundary F (Extension d) K (orbitalUnit hl z δ h) (orbitalClass τ hl z δ h) :=
  quadraticBoundaryClass_spec F (Extension d) K (deg) τ (orbitalUnit hl z δ h)

/-- Identify the full transporter relation with the single relative-entry class. -/
theorem isTorusTransporterClass_iff_orbitalClass (h : Matches z δ)
    (c : NormOneH1 F (Extension d) K) :
    IsTorusTransporterClass F K (T := schemeTorus d) (schemeEmbed d) (matrixPoint δ) (torusPoint z) c ↔
      c = orbitalClass τ hl z δ h := by
  let := (H).comm
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨geo, rat, -⟩ := conjugacy.{0,0} F d z h.1
  obtain ⟨g, hg⟩ := isConj_iff.mp ((geo K δ).mpr h.2)
  obtain ⟨b, hb⟩ := (rat δ).mp h.2
  let x : {r : SL(2, F) // r.val.trace = (embed d z).val.trace} := ⟨δ, h.2⟩
  obtain ⟨invClass, -, -, hgeom, hrat⟩ := transporter F K d z h.1
  have hc : invClass x = orbitalClass τ hl z δ h := by
    obtain ⟨e, he, -⟩ := normBoundary F (Extension d) K
    rw [← (he _ _).mpr (hrat x b hb).2, ← (he _ _).mpr (orbitalClass_spec τ hl z δ h)]
    obtain ⟨k, hk⟩ := hl.1
    apply congrArg e
    apply k.injective
    apply Units.ext
    apply (Int.cast_injective (α := ℂ))
    rw [hk, hk, ← (((hl.2 z h.1).1 x).2 b hb).2, ← normWeight_unit, classSign_eq]
    rfl
  rw [isTorusTransporterClass_iff, ← hc]
  exact ⟨by rintro ⟨g', hg', hc'⟩; exact (hgeom x g' hg' c).mp hc',
    fun e => ⟨g, hg, (hgeom x g hg c).mpr e⟩⟩

/-- The projection of the set of relative classes consists of exactly the boundary
of the relative entry, including existence over the chosen derived cover. -/
theorem invariant_image_iff (h : Matches z δ) (c : NormOneH1 F (Extension d) K) :
    (∃ y : TorusH1 F K (ch).scTorus,
      IsInvariantClass F K (ch) (matrixPoint δ) (torusPoint z) y ∧ pushH y = c) ↔
    c = orbitalClass τ hl z δ h := by
  rw [← isTorusTransporterClass_iff_exists_invariantClass F K (ch)
    (SpecialLinear.isSimplyConnected (Fin 2) F)]
  exact isTorusTransporterClass_iff_orbitalClass τ hl z δ h c

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)

local notation "eT" => quadraticMatchedTorus F (Extension d) K (deg) τ q hq (ch) (Iso.refl (H))
local notation "κ" => quadraticKappa F (Extension d) K (deg) τ

theorem orbitalClass_pairing (h : Matches z δ) (v : ℂˣ) :
    HasTorusValue F K H (κ) (orbitalClass τ hl z δ h) v ↔ (v : ℂ) = classSign z δ := by
  let := (H).comm
  have h₁ : IsNormBoundary F (Extension d) K 1 1 := by
    obtain ⟨e, he, -⟩ := normBoundary F (Extension d) K
    exact (he 1 1).mp (map_one e)
  have hval := quadraticKappa_boundary_pairing_div F (Extension d) K (deg) τ
    (orbitalClass_spec τ hl z δ h) h₁ v
  rw [div_one, div_one, ← normWeight_unit] at hval
  exact hval

/-- For the quadratic endoscopic datum, the ordinary quasi-split relative factor
is precisely the sign of the rational orbit. -/
theorem isDeltaIIIOneValue_iff_classSign (h : Matches z δ) (v : ℂˣ) :
    IsDeltaIIIOneValue F K (ch) (matrixPoint δ) (torusPoint z) (eT).sT v ↔
      (v : ℂ) = classSign z δ := by
  have hl' := (localStatement.1 F d).1
  rw [quadratic_isDeltaIIIOneValue_iff F (Extension d) K (deg) τ q hq (ch) (Iso.refl (H)),
    ← orbitalClass_pairing τ hl' z δ h v]
  have hi : (ch).scToTorus ≫ (Iso.refl (H)).hom = (ch).scToTorus := Category.comp_id _
  rw [hi]
  constructor
  · rintro ⟨y, hy, hv⟩
    rw [← (invariant_image_iff τ hl' z δ h (pushH y)).mp ⟨y, hy, rfl⟩]
    exact hv
  · intro hv
    obtain ⟨y, hy, he⟩ := (invariant_image_iff τ hl' z δ h _).mpr rfl
    exact ⟨y, hy, he.symm ▸ hv⟩

theorem existsUnique_deltaIIIOne (h : Matches z δ) :
    ∃! v : ℂˣ, IsDeltaIIIOneValue F K (ch) (matrixPoint δ) (torusPoint z) (eT).sT v := by
  have hl' := (localStatement.1 F d).1
  have hH : IsTorus (H).toGrp := WeilGm.normOne_isTorus_of_finite_separable F (Extension d)
  obtain ⟨v, hv, -⟩ := existsUnique_hasTorusValue F K H hH (κ) (orbitalClass τ hl' z δ h)
  have he := (orbitalClass_pairing τ hl' z δ h v).mp hv
  refine ⟨v, (isDeltaIIIOneValue_iff_classSign τ z δ q hq h v).mpr he, fun w hw => ?_⟩
  exact Units.ext (((isDeltaIIIOneValue_iff_classSign τ z δ q hq h w).mp hw).trans he.symm)

end Langlands.Endoscopy.EllipticSL2
