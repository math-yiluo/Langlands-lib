import Langlands.Endoscopy.Data.SL2SplittingPairing
import Langlands.Endoscopy.EllipticSL2.LocalProof
import Langlands.Endoscopy.EllipticSL2.SplittingBoundary
import Langlands.Endoscopy.EllipticSL2.Transporter
import Langlands.Endoscopy.LocalDuality.NormBoundaryProof

/-! # Evaluation of the quadratic pairing on norm boundaries -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open LocalClassField
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

namespace Data.SL2EllipticTorus

variable (F E K : Type) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]

/-- Equality of boundary classes is determined by the norm of the ratio. -/
theorem classSign_boundary {t u : Fˣ} {x y : NormOneH1 F E K}
    (hx : IsNormBoundary F E K t x) (hy : IsNormBoundary F E K u y) :
    (classSign F E K x y : ℂ) = normSign E (t / u) := by
  let := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).comm
  obtain ⟨e, he, -⟩ := normBoundary F E K
  have h : x = y ↔ t / u ∈ (Units.map (Algebra.norm F (S := E))).range := by
    rw [← (he t x).mpr hx, ← (he u y).mpr hy, e.injective.eq_iff]
    exact QuotientGroup.eq_iff_div_mem
  unfold classSign normSign
  simp only [h, apply_ite Units.val, Units.val_one, Units.val_neg]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E

/-- The quadratic fixed point evaluates on a quotient of boundaries by the norm sign. -/
theorem quadraticKappa_boundary_pairing_div {t u : Fˣ} {x y : NormOneH1 F E K}
    (hx : IsNormBoundary F E K t x) (hy : IsNormBoundary F E K u y) (v : ℂˣ) :
    letI := (H).comm
    HasTorusValue F K H (quadraticKappa F E K h₂ τ) (x / y) v ↔
      (v : ℂ) = normSign E (t / u) := by
  let := (H).comm
  rw [quadraticKappa_pairing_div F E K h₂ τ, ← classSign_boundary F E K hx hy]
  exact ⟨fun h => congrArg Units.val h.symm, fun h => Units.ext h.symm⟩

end Data.SL2EllipticTorus

namespace EllipticSL2

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K) (hl : LocalClasses d)

include hl in
/-- The splitting boundary contributes the sign of `4dst`. -/
theorem splitting_classSign_boundary (s t : Fˣ) {u : Fˣ} {y : NormOneH1 F (Extension d) K}
    (hy : IsNormBoundary F (Extension d) K u y) :
    (Data.SL2EllipticTorus.classSign F (Extension d) K
      (splittingBoundaryClass τ (s * t)) y : ℂ) =
    normWeight d (-1) * normWeight d (s * t : Fˣ) * normSign (Extension d) u := by
  rw [Data.SL2EllipticTorus.classSign_boundary _ _ _ (splittingBoundaryClass_spec τ (s * t)) hy,
    ← normWeight_unit, Units.val_div_eq_div_val, normWeight_div hl, normWeight_unit u,
    ← normWeight_splitting hl]
  rfl

/-- The nonzero coordinate ratio on a matching trace fibre. -/
def orbitalUnit (z : Torus d) (δ : SL(2, F)) (h : Matches z δ) : Fˣ :=
  Units.mk0 (δ.val 0 1 / z.val.val.im) (div_ne_zero ((hl.2 z h.1).1 ⟨δ, h.2⟩).1 h.1)

/-- Evaluate the two-class sign using the splitting scale and the rational orbit. -/
theorem splitting_classSign (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) (h : Matches z δ)
    {y : NormOneH1 F (Extension d) K}
    (hy : IsNormBoundary F (Extension d) K (orbitalUnit hl z δ h) y) :
    (Data.SL2EllipticTorus.classSign F (Extension d) K
      (splittingBoundaryClass τ (s * t)) y : ℂ) =
    normWeight d (-1) * normWeight d (s * t : Fˣ) * classSign z δ := by
  rw [splitting_classSign_boundary τ hl s t hy, ← normWeight_unit, classSign_eq]
  rfl

include hl in
/-- A transporter may instead be compared with any rational GL₂ conjugator. -/
theorem splitting_classSign_of_transporter (ht : TransporterStatement.{0})
    (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) (h : Matches z δ)
    (g : SL(2, K)) (hg : g * Matrix.SpecialLinearGroup.map (algebraMap F K) (embed d z) * g⁻¹ =
      Matrix.SpecialLinearGroup.map (algebraMap F K) δ)
    {y : NormOneH1 F (Extension d) K} (hy : IsTransporterClass F K d g y) :
    (Data.SL2EllipticTorus.classSign F (Extension d) K
      (splittingBoundaryClass τ (s * t)) y : ℂ) =
    normWeight d (-1) * normWeight d (s * t : Fˣ) * classSign z δ := by
  obtain ⟨-, rat, -⟩ := conjugacy.{0,0} F d z h.1
  obtain ⟨b, hb⟩ := (rat δ).mp h.2
  let x : {r : SL(2, F) // r.val.trace = (embed d z).val.trace} := ⟨δ, h.2⟩
  obtain ⟨invClass, -, -, hgeom, hrat⟩ := ht F K d z h.1
  rw [(hgeom x g hg y).mp hy, splitting_classSign_boundary τ hl s t (hrat x b hb).2]
  exact congrArg (_ * ·) (((hl.2 z h.1).1 x).2 b hb).2.symm

open Data.SL2EllipticTorus

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
  [LocallyOfFiniteType a.cover.X.hom] (pin : GaloisPinningData F K a.cover)
  (aData : splitCharacters F K a.torus → Kˣ)
  (i : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d))

local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)
local notation "eT" => quadraticMatchedTorus F (Extension d) K (deg) τ q hq a i
local notation "pH" => torusH1Map F K (a.scToTorus ≫ i.hom)

/-- Construct values of both cohomological factors from witnesses whose images are
the splitting boundary and the boundary of the relative matrix entry. -/
theorem exists_deltaI_mul_deltaIIIOne_of_boundaries
    (γG : affinePoints G (CommAlgCat.of F F)) (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (s t : Fˣ) (z : Torus d) (δ : SL(2, F)) (h : Matches z δ)
    {x y : TorusH1 F K a.scTorus} (hx : IsSplittingClass F K a pin aData x)
    (hy : IsInvariantClass F K a γG γT y)
    (hs : pH x = splittingBoundaryClass τ (s * t))
    (hr : IsNormBoundary F (Extension d) K (orbitalUnit (localStatement.1 F d).1 z δ h) (pH y)) :
    ∃ v w : ℂˣ, IsDeltaIValue F K a pin aData (eT).sT v ∧
      IsDeltaIIIOneValue F K a γG γT (eT).sT w ∧
      (↑(v * w) : ℂ) = normWeight d (-1) * normWeight d (s * t : Fˣ) * classSign z δ := by
  obtain ⟨v, w, hv, hw, hvw⟩ := (quadratic_isDeltaI_mul_isDeltaIIIOne_iff F (Extension d)
    K (deg) τ q hq a pin aData i γG γT _).mpr ⟨x, y, hx, hy, rfl⟩
  refine ⟨v, w, hv, hw, ?_⟩
  rw [hvw, hs]
  exact splitting_classSign τ (localStatement.1 F d).1 s t z δ h hr

end EllipticSL2
end Langlands.Endoscopy
