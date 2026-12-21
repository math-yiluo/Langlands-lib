import Langlands.Endoscopy.Data.SL2CorootRestriction
import Langlands.Endoscopy.Data.SplittingPairing

/-! # A comparison of two cohomology classes for elliptic SL₂ transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj Classical

universe u v

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "κ" => quadraticKappa F E K h₂ τ

/-- The sign detecting equality of two classes on the norm-one torus. -/
def classSign (x y : TorusH1 F K H) : ℂˣ := if x = y then 1 else -1

/-- Evaluation against the unique nontrivial fixed point distinguishes all classes. -/
theorem quadraticKappa_pairing_div (x y : TorusH1 F K H) (v : ℂˣ) :
    letI := (H).comm
    HasTorusValue F K H (κ) (x / y) v ↔ classSign F E K x y = v := by
  let := (H).comm
  have hH : IsTorus (H).toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  obtain ⟨⟨hfin, -, -, d, hd, -⟩, -⟩ := torusDuality F K H hH
  let χ := d (component (torusAction F K H) (κ))
  have hinj : Function.Injective χ := by
    intro a b hab
    have : NeZero ((Monoid.exponent (TorusH1 F K H) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    apply (CommGroup.forall_apply_eq_apply_iff (TorusH1 F K H) (M := ℂ)).mp
    intro ψ
    obtain ⟨c, rfl⟩ := d.surjective ψ
    have hs : Function.Surjective (component (torusAction F K H)) := QuotientGroup.mk'_surjective _
    obtain ⟨ξ, rfl⟩ := hs c
    rcases quadraticKappa_cases F E K h₂ τ ξ with h | h
    · rw [h, map_one, map_one]; rfl
    · rw [h]; exact hab
  have hval : χ (x / y) = classSign F E K x y := by
    unfold classSign
    split_ifs with h
    · rw [div_eq_one.mpr h, map_one]
    · have hv : HasTorusValue F K H (κ) (x / y) (χ (x / y)) := (hd _ _ _).mp rfl
      have hi : χ (x / y) = (χ (x / y))⁻¹ := (hd _ _ _).mpr
        ((quadraticKappa_pairing_inv F E K h₂ τ _ _).mpr hv)
      have hs : χ (x / y) ^ 2 = 1 := by rw [sq, ← eq_inv_iff_mul_eq_one]; exact hi
      have hc : (χ (x / y) : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with he | he
      · exact False.elim (h (div_eq_one.mp (hinj ((Units.ext he).trans (map_one χ).symm))))
      · exact Units.ext he
  exact (hd _ _ _).symm.trans (iff_of_eq (congrArg (· = v) hval))

variable {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
  [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
  (aData : splitCharacters F K a.torus → Kˣ)
  (i : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

local notation "eT" => quadraticMatchedTorus F E K h₂ τ q hq a i
local notation "pH" => torusH1Map F K (a.scToTorus ≫ i.hom)

theorem quadratic_isDeltaIValue_iff (v : ℂˣ) :
    IsDeltaIValue F K a d aData (eT).sT v ↔
      ∃ x : TorusH1 F K a.scTorus, IsSplittingClass F K a d aData x ∧
        HasTorusValue F K H (κ) (pH x) v := by
  rw [(eT).isDeltaIValue_iff F K a d aData
    (fun y => quadraticMatchedTorus_killsCenter F E K h₂ τ q hq a i (a.corootMap K y))
    q.toMonoidHom hq (quadraticMatchedTorus_realizes F E K h₂ τ q hq a i)]
  exact exists_congr fun x => and_congr_right'
    (quadraticScRestriction_pairing F E K h₂ τ q hq a i x v)

/-- The cohomological product is `1` for equal images of the two classes, `−1` otherwise. -/
theorem quadratic_isDeltaI_mul_isDeltaIIIOne_iff (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (v : ℂˣ) :
    (∃ u w : ℂˣ, IsDeltaIValue F K a d aData (eT).sT u ∧
      IsDeltaIIIOneValue F K a γG γT (eT).sT w ∧ u * w = v) ↔
    ∃ x y : TorusH1 F K a.scTorus, IsSplittingClass F K a d aData x ∧
      IsInvariantClass F K a γG γT y ∧ classSign F E K (pH x) (pH y) = v := by
  rw [(eT).isDeltaI_mul_isDeltaIIIOne_iff F K a d aData
    (fun y => quadraticMatchedTorus_killsCenter F E K h₂ τ q hq a i (a.corootMap K y))
    q.toMonoidHom hq (quadraticMatchedTorus_realizes F E K h₂ τ q hq a i)]
  refine exists_congr fun x => exists_congr fun y => and_congr_right' (and_congr_right' ?_)
  refine (quadraticScRestriction_pairing F E K h₂ τ q hq a i (x / y) v).trans ?_
  let := (H).comm
  rw [map_div]
  exact quadraticKappa_pairing_div F E K h₂ τ _ _ v

end Langlands.Endoscopy.Data.SL2EllipticTorus
