import Langlands.Endoscopy.EllipticSL2.TateRoot
import Langlands.Endoscopy.EllipticSL2.UpperPresentation
import Langlands.Endoscopy.EllipticSL2.Transfer
import Langlands.Endoscopy.TransferFactor.SL2Proof

/-! # The ordinary product from the two Tate characters for elliptic SL₂ -/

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
  (v : AbsoluteValue F ℝ) (t : Fˣ)

/-- The ordinary factor including the full discriminant, evaluated on the section
of the root cover by the quadratic Tate character. -/
def tateDeltaZero (K : Type) [Field K] [Algebra F K] [IsSepClosure F K]
    (hl : LocalClasses d) (v : AbsoluteValue F ℝ) (t : Fˣ) (z : Torus d) (δ : SL(2, F)) : ℂ :=
  tateRoot K hl t (rootSection d z) δ * rootFactor v δ

include τ in
theorem tateDeltaZero_lift (p : rootCover d) (δ : SL(2, F)) :
    tateDeltaZero K hl v t (rootProjection d p) δ =
      tateRoot K hl t p δ * (tateCharacter (K := K) hl (liftClass p) : ℂ) * rootFactor v δ := by
  rw [tateDeltaZero, tateRoot_eq τ, tateRoot_eq τ, tateCharacter_liftClass,
    genuine_eval hl (pinnedRoot_genuine hl t δ) p,
    mul_assoc _ (↑(liftSign hl p) : ℂ) (↑(liftSign hl p) : ℂ),
    ← sq, liftSign_sq, mul_one]

include τ in
theorem tateDeltaZero_classical {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    {θ : Torus d →* ℂˣ} (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (s : Fˣ) (z : Torus d) (δ : SL(2, F)) :
    tateDeltaZero K hl v t z δ = pinnedClassical χ θ s t z δ * rootFactor v δ := by
  have h := pinnedRoot_comparison hl hχ hθ s t (rootSection d z) δ
  rw [rootProjection_section, liftSign_section, Units.val_one, mul_one] at h
  rw [tateDeltaZero, tateRoot_eq τ, h]

theorem tateDeltaZero_auxiliary (ρ : (Extension d)ˣ →* ℂˣ) (r : auxiliaryPullback d) (δ : SL(2, F)) :
    tateDeltaZero K hl v t (hilbertMap d r.val.1) δ * (ρ r.val.1 : ℂ) =
      (auxiliaryComparison ρ hl (tateRootFunction τ hl t δ)).val r.val.1 * rootFactor v δ := by
  rw [show hilbertMap d r.val.1 = rootProjection d r.val.2 from r.property,
    tateDeltaZero_lift τ, tateRoot_auxiliary, Units.val_mul]
  ring

include τ in
theorem tateDeltaZero_whittaker {L : ℂ} (hL : L ^ 2 = normWeight d (-1))
    (z : Torus d) (δ : SL(2, F)) :
    L⁻¹ * tateDeltaZero K hl v t z δ = normWeight d (t : F) * factor v L z δ := by
  have h := whittakerRoot_mul_rootFactor hl v hL t (rootSection d z) δ
  rw [genuineEquiv_apply, rootProjection_section, liftSign_section, Units.val_one, mul_one,
    whittakerRoot, mul_assoc] at h
  rw [tateDeltaZero, tateRoot_eq τ, h]

section Classical
variable {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {C : SL2.Choice d W} {χ : (Extension d)ˣ →* ℂˣ} {s : Fˣ}
  (hχ : IsChi d χ) (hc : SL2.IsChoice C χ s) (hco : SL2.CocycleLaw C) (hb : SL2.BaseChange C)

include τ hχ hc hco hb in
/-- Equality with the five-term product in eigenvalue coordinates, including its
zero extension. The χ-data and the `a`-datum may be chosen independently
of the lift used to evaluate `tateDeltaZero`. -/
theorem tateDeltaZero_ls (z : Torus d) (δ : SL(2, F)) :
    tateDeltaZero K hl v t z δ = SL2.deltaZero C v t z δ := by
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq (normWeight d (-1)) zero_lt_two
  have hp := sl2Transfer C χ s hl hχ hc hco hb
  obtain ⟨hs, h⟩ := hp.2 v L hL t
  rw [tateDeltaZero_classical τ hl v t hχ ((hχ.comparison_iff _).mpr rfl) s]
  by_cases hm : Matches z δ
  · obtain ⟨hii, hiv⟩ := (h z δ).1 hm
    rw [SL2.deltaZero, ite_eq_left hm, hs, hii, hiv, (hp.1 z).2, pinnedClassical, dite_eq_left hm]
    ring
  · rw [SL2.deltaZero, ite_eq_right hm, pinnedClassical, dite_eq_right hm, zero_mul]

include hχ hco hb in
/-- For the `a`-datum of a representative, identify each of the first two
classical terms and the contribution of ΔII together with ΔIII₂. -/
theorem tateDeltaZero_ls_terms {p : rootCover d} {x : (Extension d)ˣ} {δ : SL(2, F)}
    (hx : QuotientGroup.mk x = p.val.2) (hm : Matches (rootProjection d p) δ)
    (hc' : SL2.IsChoice C χ (rootScale hx hm.1)) :
    let z := rootProjection d p
    let r := TransferFactor.deltaII C.ρ SL2.roots ∅ C.a C.chi (SL2.point z)
    SL2.splittingSign C t = (splittingValue τ (rootScale hx hm.1 * t) : ℂ) ∧
      r = (rootChi hχ p : ℂ) ∧
      r * (SL2.torusTerm C z : ℂ) = (tateCharacter (K := K) hl (liftClass p) : ℂ) ∧
      (deltaIV v SL2.roots ∅ (SL2.point z) : ℂ) = rootFactor v δ := by
  intro z r
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq (normWeight d (-1)) zero_lt_two
  have hp := sl2Transfer C χ (rootScale hx hm.1) hl hχ hc' hco hb
  obtain ⟨hs, h⟩ := hp.2 v L hL t
  have hr : r = (rootChi hχ p : ℂ) :=
    ((h z δ).1 hm).1.trans (congrArg Units.val (deltaII_of_representative hχ hx hm.1))
  refine ⟨?_, hr, ?_, ((h z δ).1 hm).2⟩
  · rw [hs, splittingValue_eq τ hl, normWeight_splitting hl]
    rfl
  · rw [hr, (hp.1 z).2, tateCharacter_liftClass,
      ← rootChi_comparison hl hχ ((hχ.comparison_iff _).mpr rfl), MonoidHom.mul_apply, Units.val_mul]
    rfl

variable [TopologicalSpace F] {u : Fˣ} (f : SL(2, F) → ℂ) (L : ℂ) (m : RegularMeasures d u)

include τ in
theorem transfers_iff_tateDeltaZero (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0,
      g z = orbitSum (m z hz) f (fun δ => L⁻¹ * tateDeltaZero K hl v t z δ) := by
  unfold Transfers
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have he := orbitSum_scale (m z hz) f (factor v L z)
    (fun δ => L⁻¹ * tateDeltaZero K hl v t z δ) (normWeight d (t : F)) (fun δ => by
      rw [tateDeltaZero_whittaker τ hl v t hL, mul_comm])
  rw [he, mul_comm]

include τ hχ hc hco hb hl in
theorem transfers_iff_ls (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ z : Torus d, ∀ hz : z.val.val.im ≠ 0,
      g z = orbitSum (m z hz) f (fun δ => L⁻¹ * SL2.deltaZero C v t z δ) := by
  rw [transfers_iff_tateDeltaZero τ hl v t f L m hL]
  simp only [tateDeltaZero_ls τ hl v t hχ hc hco hb]

end Classical

section Classes
variable [CharZero K] {p : rootCover d} {x : (Extension d)ˣ} {δ : SL(2, F)}

local notation "H" => schemeTorus d
local notation "ch" => ellipticChoice F d
local notation "pushH" => torusH1Map F K (AlgebraicFundamentalGroup.Choice.scToTorus (ch))
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

attribute [local instance] coverAffine coverSmooth

/-- Exhibit actual splitting and transporter classes whose projected quotient is the
pinned class for the specified lift. -/
theorem pinnedClass_from_invariants (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ) :
    letI := (H).comm
    let P := upperPresentation τ t
    let a := orientedADatum τ (rootScale hx h.1) P.orientation
    ∃ X Y : TorusH1 F K (ch).scTorus,
      IsSplittingClass F K (ch) P.pin a X ∧
      IsInvariantClass F K (ch) (matrixPoint δ) (torusPoint (rootProjection d p)) Y ∧
      pushH X / pushH Y = pinnedClass hl t h := by
  let := (H).comm
  intro P a
  obtain ⟨X, hX, hs⟩ := (P.presentation (rootScale hx h.1)).exists_class τ _ t P.pin a
  obtain ⟨Y, hY, ho⟩ := (invariant_image_iff τ hl _ _ h _).mpr rfl
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [hs, ho]
  exact rootBoundary_eq_pinnedClass τ hl t hx h

universe w
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)

local notation "eT" => quadraticMatchedTorus F (Extension d) K (deg) τ q hq (ch) (Iso.refl (H))

theorem tateDeltaZero_from_values (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ) :
    let P := upperPresentation τ t
    let a := orientedADatum τ (rootScale hx h.1) P.orientation
    ∃ b c : ℂˣ, IsDeltaIValue F K (ch) P.pin a (eT).sT b ∧
      IsDeltaIIIOneValue F K (ch) (matrixPoint δ) (torusPoint (rootProjection d p)) (eT).sT c ∧
      tateDeltaZero K hl v t (rootProjection d p) δ =
        (↑(b * c) : ℂ) * (tateCharacter (K := K) hl (liftClass p) : ℂ) * rootFactor v δ := by
  intro P a
  obtain ⟨hb, c, ⟨hc, he⟩, -⟩ := P.lift_factors q hq hx h
  refine ⟨_, c, hb, hc, ?_⟩
  rw [tateDeltaZero_lift τ, tateRoot_eq τ, he]

end Classes
end Langlands.Endoscopy.EllipticSL2
