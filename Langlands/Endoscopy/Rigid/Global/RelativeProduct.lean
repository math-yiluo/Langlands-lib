import Langlands.Endoscopy.Rigid.Global.RelativePairing
import Langlands.Endoscopy.Rigid.Global.WhittakerReference

/-! # From the relative torus comparison to the classical adelic factor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open Stabilization.Elliptic TransferFactor TransferFactor.Global Langlands.Global
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u

variable {F : Type} [Field F] [NumberField F] {W : LocalExtensions F} {v : Place F}

/-- A quasi-split evaluation multiplied by the inverse torus pairing. -/
def PairingInput.term (A : PairingInput W v) (hW : W.IsCanonical) (z : ℂ) : ℂ :=
  z * ((A.value hW)⁻¹ : ℂˣ).val

variable {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
  {V : Type u} [Group V] [TopologicalSpace V]
  {Vv : Places F → Type} [∀ v, Group (Vv v)] [∀ v, TopologicalSpace (Vv v)]
  {p : LiftedTwist F G G₀} [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
  {Q : TransferData F G₀ H V Vv} {i : Embeddings F}
  {γH γ₀ : Lie.AffinePoints H F} {δ δ₀ : AdelicGroupPoints F G}
  {a : PairData p Q i γH δ} {b : PairData p Q i γ₀ δ₀}

/-- At a place the two quasi-split evaluations use a common normalization
and the two lifted invariants compare on the classical relative torus. -/
def RelativeEvaluation (m : RelativeData a b) (A B : PairingInput W v) (α β : ℂ) : Prop :=
  Nonempty (RelativePairing A B i m.κ (m.x v)) ∧
    ∃ ε : ℂˣ, α = ε.val * a.part v ∧ β = ε.val * b.part v

variable {m : RelativeData a b} {A B : PairingInput W v} {α β : ℂ}

theorem RelativeEvaluation.term_eq (h : RelativeEvaluation m A B α β) (hW : W.IsCanonical)
    (hb : b.part v ≠ 0) : A.term hW α = B.term hW β * m.factor v := by
  obtain ⟨⟨t⟩, ε, rfl, rfl⟩ := h
  have e := t.value_eq hW m.r.quotient.isTorus (m.pairing v)
  rw [PairingInput.term, PairingInput.term, e, RelativeData.factor, mul_inv_rev,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  have hz := (m.z v).ne_zero
  field_simp

private theorem variation_vanishes : TorusVariationVanishingStatement := by
  intro k _ _ J a _ y hy κ
  exact TorusVariationProof.hasAdelicTorusValue_of_isTorusVariation globalTorusTateNakayama
    adelicTorusLocalization adelicTorusLocalCompatibility a y hy κ

/-- Nonvanishing of each of the four-term products follows from its global normalization. -/
theorem part_ne_zero (hnat : AdelicTorusNaturalityStatement) (hQ : IsRealization p Q)
    (a : PairData p Q i γH δ) (v : Place F) : a.part v ≠ 0 := by
  have h := (globalProduct globalTorusTateNakayama TransferFactor.Global.torusLocalization
    hnat variation_vanishes adelicOrbit adelicIndependence adelicPairing rootProduct torusProduct
    p Q hQ).1 a
  exact fun hz => one_ne_zero (h.2.symm.trans (finprod_eq_zero a.part v hz h.1))

/-- The same relative presentation and the same reference value determine
the local result even if the classes and their dual lifts vary. -/
theorem RelativeEvaluation.term_congr (h : RelativeEvaluation m A B α β) (hW : W.IsCanonical)
    (hnat : AdelicTorusNaturalityStatement) (hQ : IsRealization p Q)
    {A' B' : PairingInput W v} {α' β' : ℂ} (h' : RelativeEvaluation m A' B' α' β')
    (he : B.term hW β = B'.term hW β') : A.term hW α = A'.term hW α' := by
  have hb := part_ne_zero hnat hQ b v
  rw [h.term_eq hW hb, h'.term_eq hW hb, he]

/-- Pointwise comparison with a normalized rational reference suffices for
finite support and the product formula on this adelic pair. -/
theorem relative_product (hnat : AdelicTorusNaturalityStatement) (hQ : IsRealization p Q)
    (hW : W.IsCanonical) (r : TransferFactor.Global.Reference p Q)
    {b₀ : PairData p Q i r.γH (TransferFactor.Global.diagonal F G r.γG)} (m : RelativeData a b₀)
    {f g : Place F → ℂ} (hg : HasFiniteProduct g 1)
    (h : ∀ v, ∃ (A B : PairingInput W v) (α β : ℂ), RelativeEvaluation m A B α β ∧
      f v = A.term hW α ∧ g v = B.term hW β) :
    HasFiniteProduct f (deltaA p Q γH δ) := by
  have he : f = fun v => g v * m.factor v := by
    funext v
    obtain ⟨A, B, α, β, ht, hf, hb⟩ := h v
    rw [hf, hb, ht.term_eq hW (part_ne_zero hnat hQ b₀ v)]
  have hm := (globalProduct globalTorusTateNakayama TransferFactor.Global.torusLocalization
    hnat variation_vanishes adelicOrbit adelicIndependence adelicPairing rootProduct torusProduct
    p Q hQ).2.1 a b₀ m
  have hr := (adelicIndependence globalTorusTateNakayama hnat variation_vanishes
    adelicOrbit p Q hQ).2.2.2.2.1 r γH δ
  rw [he, hr, deltaWith]
  simpa only [one_mul] using hg.mul hm

omit [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom] in
/-- Off the classical image locus the zero of one local factor suffices,
provided the family has finite multiplicative support. -/
theorem product_of_not_image (hδ : ¬ IsAdelicImage p Q γH δ) {f : Place F → ℂ}
    (hf : f.HasFiniteMulSupport) (hz : ∃ v, f v = 0) :
    HasFiniteProduct f (deltaA p Q γH δ) := by
  obtain ⟨w, hw⟩ := hz
  rw [deltaA_of_not_image p Q γH δ hδ]
  exact ⟨hf, finprod_eq_zero f w hw hf⟩

end Langlands.Endoscopy.Rigid.Global
