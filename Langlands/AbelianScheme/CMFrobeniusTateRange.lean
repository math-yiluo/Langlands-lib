import Langlands.AbelianScheme.CMFrobeniusFiniteModel

/-! # Tate intertwiners of the CM factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety
open private intermediateFieldBaseChangeIso_frobenius from
  Langlands.AbelianVariety.FiniteField.RationalTateGenuinePower
open private geometricVirtualIntertwiners_le_range from
  Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius

universe u
set_option quotPrecheck false

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "geom" A:max => (baseChange (baseMap F k)).obj A
local notation "test" => Over.mk (𝟙 (Spec (.of k)))
local notation "π" A:max => endToEnd0 (geom A) (baseChangedFieldFrobenius (L := k) A)
local notation "model" A:max L:max => (baseChange (baseMap F L)).obj A

/-- A power comparison between a rational endomorphism on a geometric
fibre and field Frobenius, retaining the degrees on both sides. -/
structure FrobeniusPowerWitness (p w : ℕ) (A : AbelianScheme (Spec (.of F)))
    (x : End0 (geom A)) where
  b : ℕ
  d : ℕ
  d_pos : 0 < d
  card : Nat.card F = p ^ b
  power : x ^ (b * d) = (π A) ^ (w * d)

namespace FrobeniusPowerWitness

private theorem conjugate_integral {S : Scheme.{u}} {U V : AbelianScheme S}
    (i : U ≅ V) (f : CategoryTheory.End U) :
    rationalIsoConj i (endToEnd0 U f) = endToEnd0 V (i.conj f) := by
  apply End.ext
  exact ((rationalization S).map_conj i f).symm

private theorem conjugate_eq {S : Scheme.{u}} {U V : AbelianScheme S}
    (i : U ≅ V) (f : CategoryTheory.End U) (g : CategoryTheory.End V)
    (h : f.asHom ≫ i.hom = i.hom ≫ g.asHom) :
    rationalIsoConj i (endToEnd0 U f) = endToEnd0 V g := by
  rw [conjugate_integral]
  congr 1
  apply End.ext
  rw [Iso.conj_apply_asHom, h, Iso.inv_hom_id_assoc]

variable {p w : ℕ} {A : AbelianScheme (Spec (.of F))} {x : End0 ((baseChange (Spec.map (CommRingCat.ofHom (algebraMap F k)))).obj A)}
  (H : FrobeniusPowerWitness p w A (k := k) x) (L : IntermediateField F k) [Finite L]

private theorem conjugate_frobenius :
    rationalIsoConj (intermediateFieldBaseChangeIso L A) ((π A) ^ Module.finrank F L) =
      endToEnd0 _ (baseChangedFieldFrobenius (L := k) (model A L)) := by
  rw [← map_pow]
  exact conjugate_eq _ _ _ (intermediateFieldBaseChangeIso_frobenius A L)

include H in
/-- The same comparison after replacing the finite field by an
intermediate finite extension in the geometric field. -/
def extend : FrobeniusPowerWitness p w (model A L) (k := k)
    (rationalIsoConj (intermediateFieldBaseChangeIso L A) x) where
  b := H.b * Module.finrank F L
  d := H.d
  d_pos := H.d_pos
  card := by rw [Module.natCard_eq_pow_finrank (K := F), H.card, pow_mul]
  power := by
    rw [← map_pow, mul_right_comm H.b, pow_mul x, H.power, ← pow_mul,
      mul_comm (w * H.d), pow_mul _ (Module.finrank F L), map_pow, conjugate_frobenius]

variable [IsAlgClosure F k]

set_option backward.isDefEq.respectTransparency.types false in
/-- Matching comparison degrees on two models imply Tate surjectivity on
intertwiners, allowing a change of geometric representative on both sides. -/
theorem intertwiners_le_range {B : AbelianScheme (Spec (.of F))}
    {U : AbelianScheme (Spec (.of k))} (j : U ≅ geom A) (z : End0 U)
    (H₁ : FrobeniusPowerWitness p w A (k := k) (rationalIsoConj j z))
    {Y : AbelianScheme (Spec (.of k))} (i : Y ≅ geom B) (y : End0 Y)
    (G : FrobeniusPowerWitness p w B (k := k) (rationalIsoConj i y))
    (hp : 1 < p) (hw : 0 < w) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) :
    linearIntertwiners (rationalEndAction (test) ℓ U z)
        (rationalEndAction (test) ℓ Y y) ≤
      (extendRationalTateHomMapAt U Y ℓ (test)).range := by
  have hb : H₁.b = G.b := Nat.pow_right_injective hp (H₁.card.symm.trans G.card)
  apply linearIntertwiners_le_range_of_conj (test) ℓ j i z y
  apply geometricVirtualIntertwiners_le_range (k := k) A B ℓ (rationalIsoConj j z) (rationalIsoConj i y) hℓ
    (Nat.mul_pos (Nat.mul_pos hw H₁.d_pos) G.d_pos) (P := X ^ (H₁.b * H₁.d * G.d))
  · rw [map_pow, aeval_X, pow_mul, H₁.power, ← pow_mul]
  · rw [map_pow, aeval_X, hb, mul_right_comm G.b, pow_mul, G.power, ← pow_mul,
      mul_right_comm w]

end FrobeniusPowerWitness

namespace CMFrobeniusPowerFactor

variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [Field M] [NumberField M] [IsCMField M]
  {r : ℕ} {g : M} (W : CMFrobeniusPowerFactor p r g)
  [IsAlgClosure F k] [CharP k p]

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

set_option backward.isDefEq.respectTransparency.types false in
/-- A CM Frobenius comparison on the source suffices for all Tate
intertwiners with a virtual target whose field action contains the centre. -/
theorem intertwiners_le_range
    (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0)
    (hφ : φ = Scheme.iterateFrobenius (Spec (CommRingCat.of k)) hp.out hS r)
    {Y : AbelianScheme (Spec (.of k))} (v : loc ((baseChange φ).obj Y) ≅ loc Y)
    (ρ : M →+* End0 Y) (hρ : Function.Injective ρ)
    (hcen : ∀ x : End0 Y, x ∈ Subalgebra.center ℚ (End0 Y) → x ∈ ρ.range)
    (hg : ρ g = endPToEnd0 p Y (virtualFrobeniusP φ hS r hφ v))
    (hr : 0 < r) (A : AbelianScheme (Spec (.of F))) (x : End0 (geom A))
    (H : FrobeniusPowerWitness p (r * W.s) A (k := k) x)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    linearIntertwiners (rationalEndAction (test) ℓ (geom A) x)
        (rationalEndAction (test) ℓ Y (ρ (W.π : M))) ≤
      (extendRationalTateHomMapAt (geom A) Y ℓ (test)).range := by
  obtain ⟨L, hL, _, B, ⟨i⟩⟩ := exists_finiteFieldModel F Y ∅
  let _ : Finite L := hL
  let _ : CharP L p := (Algebra.charP_iff L k p).mpr inferInstance
  let _ : IsAlgClosure L k := ⟨IsAlgClosure.isAlgClosed F,
    Algebra.IsAlgebraic.tower_top (K := F) L⟩
  let H₁ := H.extend L
  obtain ⟨t, ht, ht'⟩ := W.exists_power_eq_on_model φ hS hφ v ρ hρ hcen hg hr B i
    H₁.card (ringChar.eq L p)
  have G : FrobeniusPowerWitness p (r * W.s) B (k := k) (rationalIsoConj i (ρ (W.π : M))) :=
    ⟨H₁.b, t, ht, H₁.card, by rw [← map_pow, ← map_pow]; exact ht'⟩
  have hℓL : (ℓ : L) ≠ 0 := by
    rw [← map_natCast (algebraMap L k)] at hℓ
    exact fun h => hℓ (by rw [h, map_zero])
  exact FrobeniusPowerWitness.intertwiners_le_range (intermediateFieldBaseChangeIso L A) x H₁
    i _ G hp.out.one_lt (Nat.mul_pos hr W.positive) ℓ hℓL

end CMFrobeniusPowerFactor
end Langlands.AbelianScheme
