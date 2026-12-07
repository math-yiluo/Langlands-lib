import Langlands.BaseChange.CyclicRotationVanishing
import Langlands.BaseChange.ParabolicConjugateParahoric

/-! # Waldspurger's lemma V 7 for integer exponents prime to `e`

`CyclicRotationVanishing` proves Waldspurger's lemma V 7 for natural exponents `d` prime to `e`.
This module extends it to every integer `d` prime to `e`. Since `ζ^{m+1}` is the scalar matrix
`ϖ`, the coset `ζ^{s(d + eN)} I_{α^e}` is the translate of `ζ^{sd} I_{α^e}` by the central element
`ϖ^N`. Translating by a central element commutes with conjugation, so it carries
`ε`-variant distributions to `ε`-variant distributions. See the paired Markdown.
-/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution

namespace Langlands.BaseChange

universe u

namespace CyclicRotationVanishingInteger

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π) (m : ℕ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The powers `ζ^{(m+1) N} = ϖ^N` are central in `GL_{m+1}(F)`. -/
theorem iwahoriRotation_pow_mul_card_commute (N : ℕ) (g : GL (Fin (m + 1)) F) :
    iwahoriRotation hπ m ^ ((m + 1) * N) * g = g * iwahoriRotation hπ m ^ ((m + 1) * N) := by
  rw [pow_mul, ParabolicConjugateParahoric.iwahoriRotation_pow_card_eq_scalar hπ m, ← map_pow]
  exact ParabolicConjugateParahoric.scalar_mul_comm _ g

/-- Left translation by a central element commutes with conjugation. -/
theorem pullback_conj_leftTranslate {c : GL (Fin (m + 1)) F} (hc : ∀ g, c * g = g * c)
    (g : GL (Fin (m + 1)) F) (φ : SchwartzBruhat (GL (Fin (m + 1)) F)) :
    Hecke.TestFunction.pullback (conjugationHomeomorph g)
        (Hecke.TestFunction.leftTranslate c φ) =
      Hecke.TestFunction.leftTranslate c
        (Hecke.TestFunction.pullback (conjugationHomeomorph g) φ) := by
  apply Subtype.ext
  funext x
  change φ (c⁻¹ * (g * x * g⁻¹)) = φ (g * (c⁻¹ * x) * g⁻¹)
  have hc' : c⁻¹ * g = g * c⁻¹ := by
    calc c⁻¹ * g = c⁻¹ * (g * c) * c⁻¹ := by group
      _ = c⁻¹ * (c * g) * c⁻¹ := by rw [hc]
      _ = g * c⁻¹ := by group
  have hx : c⁻¹ * (g * x * g⁻¹) = g * (c⁻¹ * x) * g⁻¹ := by
    calc c⁻¹ * (g * x * g⁻¹) = c⁻¹ * g * x * g⁻¹ := by group
      _ = g * (c⁻¹ * x) * g⁻¹ := by rw [hc']; group
  rw [hx]

end CyclicRotationVanishingInteger

open CyclicRotationVanishingInteger

/-- **Waldspurger's lemma V 7** for integer exponents prime to `e`. Let `m + 1 = e s`, `α` a block
shape of `s`, `d` an integer prime to `e`, `ε` an unramified character of `F^×`, and `D` a
distribution on `GL_{m+1}(F)` with `D(f(g · g⁻¹)) = ε(det g) D(f)`. If `ε(ϖ)^{α_1 + ⋯ + α_i} ≠ 1`
for some `i`, then `D` vanishes on the characteristic function of `ζ^{sd} I_{α^e}`. -/
def CyclicRotationVanishingIntegerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : 𝒪[F]) (hπ : Irreducible π) (m s e : ℕ) (hN : e * s = m + 1) (α : BlockShape s) (d : ℤ),
    IsCoprime d (e : ℤ) →
    ∀ ε : Fˣ →* ℂˣ, (∀ u : Fˣ, valuation F (u : F) = 1 → ε u = 1) →
    (∃ i ≤ α.length, (ε (Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)) : ℂ) ^ α.startN i ≠ 1) →
    ∀ D : Distribution (GL (Fin (m + 1)) F),
      (∀ (g : GL (Fin (m + 1)) F) (f : SchwartzBruhat (GL (Fin (m + 1)) F)),
        D (Hecke.TestFunction.pullback (conjugationHomeomorph g) f) =
          (ε (Matrix.GeneralLinearGroup.det g) : ℂ) * D f) →
    ∀ f : SchwartzBruhat (GL (Fin (m + 1)) F),
      (∀ x, f x = SubfieldOrbitalDescent.rotationCosetIndicator hπ (repeatShape α e (m + 1) hN)
        ((s : ℤ) * d) x) →
      D f = 0

theorem cyclicRotationVanishingInteger : CyclicRotationVanishingIntegerStatement.{u} := by
  intro F _ _ _ _ π hπ m s e hN α d hd ε hε hεπ D hD f hf
  set N := d.natAbs with hNdef
  have hd'nonneg : 0 ≤ d + (e : ℤ) * N := by
    have he : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
    have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he
    have h2 : -d ≤ (N : ℤ) := by
      rw [hNdef, Int.natCast_natAbs]
      exact neg_le_abs d
    have h3 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    nlinarith
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = d + (e : ℤ) * N :=
    ⟨(d + (e : ℤ) * N).toNat, Int.toNat_of_nonneg hd'nonneg⟩
  have hcop : Nat.Coprime d' e := by
    rw [← Nat.isCoprime_iff_coprime, hd']
    exact hd.add_mul_left_left _
  set z := iwahoriRotation hπ m with hz
  set c := z ^ ((m + 1) * N) with hcdef
  have hc : ∀ g, c * g = g * c := iwahoriRotation_pow_mul_card_commute hπ m N
  have hcinv : ∀ g, c⁻¹ * g = g * c⁻¹ := by
    intro g
    calc c⁻¹ * g = c⁻¹ * (g * c) * c⁻¹ := by group
      _ = c⁻¹ * (c * g) * c⁻¹ := by rw [hc]
      _ = g * c⁻¹ := by group
  let D' : Distribution (GL (Fin (m + 1)) F) :=
    D ∘ₗ (Hecke.TestFunction.leftTranslate c⁻¹).toLinearMap
  have hD' : ∀ (g : GL (Fin (m + 1)) F) (φ : SchwartzBruhat (GL (Fin (m + 1)) F)),
      D' (Hecke.TestFunction.pullback (conjugationHomeomorph g) φ) =
        (ε (Matrix.GeneralLinearGroup.det g) : ℂ) * D' φ := by
    intro g φ
    change D (Hecke.TestFunction.leftTranslate c⁻¹
        (Hecke.TestFunction.pullback (conjugationHomeomorph g) φ)) =
      _ * D (Hecke.TestFunction.leftTranslate c⁻¹ φ)
    rw [← pullback_conj_leftTranslate m hcinv, hD]
  -- the translate of `f` by `c` is the characteristic function for the exponent `d'`
  have hexp : ((s * d' : ℕ) : ℤ) = (s : ℤ) * d + (((m + 1) * N : ℕ) : ℤ) := by
    have hN' : ((m + 1 : ℕ) : ℤ) = (e : ℤ) * s := by exact_mod_cast hN.symm
    push_cast
    rw [hd']
    push_cast at hN'
    rw [hN']
    ring
  have hzexp : z ^ ((s * d' : ℕ) : ℤ) = z ^ ((s : ℤ) * d) * c := by
    rw [hexp, _root_.zpow_add, zpow_natCast]
  let φ := Hecke.TestFunction.leftTranslate c f
  have hφ : ∀ x, φ x = SubfieldOrbitalDescent.rotationCosetIndicator hπ
      (repeatShape α e (m + 1) hN) ((s * d' : ℕ) : ℤ) x := by
    intro x
    change f (c⁻¹ * x) = _
    rw [hf]
    unfold SubfieldOrbitalDescent.rotationCosetIndicator
    rw [← hz, hzexp]
    have : (z ^ ((s : ℤ) * d))⁻¹ * (c⁻¹ * x) = (z ^ ((s : ℤ) * d) * c)⁻¹ * x := by
      rw [_root_.mul_inv_rev, hcinv (z ^ ((s : ℤ) * d))⁻¹, mul_assoc]
    rw [this]
  have h0 := cyclicRotationVanishing F π hπ m s e hN α d' hcop ε hε hεπ D' hD' φ hφ
  have hback : Hecke.TestFunction.leftTranslate c⁻¹ φ = f := by
    apply Subtype.ext
    funext x
    change f (c⁻¹ * (c⁻¹⁻¹ * x)) = f x
    rw [inv_inv, inv_mul_cancel_left]
  change D (Hecke.TestFunction.leftTranslate c⁻¹ φ) = 0 at h0
  rwa [hback] at h0

end Langlands.BaseChange
