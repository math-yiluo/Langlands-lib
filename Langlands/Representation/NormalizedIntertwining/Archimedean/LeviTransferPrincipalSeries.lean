import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction

/-!
# Transfers into principal series

Let `F = ℝ` or `ℂ`, `B` a block shape of `N`, and characters `χ` of the positions of
`GL_N(F)` and `χb i` of the positions of the block `i`, related by
`χ_{(i, a)} = χb_{i, a} · |·|_F^{s_i}`. For transfer data whose target spaces `V_i` lie in the
block principal series `PS(χb_i)`, the transfer `Ψ(h)` of a function `h` of the source lies
in the principal series `PS(χ)` of `GL_N(F)`, and is `K`-finite. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
variable {χb : ∀ _ : Fin B.length, ℕ → Fˣ → ℂ}

/-- Functions in the span of products of block principal-series functions transform under the
Borel subgroup of the Levi by the product of the block principal-series characters. -/
theorem leviSpan_principalSeries_borel {φ : B.Levi F → ℂ}
    (hφ : φ ∈ leviSpan fun i => principalSeries F (B.size i) (χb i))
    (e : ∀ j : Fin B.length, Fin (B.size j) → Fˣ) {u : B.Levi F}
    (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F) (m : B.Levi F) :
    φ ((fun j => Iwasawa.diagonalUnits (e j) * u j) * m) =
      (∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j)) * φ m := by
  refine leviSpan_induction
    (p := fun φ => φ ((fun j => Iwasawa.diagonalUnits (e j) * u j) * m) =
      (∏ j, principalSeriesCharacter F (B.size j) (χb j) (e j)) * φ m)
    (fun w hw => ?_) (by simp) (fun φ ψ h1 h2 => by simp only [Pi.add_apply, h1, h2]; ring)
    (fun c φ h => by simp only [Pi.smul_apply, smul_eq_mul, h]; ring) hφ
  simp only [prodFun, Pi.mul_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (hw j).2 (e j) ⟨u j, hu j⟩ (m j)

namespace TransferData

variable {s : Fin B.length → ℂ}
  {V : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
  (D : TransferData F B s V) (κ : CompactFactor F N)

/-- **Transfers into principal series.** If the target spaces lie in the block principal
series, `Ψ` maps the source into `PS(χ)`. -/
theorem transfer_mem_principalSeries {χ : ℕ → Fˣ → ℂ}
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (hVPS : ∀ i, V i ≤ principalSeries F (B.size i) (χb i))
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    D.transfer κ h ∈ principalSeries F N χ := by
  refine mem_principalSeries_of_slice hχ (D.transfer_smooth κ hh)
    (fun u hu g => D.transfer_unipotent κ hh hu g) fun g e u hu => ?_
  have hmem := D.transfer_slice_mem_of κ (V' := fun i => principalSeries F (B.size i) (χb i))
    hVPS (fun i t v hv => rightTranslation_mem_principalSeries (χb i) hv t) hh g
  have h1 := leviSpan_principalSeries_borel hmem e hu 1
  rwa [mul_one] at h1

/-- The right `K`-translates of `Ψ(h)` span a finite-dimensional space. -/
theorem finiteDimensional_transfer_translates {h : Langlands.GeneralLinear N F → ℂ}
    (hh : h ∈ D.S) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F)
        (D.transfer κ h))) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) h)) := D.finite h hh
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range
    fun k : unitaryCompact F N => Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
      (k : Langlands.GeneralLinear N F) h)).map (D.transfer κ)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, D.transfer_rightTranslation κ hh k.2⟩

/-- `Ψ(h)` lies in the `K`-finite functions of every space containing it. -/
theorem transfer_mem_kFiniteFunctions {W : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)}
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) (hW : D.transfer κ h ∈ W) :
    D.transfer κ h ∈ kFiniteFunctions W (unitaryCompact F N) := by
  refine Submodule.mem_inf.mpr ⟨hW, ?_⟩
  rw [mem_kFiniteVectors_iff]
  exact D.finiteDimensional_transfer_translates κ hh

end TransferData

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
