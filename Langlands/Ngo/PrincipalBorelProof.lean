import Langlands.Ngo.PrincipalDecomposition
import Langlands.Ngo.PrincipalBorelIdentificationProof
import Langlands.Ngo.PrincipalGradingProof
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # The positive Borel as a direct sum for the principal action -/

universe u v

namespace Langlands.Algebra.IsGradedSl2

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ}

/-- Lowering on the positive degrees is injective and its image complements the
highest vectors in the nonnegative degrees. -/
theorem positive_splitting (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) :
    let P := ⨆ i : ℕ, A ((i : ℤ) + 1)
    P.map F ⊔ LinearMap.ker E = (⨆ i : ℕ, A i) ∧
    Disjoint (P.map F) (LinearMap.ker E) ∧ Disjoint P (LinearMap.ker F) := by
  intro P
  have hEF : Disjoint P (LinearMap.ker (E.comp F)) := by
    apply Submodule.disjoint_ker_of_finrank_le
    apply Submodule.finrank_mono
    unfold P
    rw [Submodule.map_iSup]
    refine iSup_mono fun i x hx ↦ ?_
    obtain ⟨y, hy, heq⟩ := h.exists_raise_lower_eq hc (by omega : 0 < (i : ℤ) + 1) hx
    exact ⟨y, hy, heq⟩
  refine ⟨?_, Submodule.disjoint_def.mpr ?_, hEF.mono_right ?_⟩
  · unfold P
    rw [Submodule.map_iSup, h.ker_raise_eq_iSup hc, ← iSup_sup_eq]
    exact iSup_congr fun i ↦ (h.splitting hc (Int.natCast_nonneg i)).1
  · rintro _ ⟨x, hx, rfl⟩ hz
    rw [Submodule.disjoint_def.mp hEF x hx hz, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

/-- The dimension of the highest vector space in a nonnegative degree is the drop
in dimension from that degree to the next. -/
theorem finrank_grade_kernel_add (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) {n : ℤ} (hn : 0 ≤ n) :
    Module.finrank k ↥(A n ⊓ LinearMap.ker E) + Module.finrank k (A (n + 1)) =
      Module.finrank k (A n) := by
  obtain ⟨hsum, hdisj⟩ := h.splitting hc hn
  have hinj := LinearMap.injective_domRestrict_iff.mpr
    (h.disjoint_ker_lower hc (by omega : 0 < n + 1))
  have hdim := ((A (n + 1)).map F).finrank_sup_add_finrank_inf_eq (A n ⊓ LinearMap.ker E)
  rw [hsum, (hdisj.mono_right inf_le_right).eq_bot, finrank_bot, add_zero,
    ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj] at hdim
  rw [add_comm, ← hdim]

end Langlands.Algebra.IsGradedSl2

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

/-- The principal centralizer complements the lowering image in the Borel, with
its full toral rank and the dimensions of all its homogeneous parts. -/
theorem principalBorelDecomposition : PrincipalBorelStatement.{u} := by
  intro k _ G _ p hgood
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  have h := (principalGrading k G p hgood).2.2.1
  have hc := hgood.sl2_bound
  rw [principalBorelLie_eq_iSup, principalUnipotentLie_eq_iSup]
  obtain ⟨hsum, hdisj, hinj⟩ := h.positive_splitting hc
  refine ⟨hsum, hdisj, hinj, h.ker_raise_eq_iSup hc,
    (h.finrank_ker_raise hc).trans (finrank_principalGrade_zero p),
    fun _ hn ↦ (h.disjoint_ker_raise hc hn).eq_bot, ?_⟩
  intro n hn
  obtain ⟨hs, hd⟩ := h.splitting hc hn
  exact ⟨hs, hd.mono_right inf_le_right, h.finrank_grade_kernel_add hc hn⟩

end Langlands.Ngo
