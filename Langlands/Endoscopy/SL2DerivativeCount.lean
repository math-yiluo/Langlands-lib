import Langlands.Endoscopy.SL2QuadraticSplit

/-! # The SL₂ principal series at a quadratic character: whole induction and summands -/

noncomputable section

open Langlands.HarmonicAnalysis
open scoped ValuativeRel

namespace Langlands.Endoscopy.SL2

universe u v

/-- A quadratic quasicharacter takes the same value at `a` and at `a⁻¹`. -/
theorem quadratic_apply_inv {F : Type u} [Field F] [TopologicalSpace F]
    {χ : Quasicharacter F} (hχ : χ ^ 2 = 1) (a : Fˣ) : (χ a⁻¹ : ℂ) = χ a := by
  have h : χ a * χ a = 1 := by
    simpa [pow_two] using DFunLike.congr_fun hχ a
  rw [map_inv, inv_eq_of_mul_eq_one_right h]

/-- `JacquetMultiplicity ρ e n`: the Jacquet module `V_N` of `ρ` along the upper
Borel subgroup has dimension `n`, and for every `a` the whole of `V_N` is the
generalized eigenspace of the action of `diag(a, a⁻¹)` for the eigenvalue
`e a`. Equivalently, the character `e` occurs exactly `n` times in the
semisimplification of `V_N` as a module over the diagonal torus, and no other
character occurs. -/
def JacquetMultiplicity {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G F) V) (e : Fˣ → ℂ) (n : ℕ) : Prop :=
  FiniteDimensional ℂ (Jacquet.Coinvariants ρ (unipotent F)) ∧
    Module.finrank ℂ (Jacquet.Coinvariants ρ (unipotent F)) = n ∧
    ∀ a : Fˣ, Module.End.maxGenEigenspace (borelAction ρ (upper a 0)) (e a) = ⊤

/-- A Jacquet line with character `e` has multiplicity one for `e`. -/
theorem JacquetLine.jacquetMultiplicity {F : Type u} [Field F] {V : Type v} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (G F) V} {e : Fˣ → ℂ} (h : JacquetLine ρ e) :
    JacquetMultiplicity ρ e 1 := by
  obtain ⟨hfin, hrank, hact⟩ := h
  refine ⟨hfin, hrank, fun a => ?_⟩
  rw [eq_top_iff]
  intro x _
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hact a x,
    sub_self]

/-- The whole induction: for a quadratic `χ`, the Jacquet module of the
normalized principal series `I(χ)` is two-dimensional, and every `diag(a, a⁻¹)`
acts on it with the single eigenvalue `χ(a)|a|`: writing `T` for its action
and `c = χ(a)|a|`, the vector `T x - c x` is an eigenvector of `T` with
eigenvalue `c` (or zero), that is `(T - c)² = 0`. -/
theorem whole_jacquet {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (hB : BruhatJacquetStatement F)
    {χ : Quasicharacter F} (hχ : χ ^ 2 = 1) :
    FiniteDimensional ℂ (Jacquet.Coinvariants (principalSeries χ 0) (unipotent F)) ∧
      Module.finrank ℂ (Jacquet.Coinvariants (principalSeries χ 0) (unipotent F)) = 2 ∧
      ∀ (a : Fˣ) x,
        borelAction (principalSeries χ 0) (upper a 0)
            (borelAction (principalSeries χ 0) (upper a 0) x -
              ((χ a : ℂ) * TateRecovery.absPower a 1) • x) =
          ((χ a : ℂ) * TateRecovery.absPower a 1) •
            (borelAction (principalSeries χ 0) (upper a 0) x -
              ((χ a : ℂ) * TateRecovery.absPower a 1) • x) := by
  obtain ⟨hfin, hrank, ev, -, hev, hker⟩ := hB χ 0
  refine ⟨hfin, hrank, fun a x => ?_⟩
  have h0 : ev (borelAction (principalSeries χ 0) (upper a 0) x -
      ((χ a : ℂ) * TateRecovery.absPower a 1) • x) = 0 := by
    rw [map_sub, map_smul, hev, zero_add (1 : ℂ), smul_eq_mul, sub_self]
  have hc : (χ a⁻¹ : ℂ) * TateRecovery.absPower a (1 - 0) =
      (χ a : ℂ) * TateRecovery.absPower a 1 := by
    rw [quadratic_apply_inv hχ, sub_zero]
  exact (hker a _ h0).trans (congrArg (fun c : ℂ => c • _) hc)

/-- If `f (f x - c x) = c (f x - c x)` for every `x`, that is `(f - c)² = 0`,
then the whole space is the generalized eigenspace of `f` for `c`. -/
theorem maxGenEigenspace_eq_top_of_sq {M : Type v} [AddCommGroup M] [Module ℂ M]
    (f : Module.End ℂ M) (c : ℂ) (h : ∀ x, f (f x - c • x) = c • (f x - c • x)) :
    Module.End.maxGenEigenspace f c = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨2, ?_⟩
  rw [pow_two, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    h x, sub_self]

/-- The whole induction has multiplicity two: for a quadratic `χ`, the
character `a ↦ χ(a)|a|` occurs twice in the Jacquet module of `I(χ)`. -/
theorem whole_multiplicity {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (hB : BruhatJacquetStatement F)
    {χ : Quasicharacter F} (hχ : χ ^ 2 = 1) :
    JacquetMultiplicity (principalSeries χ 0)
      (fun a => (χ a : ℂ) * TateRecovery.absPower a 1) 2 := by
  have hwhole := whole_jacquet hB hχ
  obtain ⟨hfin, hrank, hgen⟩ := hwhole
  exact ⟨hfin, hrank, fun a => maxGenEigenspace_eq_top_of_sq
    (borelAction (principalSeries χ 0) (upper a 0))
    ((χ a : ℂ) * TateRecovery.absPower a 1) (hgen a)⟩

/-- The whole induction and its two summands side by side. Let `χ ≠ 1` be a
quadratic character and let the residue characteristic be odd. The character
`e(a) = χ(a)|a|` occurs twice in the Jacquet module of `I(χ)`, and no other
character occurs. Moreover `I(χ)` is the direct sum of two irreducible
subrepresentations `V` and `W`, and `e` occurs exactly once in the Jacquet
module of each of them. -/
theorem whole_and_summands {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (hB : BruhatJacquetStatement F) (hQ : QuadraticSplitStatement F)
    (hres : ringChar 𝓀[F] ≠ 2) {χ : Quasicharacter F} (h1 : χ ≠ 1) (hχ : χ ^ 2 = 1) :
    JacquetMultiplicity (principalSeries χ 0)
        (fun a => (χ a : ℂ) * TateRecovery.absPower a 1) 2 ∧
      ∃ V W : Subrepresentation (principalSeries χ 0), IsCompl V W ∧
        V.toRepresentation.IsIrreducible ∧ W.toRepresentation.IsIrreducible ∧
        JacquetMultiplicity V.toRepresentation
          (fun a => (χ a : ℂ) * TateRecovery.absPower a 1) 1 ∧
        JacquetMultiplicity W.toRepresentation
          (fun a => (χ a : ℂ) * TateRecovery.absPower a 1) 1 := by
  have hwhole := whole_multiplicity hB hχ
  have hsplit := hQ hres χ h1 hχ
  obtain ⟨V, W, hc, hV, hW, -, hVj, hWj⟩ := hsplit
  exact ⟨hwhole, V, W, hc, hV, hW, hVj.jacquetMultiplicity, hWj.jacquetMultiplicity⟩

end Langlands.Endoscopy.SL2
