import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization
import Langlands.Endoscopy.GLTwist
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Group.GL.UpperUnipotent
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal

/-! # The proper torus in split rank one

The weights in Arthur (3.1.1) and MW X.5.1 on actual rational matrix groups
embedded in the adelic matrix group. The pinning uses the signed antidiagonal.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral.RankOne

open NumberField IsDedekindDomain Langlands.Global Langlands.Shimura.KottwitzDual
open Langlands.GroupScheme.GeneralLinear Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable (F : Type) [Field F] [NumberField F]

/-- The rational diagonal torus of `GL₂`. -/
abbrev diagonal : Subgroup (RationalGL F 2) := (diagonalTorusUnits.{0} (Fin 2) F).range

/-- Rational `SL₂` inside the same matrix group. -/
abbrev special : Subgroup (RationalGL F 2) := Matrix.GeneralLinearGroup.det.ker

/-- The signed representative of the nontrivial Weyl element, embedded diagonally. -/
abbrev reflection : AdelicGL F 2 := AdelicGL.rational F 2 (signedAntidiagonalUnit 2 F)

/-- The split pinned twist on adelic matrices. -/
def pinned : AdelicGL F 2 ≃* AdelicGL F 2 :=
  (GeneralLinear.inverseTranspose 2 (AdeleRing (𝓞 F) F)).trans (MulAut.conj (reflection F))

/-- The action of the pinned involution on torus heights, in diagonal coordinates. -/
def pinnedHeight : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := swapCoordinates ∘ₗ twistTranspose

private theorem stable (e : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (h : e = 1 ∨ e = swapCoordinates ∨ e = pinnedHeight ∨ e = twistTranspose) :
    diagonalLine ≤ diagonalLine.comap (e - 1) := by
  intro x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Submodule.mem_comap, map_smul]
  apply Submodule.smul_mem
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · convert mem_diagonalLine 0 using 1
    ext i
    fin_cases i <;> simp [swapCoordinates]
  · convert mem_diagonalLine (-2) using 1
    ext i
    fin_cases i <;> norm_num [pinnedHeight, swapCoordinates, twistTranspose]
  · convert mem_diagonalLine (-2) using 1
    ext i
    fin_cases i <;> norm_num [twistTranspose]

open Classical in
/-- The diagonal torus of `GL₂` in the ordinary (`false`) and pinned (`true`) cases.
Only values on twisted normalizers enter `classDet`. -/
def glTorus (tw : Bool) : LeviDatum (AdelicGL F 2) (AdelicGL.rational F 2).range
    (if tw then pinned F else MulEquiv.refl _) where
  MF := (diagonal F).map (AdelicGL.rational F 2)
  le_GF := Subgroup.map_le_range _ _
  UP := GeneralLinear.upperUnipotent 2 (AdeleRing (𝓞 F) F)
  dim := 2
  aG := diagonalLine
  act d := if d ∈ (diagonal F).map (AdelicGL.rational F 2) then
    (if tw then pinnedHeight else 1) else (if tw then twistTranspose else swapCoordinates)
  act_aG d := by
    apply stable
    split_ifs <;> simp
  act_mul d m hm := by rw [Subgroup.mul_mem_cancel_left _ hm]

open Classical in
/-- The diagonal torus of `SL₂`, with coordinate the first diagonal exponent.
Both rational groups and the upper unipotent subgroup are in adelic `GL₂`. -/
def slTorus : LeviDatum (AdelicGL F 2) ((special F).map (AdelicGL.rational F 2))
    (MulEquiv.refl _) where
  MF := (diagonal F ⊓ special F).map (AdelicGL.rational F 2)
  le_GF := Subgroup.map_mono inf_le_right
  UP := GeneralLinear.upperUnipotent 2 (AdeleRing (𝓞 F) F)
  dim := 1
  aG := ⊥
  act d := if d ∈ (diagonal F ⊓ special F).map (AdelicGL.rational F 2) then 1 else -1
  act_aG _ := bot_le
  act_mul d m hm := by rw [Subgroup.mul_mem_cancel_left _ hm]

/-- The identity class is singular. The class represented by the reflection
is the unique regular class and has the Arthur and orbit weights shown. -/
def TorusCalculation {Γ : Subgroup (AdelicGL F 2)} {θ : AdelicGL F 2 ≃* AdelicGL F 2}
    (L : LeviDatum (AdelicGL F 2) Γ θ) : Prop :=
  L.IsProper ∧ weylOrder Γ L.MF = 2 ∧
  1 ∈ twistedNormalizer Γ L.MF θ ∧ L.det 1 = 0 ∧
  ∃ h : reflection F ∈ twistedNormalizer Γ L.MF θ,
    let q : TwistedClass Γ L.MF θ := ⟦⟨reflection F, h⟩⟧
    L.classDet q = -2 ∧ (∀ r : RegularClass L, r.val = q) ∧
    L.coefficient q = (Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 2))) : ℝ) *
      (Nat.card (Equiv.Perm (Fin 2)) : ℝ)⁻¹ * |L.classDet q|⁻¹ ∧
    L.coefficient q = 1 / 4

/-- The three proper coefficients with the separate pinned central factor.
The two matrix identities specify the action of the signed pinning. -/
def RankOneStatement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    (∀ g : RationalGL k 2, pinned k (AdelicGL.rational k 2 g) =
      AdelicGL.rational k 2 (Endoscopy.glTwist (1 : k ≃ₐ[k] k) 2 (one_mul _) g)) ∧
    (∀ t : ULift.{0} (Fin 2) → kˣ,
      signedAntidiagonalUnit 2 k * diagonalTorusUnits (Fin 2) k t *
        (signedAntidiagonalUnit 2 k)⁻¹ = diagonalTorusUnits.{0} (Fin 2) k (fun i => t ⟨i.down.rev⟩) ∧
      Endoscopy.glTwist (1 : k ≃ₐ[k] k) 2 (one_mul _) (diagonalTorusUnits (Fin 2) k t) =
        diagonalTorusUnits.{0} (Fin 2) k (fun i => (t ⟨i.down.rev⟩)⁻¹)) ∧
    TorusCalculation k (glTorus k false) ∧ TorusCalculation k (slTorus k) ∧
    TorusCalculation k (glTorus k true) ∧
    (∀ x : ℝ, pinnedHeight ![x, x] = ![-x, -x]) ∧
    (centralDeterminant (-1 : ℝ →ₗ[ℝ] ℝ))⁻¹ = 1 / 2

end Langlands.Stabilization.Spectral.RankOne
