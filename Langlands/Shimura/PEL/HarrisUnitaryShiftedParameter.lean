import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryInfinitesimalCharacter

/-! # The shifted parameter of a multiplier-one Harris summand -/

noncomputable section

open Algebra NumberField
open Langlands.Archimedean Langlands.Archimedean.VermaGL
open Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

section Block

variable {I : Type u} {n : ℕ} (τ : I)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "𝔲" => HarrisUnitaryLieAlgebra n I

/-- Insertion into one matrix block of the complexified multiplier-one Lie algebra. -/
def harrisUnitaryBlockLieInclusion : M →ₗ⁅ℂ⁆ 𝔲 where
  toFun X := HarrisUnitaryLieAlgebra.mk (Pi.single τ X)
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    funext j
    by_cases h : j = τ <;> simp [h]
  map_smul' c X := by
    apply HarrisUnitaryLieAlgebra.ext
    funext j
    by_cases h : j = τ <;> simp [h]
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext j
    let X₀ : I → M := Pi.single τ X
    let Y₀ : I → M := Pi.single τ Y
    change (Pi.single τ (X * Y - Y * X) : I → M) j =
      X₀ j * Y₀ j - Y₀ j * X₀ j
    by_cases h : j = τ <;> simp [h, X₀, Y₀]

/-- The enveloping-algebra map induced by inclusion of a matrix block. -/
def harrisUnitaryBlockEnvelopingInclusion : glU n →ₐ[ℂ] U 𝔲 :=
  lift ((ι).comp (harrisUnitaryBlockLieInclusion τ))

theorem harrisUnitaryBlockEnvelopingInclusion_unitU (p q : Fin n) :
    harrisUnitaryBlockEnvelopingInclusion τ (unitU n p q) =
      ι (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1)) := by
  rw [harrisUnitaryBlockEnvelopingInclusion, unitU, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply]

private theorem harrisUnitaryBlockEnvelopingInclusion_gel (k : ℕ) :
    harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k) =
      Kostant.gel ℂ (fun _ : I => n) τ k := by
  let B : glU n →ₐ[ℂ] U 𝔲 := harrisUnitaryBlockEnvelopingInclusion τ
  have hM : B.mapMatrix (VermaCentral.Gm n) = Kostant.genMat ℂ (fun _ : I => n) τ := by
    ext p q
    change B (unitU n p q) = Kostant.gen ℂ (fun _ : I => n) τ p q
    rw [harrisUnitaryBlockEnvelopingInclusion_unitU]
    rfl
  rw [VermaCentral.gel, Kostant.gel, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (B.mapMatrix (VermaCentral.Gm n ^ k)) p p = _
  rw [map_pow, hM]
  rfl

theorem harrisUnitaryBlockEnvelopingInclusion_gel_mem_center (k : ℕ) :
    harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k) ∈ Subalgebra.center ℂ (U 𝔲) := by
  rw [harrisUnitaryBlockEnvelopingInclusion_gel]
  exact Kostant.gel_mem_center ℂ (fun _ : I => n) τ k

end Block

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "I" => (E →+* ℝ)
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "π" => (restrictLieAction P.lie S hL).comp (j)
local notation "V" => Module.Dual ℂ (ℂ ⊗[L] W)
local notation "ξ" => fun X : 𝔲 => -(D.coefficientLie ρ ((j) X)).dualMap

/-- A lower Verma parameter of a multiplier-one summand and a lowest weight
of the dual coefficient give the same shifted coordinates in the matrix
block, after inversion and permutation. -/
def HarrisUnitaryShiftedParameterStatement : Prop :=
  HasDualInfinitesimalCharacter D C ρ P →
    ∀ (τ : I) (lam mu : Fin n → ℂ) (v : V) (x : S), v ≠ 0 → x ≠ 0 →
      (∀ p q : Fin n, q < p →
        (ξ) (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1)) v = 0) →
      (∀ p : Fin n,
        (ξ) (harrisUnitaryBlockLieInclusion τ (Matrix.single p p 1)) v = (-lam p) • v) →
      (∀ k : ℕ, lift (π) (harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)) =
        VermaShifted.character n mu ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ • 1) →
      ∃ e : Equiv.Perm (Fin n),
        ∀ p : Fin n, -mu p + (p.rev.val : ℂ) = lam (e p) + ((e p).rev.val : ℂ)

theorem harrisUnitaryShiftedParameter :
    HarrisUnitaryShiftedParameterStatement D C ρ P S hL := by
  intro hinf τ lam mu v x hv hx hlow hweight hParam
  obtain ⟨δ, hδ, hcentral⟩ :=
    harrisPacketSummandUnitaryDualInfinitesimalCharacter D C ρ P S hL hinf
  let B := harrisUnitaryBlockEnvelopingInclusion (n := n) τ
  let Aδ := (lift δ).comp B
  have hδeq (p q : Fin n) :
      Aδ (unitU n p q) = (ξ) (harrisUnitaryBlockLieInclusion τ (Matrix.single p q 1)) := by
    change lift δ (harrisUnitaryBlockEnvelopingInclusion τ (unitU n p q)) = _
    rw [harrisUnitaryBlockEnvelopingInclusion_unitU, UniversalEnvelopingAlgebra.lift_ι_apply, hδ]
  have hval (k : ℕ) :
      ∑ p, GelfandSeparation.gv mu k p = ∑ p, GelfandSeparation.gv (fun p => -lam p) k p := by
    let z : VermaGL.center n := ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩
    let zB : Subalgebra.center ℂ (U 𝔲) :=
      ⟨B z, harrisUnitaryBlockEnvelopingInclusion_gel_mem_center τ k⟩
    obtain ⟨c, hcδ, hcπ⟩ := hcentral zB
    have hχ := VermaShifted.character_action n (fun p => -lam p) Aδ v
      (fun p q hpq => by rw [hδeq]; exact hlow p q hpq)
      (fun p => by rw [hδeq]; exact hweight p) z
    have hAct : Aδ z v = c • v := by
      change lift δ zB v = _
      rw [hcδ]
      rfl
    have hvalδ : VermaShifted.character n (fun p => -lam p) z = c :=
      smul_left_injective ℂ hv (hχ.symm.trans hAct)
    have hvalπ : VermaShifted.character n mu z = c := by
      have h := (hParam k).symm.trans hcπ
      apply smul_left_injective ℂ hx
      exact LinearMap.congr_fun h x
    simpa only [VermaShifted.character_apply, z, VermaCentral.gam_gel, map_sum,
      GelfandSeparation.gv] using hvalπ.trans hvalδ.symm
  obtain ⟨e, he⟩ := GelfandSeparation.exists_perm_of_gel_eq _ _ hval
  have hrev (p : Fin n) : (p.rev.val : ℂ) = (n : ℂ) - 1 - p.val := by
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt p.isLt), Nat.cast_succ]
    ring
  refine ⟨e, fun p => ?_⟩
  rw [hrev, hrev]
  calc
    _ = (n : ℂ) - 1 - (mu p + p.val) := by ring
    _ = (n : ℂ) - 1 - (-lam (e p) + (e p).val) := by rw [he p]
    _ = _ := by ring

end Langlands.Shimura.KottwitzReal
