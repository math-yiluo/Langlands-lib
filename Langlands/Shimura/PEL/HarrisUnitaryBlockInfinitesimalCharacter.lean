import Langlands.Shimura.PEL.HarrisCoefficientDualLowerWeight

/-! # The infinitesimal character in each block of a Harris summand -/

noncomputable section

open Algebra NumberField CategoryTheory AlgebraicGeometry Module
open Langlands.GroupScheme Langlands.Archimedean Langlands.Archimedean.VermaGL
open Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra.UniversalEnveloping
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

section Block

variable {I : Type u} {n : ℕ} (τ : I)

local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "κ" => harrisUnitaryBlockLieInclusion (n := n) τ
local notation "κU" => harrisUnitaryBlockEnvelopingInclusion (n := n) τ

private theorem blockEnvelopingInclusion_ι (X : Matrix (Fin n) (Fin n) ℂ) :
    (κU) (ι X) = ι ((κ) X) := by
  rw [harrisUnitaryBlockEnvelopingInclusion, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply]

private theorem commute_blockEnvelopingInclusion {Y : 𝔲} (hY : Y.matrices τ = 0)
    (z : glU n) : ι Y * (κU) z = (κU) z * ι Y := by
  have hg (X : Matrix (Fin n) (Fin n) ℂ) : ι Y * (κU) (ι X) = (κU) (ι X) * ι Y := by
    rw [blockEnvelopingInclusion_ι]
    apply sub_eq_zero.mp
    change ⁅ι Y, ι ((κ) X)⁆ = 0
    rw [← LieHom.map_lie]
    have h : ⁅Y, (κ) X⁆ = 0 := by
      apply HarrisUnitaryLieAlgebra.ext
      funext i
      change Y.matrices i * (Pi.single τ X : I → Matrix (Fin n) (Fin n) ℂ) i -
        (Pi.single τ X : I → Matrix (Fin n) (Fin n) ℂ) i * Y.matrices i = 0
      by_cases hi : i = τ <;> simp [hi, hY]
    rw [h, map_zero]
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration ℂ (Matrix (Fin n) (Fin n) ℂ) z
  have hspan := Kostant.degreeFiltration_le_wordSpan ℂ (Matrix (Fin n) (Fin n) ℂ) d hd
  clear hd
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, -, rfl⟩ := hz
    induction l with
    | nil => simp
    | cons X l ih => rw [word_cons, map_mul, ← mul_assoc, hg, mul_assoc, ih, mul_assoc]
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
  | smul c z _ hz => rw [map_smul, mul_smul_comm, smul_mul_assoc, hz]

/-- Inserting a central element of one matrix block gives a central element
in the enveloping algebra of the product. -/
theorem harrisUnitaryBlockEnvelopingInclusion_mem_center {z : glU n}
    (hz : z ∈ VermaGL.center n) : (κU) z ∈ Subalgebra.center ℂ (U 𝔲) := by
  apply Kostant.mem_center_of_commute
  intro X
  let M := X.matrices τ
  let Y := X - (κ) M
  have hY : Y.matrices τ = 0 := by
    change M - (Pi.single τ M : I → Matrix (Fin n) (Fin n) ℂ) τ = 0
    simp
  have hX : ι X = (κU) (ι M) + ι Y := by
    rw [blockEnvelopingInclusion_ι, ← map_add]
    congr 1
    dsimp only [Y]
    abel
  have hM : (κU) (ι M) * (κU) z = (κU) z * (κU) (ι M) := by
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz (ι M)]
  rw [hX, add_mul, mul_add, hM, commute_blockEnvelopingInclusion τ hY]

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
  {W : Type a} [AddCommGroup W] [Module L W] {m : ℕ}
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)
  (b : Basis (Fin m) L W) (place : (E →+* ℝ) ≃ Fin (Nat.card (E →+* ℝ)))

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "T" => GeneralLinearProduct.diagonalFactorTorus n J (CommRingCat.of ℂ)
local notation "Pdiag" => GeneralLinearProduct.diagonalRootDatum n J ℂ
local notation "χcoords" => splitTorus.characterLatticeEquiv ℂ (Option (J × Fin n))
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "π" => (restrictLieAction P.lie S hL).comp (j)

/-- A multiplier-one summand with the dual coefficient's infinitesimal
character has the lower Verma central character at the negative of the
algebraic highest-weight coordinates in each matrix block. -/
def HarrisUnitaryBlockInfinitesimalCharacterStatement : Prop :=
  HasDualInfinitesimalCharacter D C ρ P →
  ∀ (B : (Pdiag).Base) (lam : characterLattice T),
    (∀ a : GeneralLinearProduct.DiagonalRootIndex n J, a ∈ B.support →
      a.2.val.2.val = a.2.val.1.val + 1) →
    (GeneralLinearProduct.diagonalSplitPinning n J ℂ B).IsHighestWeight
      (harrisSplitCoefficientRepresentation D C ρ b place) lam →
    ∀ (τ : I) (z : VermaGL.center n),
      lift (π) (harrisUnitaryBlockEnvelopingInclusion τ z) =
        VermaShifted.character n (fun p => -((χcoords) lam (some (place τ, p)) : ℂ)) z • 1

set_option maxHeartbeats 800000 in
theorem harrisUnitaryBlockInfinitesimalCharacter :
    HarrisUnitaryBlockInfinitesimalCharacterStatement D C ρ P S hL b place := by
  intro hinf B lam hB hlam τ z
  obtain ⟨f, hf, hlow, hweight⟩ := harrisCoefficientDualLowerWeight D C ρ b place B lam hB hlam
  obtain ⟨δ, hδ, hcentral⟩ :=
    harrisPacketSummandUnitaryDualInfinitesimalCharacter D C ρ P S hL hinf
  let Bτ := harrisUnitaryBlockEnvelopingInclusion (n := n) τ
  let Aδ := (lift δ).comp Bτ
  let wt : Fin n → ℂ := fun p => -((χcoords) lam (some (place τ, p)) : ℂ)
  have hu (p q : Fin n) : Aδ (unitU n p q) =
      -((D.coefficientLie ρ) ((j) ((harrisUnitaryBlockLieInclusion τ) (Matrix.single p q 1)))).dualMap := by
    change lift δ (Bτ (unitU n p q)) = _
    rw [harrisUnitaryBlockEnvelopingInclusion_unitU, UniversalEnvelopingAlgebra.lift_ι_apply, hδ]
  let zτ : Subalgebra.center ℂ (U 𝔲) :=
    ⟨Bτ z, harrisUnitaryBlockEnvelopingInclusion_mem_center τ z.property⟩
  obtain ⟨c, hcδ, hcπ⟩ := hcentral zτ
  have hχ := VermaShifted.character_action n wt Aδ f
    (fun p q hpq => by rw [hu]; exact hlow τ p q hpq)
    (fun p => by rw [hu]; exact hweight τ p) z
  have hc : Aδ z f = c • f := by
    change lift δ zτ f = _
    rw [hcδ]
    rfl
  have he : c = VermaShifted.character n wt z :=
    smul_left_injective ℂ hf (hc.symm.trans hχ)
  simpa only [he] using hcπ

end Langlands.Shimura.KottwitzReal
