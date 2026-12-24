import Langlands.Endoscopy.Nonstandard.FullLeviTransfer
import Langlands.Endoscopy.Nonstandard.CoefficientPositive
import Langlands.Endoscopy.Weighted.RankUniformTransferProof
import Langlands.Endoscopy.Weighted.StableFamilyDirections
import Langlands.Endoscopy.Weighted.PairedSourceModelsProof
import Langlands.Endoscopy.Weighted.AdmittedLocalModel
import Langlands.Endoscopy.Weighted.LocalModelProof
import Langlands.Endoscopy.Weighted.PairedAtTransferProof
import Langlands.Endoscopy.Weighted.PairedLocalMeasuresProof
import Langlands.Endoscopy.Weighted.ToralIntegralProof

/-! # The paired Lie identity at the full Levi pair across local fields: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.LinearAlgebra
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.LocalModel
  Langlands.Endoscopy.Weighted.RootInduction
open scoped CategoryTheory.MonObj ValuativeRel

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Nonstandard.FullLeviTransferProof

universe u

section Models

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}

set_option maxHeartbeats 1600000 in
/-- Quasi-split local models of an unramified Levi subset with Levi directions. This repeats
the construction in the proof of `LocalModel.localModelStatement`. That construction uses
neither the condition that `p` does not divide the order of `Γ` nor `IsLevi D σ M`, so both
hypotheses are dropped here. -/
theorem localModel (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut) (M : Set D.I)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hd : LeviDirections σ M) :
    ∃ C : LocalLevi π σ M, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral := by
  obtain ⟨_, l, _, hinv, _, hl, _⟩ := exists_regular_direction hd
  obtain ⟨B, -, hB⟩ := exists_invariant_base l hl hinv
  obtain ⟨P, q, hq, k', _, _, ⟨e⟩⟩ := exists_unramifiedTorsor π (copyAction σ B hB)
  obtain ⟨Bt, H, j, hBt, hH, hj⟩ := exists_twistData (copy.{u} D B) (primeFieldBase F p) P
  have := hBt
  have := hH.isAffineHom
  have := (hH.isConnectedReductive_algebraMap F).isAffineHom
  obtain ⟨hsplit, hmaxSplit, hroot⟩ :=
    frame_generic π (copyAction σ B hB) (primeFieldBase F p) Bt H j hj q hq
  have hmax := frame_special (primeFieldBase F p) Bt H j hj k' e
  obtain ⟨A⟩ := exists_ambient_of_frames π σ B hB (primeFieldBase F p) Bt H j hH hj
    hmax hsplit hmaxSplit hroot
  exact of_ambientData hw hd A

/-- A normalized local Lie family at one node. -/
theorem family {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut} {M : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) {p : ℕ} [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hd : LeviDirections σ M) :
    ∃ C : LocalLevi π σ M, ∃ U : LocalLieFamily C e, U.Normalized := by
  obtain ⟨C, hG, hM, hi⟩ := localModel π σ M p hw hd
  obtain ⟨hp, he, hf⟩ := (localModelInputs π σ M e p).2 C
  obtain ⟨U, hu, hs⟩ := hf.unit C e hp he hi
  exact ⟨C, U, hG, hM, hu, hs⟩

/-- An unramified stable Lie family with a prescribed induced diagram, over a local field of
characteristic `p` prime to the Weyl order. -/
theorem exists_family {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
    (R : InducedDiagram (trivial h)) (π : UnramifiedQuotient F Γ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hd : LeviDirections σ S) :
    ∃ U : StableLieFamily h π e, U.A = R ∧ U.Unramified := by
  choose Ci Ui hUi using fun i => family (π := π) (p := p) ((R i).frame e)
    (fun hdvd => hw (dvd_trans hdvd ((trivial h).weyl_dvd R i)))
    ((trivial h).directions R hd (hd.chamber h) i)
  exact ⟨⟨R, Ci, Ui⟩, rfl, fun i => ⟨(hUi i).integral, (hUi i).ambient, (hUi i).levi⟩⟩

end Models

/-- At the full Levi pair the coefficient of the paired identity is one. -/
theorem coefficient_eq_one {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ]
    [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (h₁ : M.first = Set.univ)
    (h₂ : M.second = Set.univ) : ρ.coefficient M = 1 := by
  have hpos := (coefficientPositive ρ M).2.2
  unfold CommonAction.coefficient at hpos ⊢
  rw [h₁, h₂] at hpos ⊢
  exact div_self fun h0 => by
    rw [h0, div_zero] at hpos
    exact lt_irrefl _ hpos

end FullLeviTransferProof

open FullLeviTransferProof in
/-- The paired identity at the full Levi pair over a local field `F` follows from the
Laurent series identity over a finite field with as many elements as the residue field
of `F`. -/
theorem fullLeviTransfer : FullLeviTransferStatement := by
  intro N A B ψ Γ _ _ ρ M k _ _ F _ _ _ _ π h₁ h₂ hres hA hB h2 hg hc H hL V _ _ _ e U W
    hU hW he b c hbc
  obtain ⟨hchar, hp⟩ := ComparisonFields.laurent_char k
  let : Fact (ringChar k).Prime := ⟨hp⟩
  let : CharP (LaurentSeries k) (ringChar k) := by
    rw [← hchar]
    infer_instance
  obtain ⟨⟨R⟩, good, ht⟩ := rankUniformTransfer.{0,0,0,0,0,0,0,0,0,0,0} M N k π
    (LaurentSeries k) hres (LocalField.Laurent.residueCardinality_eq k) hA hB h2 hg hc
  obtain ⟨hu, hu', j, j', hj, -, hm, hfam⟩ := ht R
  have hd : LeviDirections ρ.first M.first := U.leviDirections fun g => (ρ.compat g).1
  obtain ⟨X, hX, hXu⟩ := exists_family U.A R.other e (ringChar k)
    (fun h => hg.groupGoodAt hA ρ.first (dvd_mul_of_dvd_left h _)) hd
  obtain ⟨Y, hY, hYu⟩ := exists_family W.A R.other (e.trans (realPush ψ)) (ringChar k)
    (fun h => hg.groupGoodAt hB ρ.second (dvd_mul_of_dvd_left h _)) (hd.paired M)
  obtain ⟨m, n, mx, ny, -, hpair, -, -, -, -, hs, -, hcross⟩ := hfam U W X Y
  have hreg := (hL R.other (X.withMeasures mx) (Y.withMeasures ny) (ringChar k)).regular good he
    ((X.withMeasures_unramified mx).mpr hXu) ((Y.withMeasures_unramified ny).mpr hYu)
    ToralIntegral.toralIntegralStatement j' hm.2.1 (fun q => hpair q.val)
  have hjb : j b = c := hbc.graph hj
  obtain ⟨a, -, scale⟩ := hs
  obtain ⟨hU', hW'⟩ := scale b fun _ => by rw [hjb]; exact hbc
  obtain ⟨z, hbz, -⟩ := hm.2.2.2.2.1 b
  obtain ⟨hx, hy⟩ := hcross hX.symm hY.symm hU hW hXu hYu H H b z hbz
  rw [← hjb, hU', hW', hx, hy, hreg z, coefficient_eq_one M h₁ h₂, Rat.cast_one, one_mul]

end Langlands.Endoscopy.Nonstandard
