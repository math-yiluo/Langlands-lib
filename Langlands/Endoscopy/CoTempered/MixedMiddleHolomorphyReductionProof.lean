import Langlands.Endoscopy.CoTempered.MixedMiddleHolomorphyReduction
import Langlands.Endoscopy.CoTempered.MixedReferenceDescent
import Langlands.Endoscopy.CoTempered.MixedFineValue
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Endoscopy.TwistedGL.RightRectangleTransport
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.NormalizedIntertwining.ThreeBlockSplitDescent
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage

/-! # Twisted holomorphy on the split middle block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining
open Langlands.LocalFactor CommonClosure
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind

universe u t l

namespace MixedOperators

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  (ψW : AdditiveCharacter F E)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
  {N : ℕ}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem twisted_of_bijective_reference (D : BlockShape N)
    (π ρ : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 D)
    (s : Fin D.length → ℂ) (hs : s = 0) (w : Equiv.Perm (Fin D.length))
    (hw : ∀ i, (w⁻¹ i).rev = i)
    (e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,l} σ hσ hc π) π)
    (hvalue : ∃ R, IsValueAt (IsReferenceNormalizedPresentation.{u,l} 𝔼 ψW ν
      (B := D.reverse) w (TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π)
      (TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D ρ)) 0 R ∧ Function.Bijective R) :
    ∃ U, IsReferenceTwistedValue.{u,l} 𝔼 ψW ν (K := F.Carrier) σ hσ hc D
      (twistedBlocks.{u,l} σ hσ hc π) π ρ s w e U := by
  subst s
  let := (fieldData F E).topology
  let τ := twistedBlocks.{u,l} σ hσ hc π
  let θπ := TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π
  have hD : permutedShape D.reverse w = D := by
    refine BlockShape.ext_of_size (B₁ := permutedShape D.reverse w) (B₂ := D) rfl ?_
    intro i
    change D.size (w⁻¹ i).rev = D.size i
    rw [hw]
  have hτ : HEq (permutedBlocks (B := D.reverse) w θπ) τ := by
    refine heq_blocks_of_heq 𝕋 hD _ _ ?_
    intro i
    change HEq (τ (w⁻¹ i).rev) (τ i)
    rw [hw]
  have hz : TwistedGL.thetaParameter (0 : Fin D.reverse.length → ℂ) = 0 := by
    funext i
    exact neg_zero
  have ht : HEq (permutedParameter (B := D.reverse) w (TwistedGL.thetaParameter 0))
      (0 : Fin D.length → ℂ) := by
    rw [hz]
    rfl
  obtain ⟨P⟩ := (TwistedGL.pinnedPullback.{u,max u l,u} 𝔼 (K := F.Carrier) σ hσ hc D π 0).1
  have hv : ∃ R, IsValueAt (IsReferenceNormalizedPresentation.{u,l} 𝔼 ψW ν
      (B := D.reverse) w θπ (TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D ρ))
      (TwistedGL.thetaParameter 0) R ∧ Function.Bijective R := by
    rw [hz]
    exact hvalue
  obtain ⟨R, hR, hbij⟩ := hv
  let C := inducedCast 𝕋 hD hτ ht
  let A := (R.ofBijective hbij).trans C
  let I := TwistedGL.inducedBlockEquiv (T := 𝕋) (B := D) (π' := τ) (π := π) e 0
  exact ⟨P.equiv.toLinearEquiv.trans (A.toLinearEquiv.trans I.toLinearEquiv), P,
    C.toIntertwiningMap.comp R, ⟨hD, hτ, ht, R, hR, rfl⟩, fun _ => rfl⟩

variable {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (hr : 0 < r) (h₀ : r + r = b)
  (P : MixedSign.Space.{u,max u l} F E a) (R : MixedSign.Space.{u,max u l} F E r)

local notation "D₀" => BlockShape.ofPair a b ha hb h
local notation "S₀" => middleRefinement ha hb h hr h₀
local notation "δ₀" => middleBlocks ha hb h hr h₀ P R
local notation "v₀" => middleShifts ha hb h hr h₀
local notation "Q₀" => pairModel hr hr h₀ R R (-(1/2)) (1/2)
local notation "π₀" => pairBlocks ha hb h P Q₀
local notation "θπ₀" => TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D₀ π₀
local notation "w₀" => (Equiv.swap (0 : Fin 2) (1 : Fin 2) : Equiv.Perm (Fin 2))

private def realShiftIso (B : BlockShape N)
    (δ : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 B)
    (v : Fin B.length → ℝ) (s : Fin B.length → ℂ)
    (hs : (fun j => (v j : ℂ)) = s) :
    induced 𝕋 B δ s ≅ (fieldData F E).twistedProductInduced B δ v :=
  eqToIso ((congrArg (induced 𝕋 B δ) hs.symm).trans
    (twistedProductInduced_eq_induced_real 𝕋 B δ v).symm)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency.types false in
private def singleIso :
    P ≅ (fieldData F E).twistedProductInduced
      (CuspidalSupport.LeviAdmissibility.oneBlock a ha) (fun _ => P) (fun _ => 0) := by
  let := (fieldData F E).topology
  let D := CuspidalSupport.LeviAdmissibility.oneBlock a ha
  let e : P ≅ induced 𝕋 D (fun _ => P) 0 :=
    SmoothRep.mkIso (A := P) (B := induced 𝕋 D (fun _ => P) 0)
      (oneBlockZeroTwistInducedEquiv 𝕋 ha P)
  exact e ≪≫ realShiftIso.{u,l} (F := F) (E := E) D (fun _ => P) (fun _ => 0) 0
    (funext fun _ => Complex.ofReal_zero)

private def thetaBlockIso (D : BlockShape N)
    (π : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 D)
    (e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,l} σ hσ hc π) π)
    (i : Fin D.length) :
    TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D π i ≅ π i.rev :=
  letI := (fieldData F E).topology
  SmoothRep.mkIso (A := twistedBlocks.{u,l} σ hσ hc π i.rev) (B := π i.rev) (e i.rev)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem middle_isos
    (e : TwistedGL.BlockEquivalences 𝕋 D₀ (twistedBlocks.{u,l} σ hσ hc π₀) π₀) :
    Nonempty (∀ i, θπ₀ i ≅ (fieldData F E).twistedProductInduced (S₀ i) (δ₀ i) (v₀ i)) := by
  let := (fieldData F E).topology
  let M := fun i : Fin 2 => θπ₀ i ≅ (fieldData F E).twistedProductInduced (S₀ i) (δ₀ i) (v₀ i)
  have hs : (fun j : Fin 2 => ((![ -(1/2), 1/2] : Fin 2 → ℝ) j : ℂ)) =
      ![-(1/2), 1/2] := by
    funext j
    fin_cases j <;> norm_num
  let q : θπ₀ (0 : Fin 2) ≅ Q₀ := thetaBlockIso.{u,l} σ hσ hc D₀ π₀ e (0 : Fin 2)
  let p' : θπ₀ (1 : Fin 2) ≅ P := thetaBlockIso.{u,l} σ hσ hc D₀ π₀ e (1 : Fin 2)
  let m₀ : M 0 := q ≪≫ realShiftIso.{u,l} (F := F) (E := E) (BlockShape.ofPair r r hr hr h₀)
    (pairBlocks.{u,l} hr hr h₀ R R) ![-(1/2), 1/2] ![-(1/2), 1/2] hs
  let m₁ : M 1 := p' ≪≫ singleIso.{u,l} ha P
  exact ⟨Fin.cases (motive := M) m₀
    (Fin.cases (motive := fun j : Fin 1 => M j.succ) m₁ finZeroElim)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem middle_of_fine
    (ρ : NormalizedIntertwining.Blocks.{u,max u l} 𝕋 D₀)
    (e : TwistedGL.BlockEquivalences 𝕋 D₀ (twistedBlocks.{u,l} σ hσ hc π₀) π₀)
    (hP : letI := (fieldData F E).topology; P.IsAdmissible)
    (hR : letI := (fieldData F E).topology; R.IsAdmissible)
    (hu : IsRefinementUnit.{u,l} 𝔼 ψW ν (D₀).reverse S₀ w₀
      (TwistedGL.thetaBlocks 𝔼 (K := F.Carrier) σ hσ hc D₀ ρ) δ₀ v₀ 0)
    (hf : ∃ A, IsNormalizedValue.{u,l} 𝔼 ψW ν (refinedPermutation (D₀).reverse S₀ w₀)
      (Parabolic.flattenedSmoothFamily 𝔼 (𝔼).canonicalTopologicalData (D₀).reverse S₀ δ₀)
      (refinedParameter (D₀).reverse S₀ v₀ 0) A ∧ Function.Bijective A) :
    ∃ U, IsReferenceTwistedValue.{u,l} 𝔼 ψW ν (K := F.Carrier) σ hσ hc D₀
      (twistedBlocks.{u,l} σ hσ hc π₀) π₀ ρ ![0,0] w₀ e U := by
  let := (fieldData F E).topology
  have hQ : (Q₀).IsAdmissible := by
    refine induced_isAdmissible 𝕋 (B := BlockShape.ofPair r r hr hr h₀)
      (π := pairBlocks.{u,l} hr hr h₀ R R) ?_ ![-(1/2),1/2]
    intro i
    change Fin 2 at i
    fin_cases i <;> exact hR
  have hπ : ∀ i, (π₀ i).IsAdmissible := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hP
    · exact hQ
  obtain ⟨iso⟩ := middle_isos.{u,l} σ hσ hc ha hb h hr h₀ P R e
  refine twisted_of_bijective_reference.{u,l} σ hσ hc ψW ν D₀ π₀ ρ ![0,0] ?_ w₀ ?_ e ?_
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl
  · change ∀ i : Fin 2, ((Equiv.swap (0 : Fin 2) 1)⁻¹ i).rev = i
    decide
  · exact hu.exists_bijective_referenceValue (π := θπ₀)
      (fun i => isAdmissible_of_equiv (e i.rev).symm (hπ i.rev)) iso hf

end MixedOperators

open MixedOperators

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Reduction to the two half-shift exchanges and comparison of the normalizing factors. -/
theorem mixedMiddleHolomorphyReduction : MixedMiddleHolomorphyReductionStatement.{u,t,l} := by
  intro hshift hfactors p hp F E lift hbase ψ μ hμ m d X k ε hpar ht hX hd σ hσ hc hlift ψW hψW ν c
    hC hat tgt base h₁ h₂ h h₃ h₀ β hβ
  have hu := hfactors lift hbase ψ μ hμ X k hpar ht hX hd σ hσ hc hlift ψW hψW ν c
    hC hat tgt base h₁ h₂ h h₃ h₀
  have hf := exists_bijective_middleFineValue.{u,t,l} (σ := σ) (hσ := hσ) hshift ν hC
    (fun _ : Fin 1 => hX.base) (fun j : Fin m => X (k.succAbove j))
    (fun _ => hX.pos) (fun _ => hd _) (fun _ => hX.tempered)
    (fun j => ht _ (Fin.succAbove_ne k j)) base hat h₁ h₂ h h₃ h₀
  exact middle_of_fine.{u,l} σ hσ hc ψW ν h₁ h₂ h h₃ h₀ hat.rep base.rep
    (pairBlocks.{u,l} h₁ h₂ h hat.rep tgt.rep)
    (pairEquivalences.{u,l} σ hσ hc h₁ h₂ h hat.rep
      (pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1/2)) (1/2)) hat.action hat.twists β hβ)
    hat.isAdmissible base.isAdmissible hu hf

end Langlands.Endoscopy.CoTempered
