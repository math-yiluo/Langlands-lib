import Langlands.Representation.Archimedean.IsotypicHilbertEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct

/-! # Equivalence of matrix multiplicity realizations -/

noncomputable section

open Langlands.Archimedean
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

universe u h

private def sumEquiv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ℕ) (e : E ≃L[ℂ] E') :
    PiLp 2 (fun _ : Fin m => E) ≃L[ℂ] PiLp 2 (fun _ : Fin m => E') :=
  (PiLp.continuousLinearEquiv 2 ℂ _).trans
    ((ContinuousLinearEquiv.piCongrRight fun _ : Fin m => e).trans
      (PiLp.continuousLinearEquiv 2 ℂ _).symm)

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  (R S : HarrisMatrixRealRepresentation.{u,h} n I d) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "J" => harrisMatrixCompactComplement n d
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "commutes" => harrisMatrixCompactComplement_commute n d
local notation "MR" => multiplicitySpace R.action J τ
local notation "MS" => multiplicitySpace S.action J τ
local notation "αR" => multiplicityAction R.action J τ inc commutes
local notation "αS" => multiplicityAction S.action J τ inc commutes

/-- For a fixed irreducible unitary complement type of nonzero multiplicity
in both realizations, the distinguished multiplicity actions detect bounded equivalence. -/
def HarrisMatrixMultiplicityEquivalenceStatement : Prop :=
  (∀ (c : J) (x y : R.Space), ⟪R.action c.val x, R.action c.val y⟫_ℂ = ⟪x, y⟫_ℂ) →
  (∀ (c : J) (x y : S.Space), ⟪S.action c.val x, S.action c.val y⟫_ℂ = ⟪x, y⟫_ℂ) →
  (∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) →
  (∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
  Nontrivial MR → Nontrivial MS →
  ((∃ e : MR ≃L[ℂ] MS, ∀ a x, e (αR a x) = αS a (e x)) ↔ R.IsEquivalent S)

theorem harrisMatrixMultiplicityEquivalence_statement :
    HarrisMatrixMultiplicityEquivalenceStatement n d R S τ := by
  intro hR hS hτu hτi hMR hMS
  constructor
  · rintro ⟨e, he⟩
    have hgen (g : U) : ∃ (a : U₁) (c : J), g = inc a * c.val := by
      let product := harrisMatrixUnitaryProductEquiv n d
      let p := product.symm g
      exact ⟨p.1, p.2, (product.apply_symm_apply g).symm⟩
    obtain ⟨ER, hER⟩ := isotypicHilbertEvaluation R.action J τ inc commutes
      hR hτu hτi R.irreducible hgen hMR
    obtain ⟨ES, hES⟩ := isotypicHilbertEvaluation S.action J τ inc commutes
      hS hτu hτi S.irreducible hgen hMS
    let F := sumEquiv m e
    have hF (a : U₁) (c : J) (x : PiLp 2 (fun _ : Fin m => MR)) :
        F (WithLp.toLp 2 fun i => ∑ l, τ c i l • αR a (x l)) =
          WithLp.toLp 2 fun i => ∑ l, τ c i l • αS a (F x l) := by
      apply PiLp.ext
      intro i
      change e (∑ l, τ c i l • αR a (x l)) = ∑ l, τ c i l • αS a (e (x l))
      simp only [map_sum, map_smul, he]
    let eR := ER.toContinuousLinearEquiv
    let eS := ES.toContinuousLinearEquiv
    refine ⟨(eR.symm.trans F).trans eS, ?_⟩
    intro g v
    obtain ⟨a, c, rfl⟩ := hgen g
    obtain ⟨x, rfl⟩ := eR.surjective v
    change eS (F (eR.symm (R.action (inc a * c.val) (eR x)))) =
      S.action (inc a * c.val) (eS (F (eR.symm (eR x))))
    have h := hER a c x
    change eR (WithLp.toLp 2 fun i => ∑ l, τ c i l • αR a (x l)) =
      R.action (inc a * c.val) (eR x) at h
    rw [← h, eR.symm_apply_apply, eR.symm_apply_apply, hF]
    exact hES a c (F x)
  · rintro ⟨e, he⟩
    have hInv (g : U) (x : S.Space) : e.symm (S.action g x) = R.action g (e.symm x) :=
      e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
    let F := sumEquiv m e
    have hmap : (MR).map F.toLinearMap = MS := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        intro c i
        change S.action c.val (e (x i)) = ∑ l, τ c l i • e (x l)
        rw [← he, (mem_multiplicitySpace_iff x).mp hx, map_sum]
        simp only [map_smul]
      · intro hy
        refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
        intro c i
        change R.action c.val (e.symm (y i)) = ∑ l, τ c l i • e.symm (y l)
        rw [← hInv, (mem_multiplicitySpace_iff y).mp hy, map_sum]
        simp only [map_smul]
    let E := F.ofSubmodules (MR) (MS) hmap
    have hE (x : MR) (i : Fin m) : (E x).val i = e (x.val i) := rfl
    refine ⟨E, fun a x => ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (E (αR a x)).val i = (αS a (E x)).val i
    rw [hE, multiplicityAction_apply, multiplicityAction_apply, hE]
    exact he _ _

end Langlands.Shimura.KottwitzReal
