import Langlands.GroupScheme.Rational.ChevalleyStabilizers
import Langlands.GroupScheme.Rational.QuasiSplitChevalleySteinbergSystemStatement
import Mathlib.GroupTheory.GroupAction.Defs

/-! # Chevalley–Steinberg systems from Galois-compatible pinnings -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

open GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (P : GaloisCompatiblePinningData k K G)

local notation "D" => P.pinning.rootDatum
local notation "b" => P.pinning.base
local notation "J" => P.pinning.rootIndex
local notation "Γ" => (K ≃ₐ[k] K)

private local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono
private local instance : InvolutiveNeg J := (D).indexNeg

/-- Every refining Chevalley system admits a simultaneous sign change to a refining
Chevalley–Steinberg system. -/
theorem exists_chevalleySteinbergSystem_of_refinesPinning {x : ∀ α, P.pinning.RootParametrization α}
    (hx : P.pinning.IsChevalleySystem x) (hm : P.RefinesPinning x) :
    ∃ y : ∀ α, P.pinning.RootParametrization α, P.IsChevalleySteinbergSystem y ∧
      P.RefinesPinning y ∧ ∀ α, EqOrInv (y α).unitPoint (x α).unitPoint := by
  classical
  let action : MulAction Γ J := {
    smul := fun σ α => P.rootIndexAction σ α
    one_smul α := by
      change P.rootIndexAction 1 α = α
      rw [map_one]
      rfl
    mul_smul σ τ α := by
      change P.rootIndexAction (σ * τ) α = P.rootIndexAction σ (P.rootIndexAction τ α)
      rw [map_mul, Equiv.Perm.mul_apply] }
  let orbitClass (α : J) : MulAction.orbitRel.Quotient Γ J :=
    Quotient.mk (MulAction.orbitRel Γ J) α
  let rep (α : J) : J := (orbitClass α).out
  have hreach (α : J) : ∃ t : Γ, P.rootIndexAction t (rep α) = α := by
    have hrep : orbitClass (rep α) = orbitClass α := Quotient.out_eq _
    exact MulAction.mem_orbit_iff.mp (Quotient.exact hrep.symm)
  let transport (α : J) : Γ := (hreach α).choose
  have htransport (α : J) : P.rootIndexAction (transport α) (rep α) = α :=
    (hreach α).choose_spec
  have hsign (α : J) : ∃ s : Bool,
      rationalConjugate k K G (transport α) (x (rep α)).unitPoint =
        ((x α).changeSign s).unitPoint := by
    have h := P.isGaloisStableUpToSign_of_refinesPinning hx hm (transport α) (rep α) α
      ((P.isGaloisImage_iff _ _ _).mpr (htransport α))
    rcases h with h | h
    · exact ⟨false, by simpa [SplitPinning.RootParametrization.changeSign_unitPoint] using h⟩
    · exact ⟨true, by simpa [SplitPinning.RootParametrization.changeSign_unitPoint] using h⟩
  let sign (α : J) : Bool := (hsign α).choose
  let signOpp (α : J) : Bool := if (b).IsPos α then sign α else sign (-α)
  have hsignOpp (α : J) : signOpp (-α) = signOpp α := by
    by_cases h : (b).IsPos α
    · have hnot : ¬ (b).IsPos (-α) := fun hneg =>
        (RootPairing.Base.IsPos.neg_iff_not b α).mp hneg h
      simp only [signOpp, h, hnot, ite_true, ite_false, show -(-α) = α from neg_neg α]
    · have hneg : (b).IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr h
      simp only [signOpp, h, hneg, ite_true, ite_false]
  let y (α : J) := (x α).changeSign (signOpp α)
  have hy : P.pinning.IsChevalleySystem y := hx.changeSign signOpp (by
    intro α β hβ
    rw [(D).root_eq_neg_iff.mp hβ]
    exact hsignOpp α)
  have hmy : P.RefinesPinning y :=
    fun a => ((x a).changeSign_eqOrInv (signOpp a)).trans (hm a)
  have hpoint (α : J) (ha : (b).IsPos α) :
      (y α).unitPoint = rationalConjugate k K G (transport α) (x (rep α)).unitPoint := by
    simpa only [y, signOpp, ha, ite_true] using (hsign α).choose_spec.symm
  have hpositive (σ : Γ) {α β : J} (hβ : P.rootIndexAction σ α = β) (ha : (b).IsPos α)
      (hns : ∀ δ δ', ¬ P.IsConjugateSum α δ δ') :
      rationalConjugate k K G σ (y α).unitPoint = (y β).unitPoint := by
    have hb : (b).IsPos β := hβ ▸ (P.isPos_rootIndexAction_iff σ α).mpr ha
    have hclass : orbitClass β = orbitClass α := by
      rw [← hβ]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq (g := σ) (a := α)
    have hrep : rep β = rep α := congrArg Quotient.out hclass
    let τ := (transport β)⁻¹ * (σ * transport α)
    have hmul : transport β * τ = σ * transport α := by simp [τ]
    have hfix : P.rootIndexAction τ (rep α) = rep α := by
      apply (P.rootIndexAction (transport β)).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, hmul, map_mul, Equiv.Perm.mul_apply,
        htransport α, hβ, ← hrep, htransport β]
    have hrepns (δ δ' : J) (hd : P.IsConjugateSum (rep α) δ δ') : False :=
      hns _ _ (by simpa only [htransport α] using P.isConjugateSum_galois (transport α) hd)
    have hfixed := (P.unitPoint_stabilizer_sign hx hm τ (rep α) hfix).1 hrepns
    rw [hpoint α ha, hpoint β hb, ← rationalConjugate_mul, ← hmul, rationalConjugate_mul,
      hfixed, hrep]
  refine ⟨y, ⟨hy, ?_, ?_⟩, hmy, fun α => (x α).changeSign_eqOrInv (signOpp α)⟩
  · intro σ α β hβ hns
    have hβ' := (P.isGaloisImage_iff σ α β).mp hβ
    by_cases ha : (b).IsPos α
    · exact hpositive σ hβ' ha hns
    have hna := (RootPairing.Base.IsPos.neg_iff_not b α).mpr ha
    have hnb : P.rootIndexAction σ (-α) = -β := by rw [P.rootIndexAction_neg, hβ']
    have hnns (δ δ' : J) (hd : P.IsConjugateSum (-α) δ δ') : False := by
      have hd' := hd.neg
      rw [show -(-α) = α from neg_neg α] at hd'
      exact hns _ _ hd'
    have h := P.unitPoint_opposite_rationalConjugate hy σ hnb false (by
      simpa [SplitPinning.RootParametrization.changeSign_unitPoint] using hpositive σ hnb hna hnns)
    rw [show -(-α) = α from neg_neg α, show -(-β) = β from neg_neg β] at h
    simpa [SplitPinning.RootParametrization.changeSign_unitPoint] using h
  · intro σ β δ δ' hd hβ
    have h := (P.unitPoint_stabilizer_sign hy hmy σ β ((P.isGaloisImage_iff σ β β).mp hβ)).2 δ δ' hd
    simpa only [P.isGaloisImage_iff] using h

end GaloisCompatiblePinningData

/-- Galois stability up to sign in KP Fact 2.9.13 and the refining-pinning case of
Lemma 2.9.14. -/
theorem quasiSplitChevalleySteinbergSystem : QuasiSplitChevalleySteinbergSystemStatement.{u} := by
  intro k K _ _ _ _ _ G _ P
  refine ⟨fun _ => P.isGaloisStableUpToSign_of_refinesPinning, ?_, ?_⟩
  · intro x hx hm
    obtain ⟨y, hy, -, hsign⟩ := P.exists_chevalleySteinbergSystem_of_refinesPinning hx hm
    exact ⟨y, hy, hsign⟩
  · obtain ⟨x, hx, hm⟩ := P.exists_refiningChevalleySystem
    obtain ⟨y, hy, hmy, -⟩ := P.exists_chevalleySteinbergSystem_of_refinesPinning hx hm
    exact ⟨y, hy, hmy⟩

end Langlands.GroupScheme
