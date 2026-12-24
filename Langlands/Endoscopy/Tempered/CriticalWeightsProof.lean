import Langlands.Endoscopy.Tempered.CriticalWeightsStatement

/-! # Reading the weights and the unitary elliptic subset on a critical row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MokComponents WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M

namespace CriticalRow

variable {W₀ : Type U₁} [Group W₀] {R₀ : Type V₁} [Group R₀]
    {L : MatrixLGroup W₀} {ψ : ParameterImage L R₀} {Idx₀ : Type I} [Fintype Idx₀] {S : Signs Idx₀}
    {d : Determinants S ψ} {ρ ρ' : S.raw →+ Additive ψ.Components}

private theorem det_unique (h : ReadsDeterminants d ρ) (h' : ReadsDeterminants d ρ') : ρ' = ρ := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨g, hg⟩ := d.onto (Multiplicative.ofAdd t)
  change (d.det g).toAdd = t at hg
  rw [← hg]
  exact Additive.toMul.injective ((h'.2.2 g).trans (h.2.2 g).symm)

private theorem label_unique (h : ReadsDeterminants d ρ) {κ : Type} {odd : κ → Bool}
    {tag : κ → Idx₀} {e e' : Components odd ≃* ψ.Components}
    (l : ReadsLabels ρ odd tag e) (l' : ReadsLabels ρ odd tag e') : e = e' := by
  apply MulEquiv.ext
  intro c
  obtain ⟨a, ha⟩ := h.1 (Additive.ofMul (e c))
  change (ρ a).toMul = e c at ha
  have eq := e.injective (ha.symm.trans (l a))
  rw [eq]
  exact (l a).symm.trans (l' a)

private theorem single_even (A : S.Presentation.{I,x}) (j : Idx₀) (all : ∀ k, k = j)
    (mult : S.mult j = 2) (mem : ∃ a, Signs.InSum A .regular (A.project a))
    (hs : S.special = true) : Even (S.dim j) := by
  obtain ⟨_, t, _, reflect⟩ := mem
  have eq := t.property.2 hs
  change ∑ k, t.val k * (S.dim k : ZMod 2) = 0 at eq
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => (hk (all k)).elim),
    reflect j mult, one_mul] at eq
  exact ZMod.natCast_eq_zero_iff_even.mp eq

end CriticalRow

open CriticalRow

set_option maxHeartbeats 1200000 in
theorem criticalWeights :
    CriticalWeightsStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,V₁,M} := by
  intro row weights coeff ker kappa plane comp signs torus blocks mok weyl rank h P E
    Z Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ A T D₀ simple ψ B ρ hρ
  obtain ⟨ρ', hρ', labels, ell⟩ := comp signs torus ψ T.det
  have eqρ := det_unique hρ hρ'
  subst ρ'
  obtain ⟨_, regular, one⟩ := weights coeff ker kappa h D₀ simple ψ B
  refine ⟨fun _ => det_unique hρ, ?_, ?_, ?_, one rank⟩
  · intro α β hα hβ
    apply Equiv.ext
    intro c
    obtain ⟨t, rfl⟩ := E.A.onto c
    exact (hα t).trans (hβ t).symm
  · intro κ odd tag lab
    obtain ⟨loc, read⟩ := labels mok odd tag lab
    refine ⟨⟨loc, read, fun _ l => label_unique hρ l read⟩, ?_⟩
    intro f hf g
    apply f.injective
    rw [MulEquiv.apply_symm_apply]
    exact (hρ.2.2 g).symm.trans (hf _)
  · intro reg
    obtain ⟨base, unitary, single⟩ := regular plane comp signs torus blocks (A.regular reg)
    refine ⟨⟨_, base⟩, ?_, ?_⟩
    · intro outer q r le tag lab order loc read
      obtain ⟨fin, ⟨rot⟩⟩ := T.regular reg
      obtain ⟨loc', read', he⟩ := (ell B fin rot).2.2.2 mok q r tag lab order
      rw [label_unique hρ read' read] at he
      exact ⟨unitary mok weyl outer q r le tag lab order, he⟩
    · intro pres card inner
      obtain ⟨j, all⟩ := Fintype.card_eq_one_iff.mp card
      have pattern := E.pattern
      rw [reg] at pattern
      obtain ⟨i, hi⟩ := pattern.1
      rw [all i] at hi
      obtain ⟨_, _, _, _, a, _, mem, _⟩ :=
        row P pres E.L E.row E.A E.regime E.pattern E.plus E.reflects
      rw [reg] at mem
      exact single inner j all hi (single_even E.A j all hi ⟨a, mem⟩)

end Langlands.Endoscopy.Tempered
