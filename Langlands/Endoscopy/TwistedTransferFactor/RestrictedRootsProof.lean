import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots
import Langlands.Endoscopy.TwistedTransferFactor.ChiOrbitProof

/-! # Descent of the second term and variation on all orbits -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor hiding rootArgument
open SimultaneousTransfer

universe u

section Grouping

variable {I : Type u} [Fintype I] {g : I → I}

private theorem existsSelection (hg : Function.Involutive g) :
    ∃ P : I → Prop, ∀ i, (P i ∨ P (g i)) ∧ (P i → P (g i) → g i = i) := by
  let e := Fintype.equivFin I
  refine ⟨fun i => e i ≤ e (g i), fun i => ?_⟩
  simp only [hg i]
  exact ⟨le_total _ _, fun h h' => e.injective (le_antisymm h' h)⟩

open Classical in
private theorem groupProduct (hg : Function.Involutive g) {P : I → Prop}
    (hP : ∀ i, (P i ∨ P (g i)) ∧ (P i → P (g i) → g i = i)) (f : I → ℂˣ) :
    ∏ i, f i = ∏ i : {i // P i}, if g i = i then f i else f i * f (g i) := by
  let e : {i : {i // P i} // ¬ g i = i} ≃ {j // ¬ P j} := {
    toFun i := ⟨g i, fun h => i.property ((hP i).2 i.val.property h)⟩
    invFun j := ⟨⟨g j, (hP j).1.resolve_left j.property⟩, by
      change ¬ g (g j) = g j
      rw [hg j]
      intro h
      exact j.property (h.symm ▸ (hP j).1.resolve_left j.property)⟩
    left_inv i := Subtype.ext (Subtype.ext (hg i))
    right_inv j := Subtype.ext (hg j) }
  calc
    _ = (∏ i : {i // P i}, f i) * ∏ j : {j // ¬ P j}, f j :=
      (Fintype.prod_subtype_mul_prod_subtype P f).symm
    _ = (∏ i : {i // P i}, f i) *
        ∏ i : {i // P i}, (if _ : g i = i then (1 : ℂˣ) else f (g i)) := by
      rw [Fintype.prod_dite, Finset.prod_const_one, one_mul]
      exact congrArg (_ * ·) (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      split_ifs <;> simp

end Grouping

namespace RestrictedRoots

variable {F : Type u} [Field F] (D : RestrictedRoots F)

private theorem negNorm {α : D.X} (hα : α ∈ D.R) (σ : D.K ≃ₐ[F] D.K) (h : D.ρ σ α = -α) :
    σ (D.z α : D.K) = (D.z α : D.K)⁻¹ := by
  rw [← D.norm_galois σ α hα, h, D.norm_neg α hα, Units.val_inv_eq_inv_val]

private theorem mk_rep (O : D.Orbit) : Quotient.mk (orbitSetoid D.ρ) (D.rep O) = O.val :=
  O.val.out_eq

private theorem opp_involutive : Function.Involutive D.opp := by
  intro O
  obtain ⟨σ, hσ⟩ : ∃ σ, D.ρ σ (-D.rep O) = D.rep (D.opp O) :=
    Quotient.exact (D.mk_rep (D.opp O))
  apply Subtype.ext
  rw [← D.mk_rep O]
  exact Quotient.sound (show ∃ σ, D.ρ σ (D.rep O) = -D.rep (D.opp O) from
    ⟨σ, by rw [← hσ, map_neg, neg_neg]⟩)

private theorem fixed_iff (O : D.Orbit) : D.opp O = O ↔ IsSymmetric D.ρ (D.rep O) := by
  constructor
  · intro h
    exact Quotient.exact ((congrArg Subtype.val h).trans (D.mk_rep O).symm)
  · intro h
    apply Subtype.ext
    exact (Quotient.sound (s := orbitSetoid D.ρ) h).trans (D.mk_rep O)

private def arg {α : D.X} (hα : α ∈ D.R) : D.Kˣ := Units.mk0 _ (D.regular _ hα)

private theorem arg_map {α : D.X} (hα : α ∈ D.R) (σ : D.K ≃ₐ[F] D.K) :
    Units.map (σ : D.K →* D.K) (D.arg hα) = D.arg (D.stable.galois_mem σ α hα) := by
  apply Units.ext
  change σ (rootArgument (D.b α) (D.s α) (D.z α) (D.a α)) =
    rootArgument (D.b (D.ρ σ α)) (D.s (D.ρ σ α)) (D.z (D.ρ σ α)) (D.a (D.ρ σ α))
  rw [D.flag_fixed σ α hα, D.dual_fixed σ α hα]
  exact mapRootArgument _ _ _ _ _ _ _ _ Iff.rfl Iff.rfl
    (D.norm_galois σ α hα).symm (D.adata.galois σ α hα).symm

private theorem arg_mem {α : D.X} (hα : α ∈ D.R) : D.arg hα ∈ rootFieldUnits D.ρ α := by
  intro σ hσ
  have h := D.arg_map hα σ
  simp only [arg, hσ] at h
  exact congrArg Units.val h

variable {D} {χ χ' : D.X → D.Kˣ → ℂˣ}

private theorem term_value (hχ : IsChiDatum D.ρ D.R χ) {α : D.X} (hα : α ∈ D.R) :
    (term (D := D) hχ hα).value = χ α (D.arg hα) := by
  unfold RootTerm.value term rootCharacter
  apply congrArg (χ α)
  apply Units.ext
  exact D.argument_val α hα

private theorem orbit_value (hχ : IsChiDatum D.ρ D.R χ) (O : D.Orbit)
    {α : D.X} (hα : α ∈ D.R) (h : Quotient.mk (orbitSetoid D.ρ) α = O.val) :
    ((product (D := D) hχ).term O).value = χ α (D.arg hα) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, D.ρ σ α = D.rep O := Quotient.exact ((D.mk_rep O).trans h.symm)
  have hv := hχ.galois σ α hα _ (D.arg_mem hα)
  rw [D.arg_map hα σ] at hv
  refine (term_value (D := D) hχ (D.rep_mem O)).trans ?_
  simpa only [arg, hσ] using hv

open Classical in
private theorem signedProduct (hχ : IsChiDatum D.ρ D.R χ) {P : D.Orbit → Prop}
    (hP : D.Selects P) :
    (product (D := D) hχ).deltaII = ∏ O : {O // P O},
      signedOrbitValue D.ρ χ (D.rep O) (D.arg (D.rep_mem O))
        (D.arg (D.stable.neg_mem _ (D.rep_mem O))) := by
  refine (groupProduct D.opp_involutive hP
    (fun O => ((product (D := D) hχ).term O).value)).trans ?_
  refine Finset.prod_congr rfl fun O _ => ?_
  have hp := orbit_value hχ O (D.rep_mem O) (D.mk_rep O)
  have hm := orbit_value hχ (D.opp O) (D.stable.neg_mem _ (D.rep_mem O)) rfl
  simp only [signedOrbitValue, D.fixed_iff, hp, hm]

private theorem arg_neg {α : D.X} (hα : α ∈ D.R)
    (hm : rootArgument (D.b α) (D.s α)⁻¹ (D.z α)⁻¹ (D.a (-α)) ≠ 0) :
    D.arg (D.stable.neg_mem _ hα) = Units.mk0 _ hm := by
  apply Units.ext
  simp only [arg, Units.val_mk0, D.flag_neg _ hα, D.dual_neg _ hα, D.norm_neg _ hα]

open Classical in
private theorem variation (hχ : IsChiDatum D.ρ D.R χ) (hχ' : IsChiDatum D.ρ D.R χ')
    {P : D.Orbit → Prop} {t : D.Orbit → D.Kˣ} (hP : D.Selects P) (ht : D.Lifts t) :
    (product (D := D) hχ').deltaII / (product (D := D) hχ).deltaII =
      D.multiplier P t χ χ' := by
  rw [signedProduct hχ' hP, signedProduct hχ hP, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun O _ => ?_
  have hα := D.rep_mem O
  obtain ⟨_, _, hm, _, _, h⟩ := chiOrbit D.adata hχ hχ' hα _ (D.norm_mem _ hα)
    (D.negNorm hα) (D.b _) (D.s _) (D.regular _ hα)
  rw [arg_neg (D := D) hα hm]
  exact h _ (ht O)

end RestrictedRoots

open RestrictedRoots

/-- The root product descends to the set of orbits and has the stated χ-variation. -/
theorem restrictedRoots : RestrictedRootsStatement.{u} := by
  intro F _ D
  refine ⟨D.opp_involutive, existsSelection D.opp_involutive, ?_,
    fun hχ => ⟨?_, fun hχ' => variation hχ hχ'⟩⟩
  · exact Classical.axiomOfChoice (fun O => existsOrbitLift D.adata (D.rep_mem O)
      (D.norm_mem _ (D.rep_mem O)) (D.negNorm (D.rep_mem O)))
  · intro r hr h
    refine Finset.prod_congr rfl fun O _ => ?_
    exact (orbit_value hχ O (hr O) (h O)).trans (term_value hχ (hr O)).symm

end Langlands.Endoscopy.TwistedTransferFactor
