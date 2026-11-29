import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof
import Langlands.Representation.Tensor.FiniteRegrouping
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Factorization over a nonempty finite product of local groups -/

noncomputable section

open scoped TensorProduct

namespace Langlands.FiniteTensor

universe uI uG uW

private def equiv_of_comp_mulEquiv {G H V W : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ H V} {τ : Representation ℂ H W}
    (e : G ≃* H) (h : Representation.Equiv (ρ.comp e.toMonoidHom) (τ.comp e.toMonoidHom)) :
    ρ.Equiv τ :=
  Representation.Equiv.mk h.toLinearEquiv (fun g => by
    have hg := h.isIntertwining' (e.symm g)
    change h.toLinearEquiv.toLinearMap.comp (ρ (e (e.symm g))) =
      (τ (e (e.symm g))).comp h.toLinearEquiv.toLinearMap at hg
    simpa only [e.apply_symm_apply] using hg)

private def tprodEquivRight {G U V W : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G U) {π : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : π.Equiv τ) : (ρ.tprod π).Equiv (ρ.tprod τ) :=
  Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ U) e.toLinearEquiv) (fun g => by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    rw [show e.toLinearEquiv (π g v) = τ g (e.toLinearEquiv v) from
      LinearMap.congr_fun (e.isIntertwining' g) v])

private theorem exists_finSucc_factorization (m : ℕ) :
    ∀ (H : Fin (m + 1) → Type uG) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)]
      (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ ((i : Fin (m + 1)) → H i) W),
      IsAdmissible ρ → ρ.IsIrreducible →
        ∃ (V : Fin (m + 1) → ModuleCat.{uW} ℂ) (π : ∀ i, Representation ℂ (H i) (V i)),
          (∀ i, IsAdmissible (π i) ∧ (π i).IsIrreducible) ∧ Nonempty (ρ.Equiv (external π)) := by
  induction m with
  | zero =>
    intro H _ _ _ _ _ _ W _ _ ρ ha hi
    let e := evalOneContinuous H
    let ρ₀ := ρ.comp e.symm.toMonoidHom
    let V : Fin 1 → ModuleCat.{uW} ℂ := Fin.cons (ModuleCat.of ℂ W) Fin.elim0
    let π : ∀ i, Representation ℂ (H i) (V i) := Fin.cases ρ₀ (fun i => i.elim0)
    have hA : IsAdmissible ρ₀ := isAdmissible_comp_continuousMulEquiv ρ e.symm ha
    have hI : Representation.IsIrreducible ρ₀ := (isIrreducible_comp_continuousMulEquiv_iff ρ e.symm).2 hi
    refine ⟨V, π, Fin.cases ⟨hA, hI⟩ (fun i => i.elim0), ?_⟩
    have he : Representation.Equiv ((external π).comp e.symm.toMonoidHom) ρ₀ := singletonEquiv π
    exact ⟨(equiv_of_comp_mulEquiv e.symm.toMulEquiv he).symm⟩
  | succ m ih =>
    intro H _ _ _ _ _ _ W _ _ ρ ha hi
    let e := headTailContinuous H
    let ρ' := ρ.comp e.symm.toMonoidHom
    have ha' : IsAdmissible ρ' := isAdmissible_comp_continuousMulEquiv ρ e.symm ha
    have hi' : Representation.IsIrreducible ρ' := (isIrreducible_comp_continuousMulEquiv_iff ρ e.symm).2 hi
    obtain ⟨V₀, Wt, π₀, τ, ha₀, hi₀, hat, hit, ⟨f⟩⟩ :=
      admissibleProductFactorization (H 0) ((j : Fin (m + 1)) → H j.succ) W ρ' ha' hi'
    obtain ⟨Vt, πt, hπt, ⟨ft⟩⟩ := ih (fun j : Fin (m + 1) => H j.succ) Wt τ hat hit
    let V : Fin (m + 2) → ModuleCat.{uW} ℂ := Fin.cons V₀ Vt
    let π : ∀ i, Representation ℂ (H i) (V i) := Fin.cases π₀ πt
    refine ⟨V, π, Fin.cases ⟨ha₀, hi₀⟩ hπt, ?_⟩
    let snd := MonoidHom.snd (H 0) ((j : Fin (m + 1)) → H j.succ)
    let eT : Representation.Equiv (τ.comp snd) ((external πt).comp snd) :=
      Representation.Equiv.mk ft.toLinearEquiv (fun g => ft.isIntertwining' g.2)
    let eR := tprodEquivRight (π₀.comp (MonoidHom.fst _ _)) eT
    have h : Representation.Equiv ρ' ((external π).comp e.symm.toMonoidHom) :=
      f.trans (eR.trans (headTailEquiv π).symm)
    exact ⟨equiv_of_comp_mulEquiv e.symm.toMulEquiv h⟩

/-- Every irreducible admissible representation of a nonempty finite product
of locally profinite groups factors as an external tensor. The enumeration
identifies the factors with the original product coordinates. -/
def FiniteProductFactorizationStatement : Prop :=
  ∀ (I : Type uI) [Finite I] [Nonempty I] (H : I → Type uG)
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
    (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ ((i : I) → H i) W), IsAdmissible ρ → ρ.IsIrreducible →
    ∃ (m : ℕ) (e : Fin (m + 1) ≃ I) (V : Fin (m + 1) → ModuleCat.{uW} ℂ)
      (π : ∀ i, Representation ℂ (H (e i)) (V i)),
      (∀ i, IsAdmissible (π i) ∧ (π i).IsIrreducible) ∧
      Nonempty (Representation.Equiv (ρ.comp (reindexGroupContinuous H e).symm.toMonoidHom) (external π))

/-- Apply the two-factor existence theorem inductively and join the factors
using the head–tail tensor equivalence. -/
theorem finiteProductFactorization : FiniteProductFactorizationStatement.{uI, uG, uW} := by
  classical
  intro I _ _ H _ _ _ _ _ _ W _ _ ρ ha hi
  let := Fintype.ofFinite I
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  let e : Fin (m + 1) ≃ I := (finCongr hm.symm).trans (Fintype.equivFin I).symm
  let κ := reindexGroupContinuous H e
  let τ := ρ.comp κ.symm.toMonoidHom
  have ha' : IsAdmissible τ := isAdmissible_comp_continuousMulEquiv ρ κ.symm ha
  have hi' : Representation.IsIrreducible τ := (isIrreducible_comp_continuousMulEquiv_iff ρ κ.symm).2 hi
  obtain ⟨V, π, hπ, h⟩ := exists_finSucc_factorization m (fun i => H (e i)) W τ ha' hi'
  exact ⟨m, e, V, π, hπ, h⟩

end Langlands.FiniteTensor
