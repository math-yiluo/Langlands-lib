import Langlands.Endoscopy.Weighted.CentralProjection.FixedDual
import Langlands.Topology.ComplexCharacterExtension

/-! # Lifting fixed characters from the coroot lattice -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Multiplicative

universe u v w t

variable (D : BasedDatum)

private lemma act_coroot (a : D.datum.Aut) (κ : DualTorus D) (i : D.I) :
    dualAction D a κ (ofAdd (D.datum.coroot i)) =
      κ (ofAdd (D.datum.coroot (a.indexEquiv.symm i))) := by
  rw [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]

private lemma on_simple (i : D.simple) :
    D.base.flip.toWeightBasisInt i = D.datum.corootSpanMem ℤ i := by
  exact Subtype.ext (D.base.flip.coe_toWeightBasisInt_apply i)

private lemma cover_ext {κ κ' : CoverTorus D}
    (h : ∀ i : D.simple, κ (ofAdd (D.datum.corootSpanMem ℤ i)) =
      κ' (ofAdd (D.datum.corootSpanMem ℤ i))) : κ = κ' := by
  have e : κ.toAdditiveRight.toIntLinearMap = κ'.toAdditiveRight.toIntLinearMap := by
    apply D.base.flip.toWeightBasisInt.ext
    intro i
    exact (congrArg κ.toAdditiveRight.toIntLinearMap (on_simple D i)).trans
      ((congrArg Additive.ofMul (h i)).trans
        (congrArg κ'.toAdditiveRight.toIntLinearMap (on_simple D i)).symm)
  exact MonoidHom.ext fun y => congrArg Additive.toMul (LinearMap.congr_fun e y.toAdd)

private lemma extend_simple (a : D.simple → ℂˣ) :
    ∃ χ : DualTorus D, ∀ i : D.simple, χ (ofAdd (D.datum.coroot i)) = a i := by
  let f := D.base.flip.toWeightBasisInt.constr ℤ (fun i => Additive.ofMul (a i))
  let j := (D.datum.corootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative
  have hj : Function.Injective j := fun _ _ h => congrArg ofAdd (Subtype.ext (congrArg toAdd h))
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension j hj
    f.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨χ, fun i => ?_⟩
  change (χ.comp j) (ofAdd (D.datum.corootSpanMem ℤ i)) = _
  rw [hχ, ← on_simple D i]
  change (f (D.base.flip.toWeightBasisInt i)).toMul = _
  rw [show f _ = _ from D.base.flip.toWeightBasisInt.constr_basis ℤ _ i]
  rfl

private lemma unit_roots (n : ℕ) (hn : 0 < n) :
    ∃ r : ℂˣ → ℂˣ, ∀ x, r x ^ n = x := by
  apply Classical.axiomOfChoice (β := fun _ : ℂˣ => ℂˣ) (r := fun x y => y ^ n = x)
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have hz0 : z ≠ 0 := by
    intro h
    apply x.ne_zero
    simpa [h, hn.ne'] using hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext hz⟩

theorem fixedDual : FixedDualStatement.{u,v,w,t} := by
  intro D Γ _ _ ρ hρ
  refine ⟨le_antisymm ?_ ?_, fun _ _ => rfl⟩
  · rintro _ ⟨κ, hκ, rfl⟩ g i
    change κ (ofAdd (D.datum.coroot ((ρ g).indexEquiv.symm i))) = κ (ofAdd (D.datum.coroot i))
    rw [← act_coroot, hκ g]
  · intro κ hκ
    obtain ⟨r, hr⟩ := unit_roots _ (Fintype.card_pos (α := Γ))
    obtain ⟨χ, hχ⟩ := extend_simple D fun i => r (κ (ofAdd (D.datum.corootSpanMem ℤ i)))
    let ψ (g : Γ) := dualAction D (ρ g) χ
    refine ⟨∏ g, ψ g, ?_, ?_⟩
    · intro g
      rw [map_prod]
      apply Fintype.prod_equiv (Equiv.mulLeft g)
      intro k
      change dualAction D (ρ g) (dualAction D (ρ k) χ) = dualAction D (ρ (g * k)) χ
      rw [map_mul, map_mul]
      rfl
    · apply cover_ext D
      intro i
      change (∏ g, ψ g) (ofAdd (D.datum.coroot i)) = _
      rw [MonoidHom.finsetProd_apply]
      have e (g : Γ) : ψ g (ofAdd (D.datum.coroot i)) =
          r (κ (ofAdd (D.datum.corootSpanMem ℤ i))) := by
        have hi : i.val ∈ (ρ g).indexEquiv '' D.simple := (hρ g).symm ▸ i.property
        obtain ⟨j, hj, he⟩ := hi
        have hj' : (ρ g).indexEquiv.symm i.val ∈ D.simple := by
          rw [← he, Equiv.symm_apply_apply]
          exact hj
        unfold ψ
        rw [act_coroot, hχ ⟨_, hj'⟩, hκ g i]
      simp only [e, Finset.prod_const, Finset.card_univ, hr]

end Langlands.Endoscopy.Weighted.CentralProjection
