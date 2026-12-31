import Langlands.Endoscopy.Classification.LocalPrincipalTranslatedFactors
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof

namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer
universe u g r b d
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : LocalGroup.{b}} {N : LocalGroup.{d}} {τ : MulAut M.X} {S : Row M N τ}
  {z : Subgroup.center M.X} {w : Subgroup.center N.X} {χ : ℂˣ}

private theorem pairing_eq {p q : PairingTerm F} (h : Bifactor.PairingRestriction p q) :
    p.deltaImp = q.deltaImp := by
  obtain ⟨f,g,hn,⟨a,ha⟩,c,hc⟩ := h
  have h₁ := p.pairing.change_right p.geometric (g.push q.dual) c
    p.geometric_cycle (g.cycle q.dual_cycle) (hc ▸ p.dual_cycle)
  have h₂ := q.pairing.change_left (f.push p.geometric) q.dual a
    (f.cycle p.geometric_cycle) q.dual_cycle (ha ▸ q.geometric_cycle)
  unfold PairingTerm.deltaImp
  rw [hc,h₁,ha,h₂,hn _ _ p.geometric_cycle q.dual_cycle]

theorem CentralTranslation.factor_step (C : CentralTranslation F S z w χ) (x : C.locus) :
    C.factor (C.step x) = χ * C.factor x := by
  have h := C.relative (C.step x) x
  obtain ⟨e,he⟩ := C.roots x
  have hroot : (C.data.roots x).deltaII = (C.data.roots (C.step x)).deltaII := by
    unfold RootProduct.deltaII
    exact Fintype.prod_equiv e _ _ he
  rw [Bifactor.relative, hroot, mul_inv_cancel, one_mul,
    ← pairing_eq (C.cycles x), C.scalar] at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem CentralTranslation.factor_power (C : CentralTranslation F S z w χ)
    (i : S.source) (n : ℕ) :
    C.factor (C.step^[n] (C.start i)) = χ ^ n * S.factor i.val := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, C.normalized, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', C.factor_step, ih, pow_succ', mul_assoc]

theorem translatedFactors_of_restriction
    (hb : Bifactor.LeviBifactorStatement.{u,max b d,g}) :
    TranslatedFactorsStatement.{u,g,r,b,d} := by
  intro F _ _ _ _ G H M N θ τ R S ι z w χ n h y
  obtain ⟨C,B,hB,hr,hp,h0⟩ := h
  let f := fun i => C.step^[n] (C.start i)
  obtain ⟨i,hi⟩ := h0 ⟨y.val,y.property⟩
  have hcmp := hb C.data B (fun x t => ∃ i, f i = x ∧ ι i = t)
    (by rintro _ _ ⟨j,rfl,rfl⟩; exact hr j)
    (by rintro _ _ ⟨j,rfl,rfl⟩ _ _ ⟨k,rfl,rfl⟩; exact hp j k)
  have he := hcmp.2 _ _ 1 C.relative hB
    ⟨f i,ι i,⟨i,rfl,rfl⟩,by rw [one_mul]; exact hi⟩ (f y) (ι y) ⟨y,rfl,rfl⟩
  rw [one_mul] at he
  exact he.symm.trans (C.factor_power y n)

theorem translatedFactors : TranslatedFactorsStatement.{u,g,r,b,d} :=
  translatedFactors_of_restriction Bifactor.leviBifactor

end Langlands.Endoscopy.Classification.PrincipalCuts
