import Langlands.Endoscopy.Tempered.MixedCycleStatement
import Langlands.Endoscopy.Tempered.BlockPermutation
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.CycleNormalizationProof
import Langlands.Representation.Tensor.ProductFiltration

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker
open FiniteTensor

universe u v w i g r o a e l b d

namespace MixedCycle
variable {H : Type e} [Group H] {m : ℕ}
  {V : Fin (m + 1) → Type b} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (ρ : ∀ j, Representation ℂ H (V j))
  {U : Subgroup H} {χ : U →* ℂˣ} (ℓ : ∀ j, functionals U χ (ρ j))

private theorem arrows (θ : H ≃* H)
    (h : ∀ j : Fin (m + 1), ∃ T : (ρ (finRotate (m + 1) j)).Equiv
        ((ρ j).comp (if j = Fin.last m then θ else MulEquiv.refl H).toMonoidHom),
      ∀ x, (ℓ j).val (T x) = (ℓ (finRotate (m + 1) j)).val x) :
    Nonempty ((external ρ).Equiv (external (fun _ : Fin (m + 1) => ρ 0))) ∧
      ∃ T : Extension θ (ρ 0), (ℓ 0).val.comp T.toLinearMap = (ℓ 0).val := by
  have step (j : Fin m) : ∃ T : (ρ j.succ).Equiv (ρ j.castSucc),
      ∀ x, (ℓ j.castSucc).val (T x) = (ℓ j.succ).val x := by
    have hr : finRotate (m + 1) j.castSucc = j.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
      simp
    have hs := h j.castSucc
    rw [hr, ite_eq_right (Fin.castSucc_lt_last j).ne] at hs
    exact hs
  have link (j : Fin (m + 1)) : ∃ T : (ρ j).Equiv (ρ 0),
      ∀ x, (ℓ 0).val (T x) = (ℓ j).val x := by
    induction j using Fin.induction with
    | zero => exact ⟨Representation.Equiv.refl _, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨A, ha⟩ := step j
      obtain ⟨B, hb⟩ := ih
      exact ⟨A.trans B, fun x => (hb (A x)).trans (ha x)⟩
  choose P hp using link
  have hw := h (Fin.last m)
  rw [finRotate_last, ite_eq_left rfl] at hw
  obtain ⟨Q, hq⟩ := hw
  let T := Q.toLinearEquiv.trans (P (Fin.last m)).toLinearEquiv
  refine ⟨⟨FiniteTensorFiltration.externalCongr (σ := fun _ => ρ 0) P⟩,
    Representation.Equiv.mk T ?_, LinearMap.ext (fun x => (hp _ (Q x)).trans (hq x))⟩
  intro g
  ext x
  change P _ (Q (ρ 0 g x)) = ρ 0 (θ g) (P _ (Q x))
  have he : Q (ρ 0 g x) = ρ (Fin.last m) (θ g) (Q x) :=
    Representation.IntertwiningMap.isIntertwining _ _ Q.toIntertwiningMap g x
  rw [he]
  exact Representation.IntertwiningMap.isIntertwining _ _ (P _).toIntertwiningMap _ _

private theorem productMember : productFunctional (fun j => (ℓ j).val) ∈
    functionals (cycleSubgroup U m) (cycleCharacter U m χ) (external ρ) := by
  let Ω := productFunctional (fun j => (ℓ j).val)
  intro u z
  have h : Ω.comp (external ρ u.val) = (cycleCharacter U m χ u : ℂ) • Ω := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [Ω, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      external_tprod, productFunctional_tprod, LinearMap.smul_apply, smul_eq_mul,
      cycleCharacter_apply, Units.coe_prod]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ =>
      (ℓ j).property ⟨u.val j, mem_cycleSubgroup.mp u.prop j⟩ (x j)
  exact LinearMap.congr_fun h z

end MixedCycle

open MixedCycle in
set_option maxHeartbeats 1200000 in
theorem mixedCycle : MixedCycleStatement.{u,v,w,i,g,r,o,a,e,l,b,d} := by
  classical
  intro W _ _ K B D G M hlow F _ E _ _ _ _ _ n hn _ _ _ _ _ σ hσ t μ _ m η hη U χ hχ
    V _ _ ρ ha ℓ hir hd hℓ τ Ω ν hext
  let θ := cycleTwist σ hσ n t
  let δ := fun j : Fin (m + 1) => if j = Fin.last m then θ else MulEquiv.refl _
  have hδ (g : Fin (m + 1) → GeneralLinear n E) (j : Fin (m + 1)) :
      η g j = δ j (g (finRotate (m + 1) j)) := by
    rw [hη]
    by_cases hj : j = Fin.last m <;> simp [δ, θ, hj]
  have hu (j : Fin (m + 1)) (x : U) : ∃ y : U, y.val = δ j x.val ∧ χ y = χ x := by
    dsimp only [δ]
    split
    · have hx : θ x.val ∈ U := by
        change x.val ∈ U.comap θ.toMonoidHom
        rw [show U.comap θ.toMonoidHom = U from hχ.1]
        exact x.property
      exact ⟨⟨_, hx⟩, rfl, hχ.2 x hx⟩
    · exact ⟨x, rfl, rfl⟩
  obtain ⟨A, hA, huniq, -, ⟨T, hT, -⟩, -⟩ :=
    (blockPermutation ρ (fun _ => U) (fun _ => χ) ℓ hir hd hℓ).2.2
      η (finRotate (m + 1)) δ hδ hu hext
  obtain ⟨ht, hw⟩ := arrows ρ ℓ θ (fun j => ⟨T j, LinearMap.congr_fun (hT j)⟩)
  refine ⟨((standardDescent (Quadratic W)).2 G M).2 n hn, ht, hw, ?_⟩
  intro Single hsrc
  have h0 : ℓ 0 ≠ 0 := fun h => hℓ 0 (congrArg Subtype.val h)
  have hspan (f : functionals U χ (ρ 0)) : ∃ c : ℂ, f = c • ℓ 0 := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ℓ 0) h0).mp (hd 0) f
    exact ⟨c, hc.symm⟩
  have hcyc := (glCycleSource.{u,v,w,i,g,r,o,a,e,l,b,d,b}).2 B D G M hlow n hn
    σ hσ t μ (ρ 0) (ha 0) U χ (ℓ 0) Single h0 hspan hsrc m η hη τ ht
  obtain ⟨htot, C, hC, hfix⟩ := cycleNormalization σ hσ n m t ν η (cycleSubgroup U m)
    (cycleCharacter U m χ) τ (isAdmissible_external ρ ha) (CycleMatch μ m Single) hcyc.2
  have heq : C = A := huniq C (hfix ⟨Ω, productMember ρ ℓ⟩)
  subst C
  exact ⟨hcyc.2, htot, A, hA, huniq, hfix, hC⟩

end Langlands.Endoscopy.Tempered
