import Langlands.Stabilization.Local.EndoscopicDescent
import Langlands.Stabilization.Local.EndoscopicThetaProof
import Langlands.Stabilization.Local.StableDescentProof

/-! # Regrouping the stable descent of endoscopic compact theta -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer CompactSystem StableSystem

universe u v w r t k l p z m n h j

private theorem kernel_card {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    (f : X →* Y) (g : Y →* Z) (hf : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  have hle : f.ker ≤ (g.comp f).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  have he : (g.comp f).ker.map f = g.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩
  rw [← Subgroup.relIndex_mul_card f.ker (g.comp f).ker, inf_eq_left.mpr hle,
    Subgroup.relIndex_ker, he, mul_comm]

theorem CentreSquare.Realizes.factor {D : CentreSquare.{n}} {i e d j : ℂ} {m : ℕ}
    (h : D.Realizes i e d j m) : i * e = (m : ℂ)⁻¹ * (d * j) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have he := congrArg (fun p : D.X →* D.T => Nat.card p.ker) D.comm
  rw [kernel_card _ _ D.onto_f, kernel_card _ _ D.onto_p₂] at he
  calc
    _ = d * (↑(Nat.card D.f.ker * Nat.card D.g.ker) : ℂ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv_rev]; ring
    _ = _ := by rw [he, Nat.cast_mul, mul_inv_rev]; ring

variable {U : Type p} [AddCommGroup U] [Module ℂ U]

private theorem collapse {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (π : I → Option J) (a : I → ℂ) (b : J → ℂ) (f : I → U) (g : J → U)
    (hn : ∀ i, π i = none → a i = 0)
    (hs : ∀ j, let A := univ.filter fun i => π i = some j
      (A.Nonempty ∨ b j = 0) ∧ ∀ i ∈ A, a i = (A.card : ℂ)⁻¹ * b j ∧ f i = g j) :
    ∑ i, a i • f i = ∑ j, b j • g j := by
  rw [← sum_fiberwise univ π, Fintype.sum_option]
  have zero : ∑ i ∈ univ.filter (fun i => π i = none), a i • f i = 0 := by
    exact sum_eq_zero fun i hi => by rw [hn i (mem_filter.mp hi).2, zero_smul]
  rw [zero, zero_add]
  refine sum_congr rfl fun j _ => ?_
  let A := univ.filter fun i => π i = some j
  obtain ⟨hne, hc⟩ := hs j
  calc
    _ = ∑ _i ∈ A, ((A.card : ℂ)⁻¹ * b j) • g j := by
      refine sum_congr rfl fun i hi => ?_
      rw [(hc i hi).1, (hc i hi).2]
    _ = _ := by
      rw [sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, ← mul_assoc]
      rcases hne with hne | hz
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'), one_mul]
      · rw [hz, mul_zero]

private theorem stable_input {κ : Type m} {C D : κ → Tests.{u,v}} {W : Type k}
    [Group W] [TopologicalSpace W] (T : StableSystem.{u,v,m,h,k} C D W) (lower : Row C U)
    {K L : κ} (e : K = L) (x : (C K).Q) (y : (D L).Q)
    (hy : T.proj L (e ▸ x) = y) (hd : T.Descends lower L) :
    T.subtract lower K x = T.stable lower L y := by
  subst L
  rw [← hy, (T.descends_iff lower K).mp hd]

theorem relevant : RelevantStatement.{u,v,w,r,t,k,l,p,z,m,n,h,j} := by
  intro ι A B X W _ _ F S κ _ C D T J _ Y R E _ _ _ H _ P Q V _ _ U _ _
    base lower p c r hr hs hb hf hd x
  obtain ⟨π, hn, hf⟩ := hf
  let f := fun a : F.Param × κ => T.subtract lower a.2 (F.restricted S c a x)
  let g := fun b : Σ L, (R L).Param => T.stable lower ((R b.1).groupAt b.2)
    ((R b.1).transfer b.2 (r b.1 x))
  have eq : ∑ a : F.Param × κ, (F.coeff a.1 * P.e (F.groupAt a.1) a.2) • f a =
      ∑ b : Σ L, (R L).Param, (Q.d () b.1 * (R b.1).coeff b.2) • g b := by
    refine collapse π _ _ f g hn fun b => ⟨(hf b).1, ?_⟩
    intro a ha
    obtain ⟨⟨Z, hz⟩, e, he⟩ := (hf b).2 a ha
    exact ⟨hz.factor, stable_input T lower e _ _ (he x) (hd b.1 b.2)⟩
  rw [Fintype.sum_prod_type, Fintype.sum_sigma] at eq
  have hst := Coordinates.stableDescent S T P base lower p c hr hs hb
  simp only [theta_apply, stable, LinearMap.comp_apply, map_sum, map_smul, hst, Finset.smul_sum]
  simpa only [f, g, restricted, stable, LinearMap.comp_apply, mul_smul] using eq

theorem principalDescent : PrincipalDescentStatement.{u,v,w,r,t,k,p,z,m,n,h} := by
  intro ι A B W _ _ S κ _ C D T E _ _ _ H _ P V _ _ U _ _ base lower p c hb G x
  simpa only [principal_eq] using hb G x

theorem endoscopicDescent : EndoscopicDescentStatement.{u,v,w,r,t,k,l,p,z,m,n,h,j} :=
  ⟨relevant, principalDescent⟩

end Langlands.Stabilization.Local.EndoscopicFamily
