import Langlands.Endoscopy.Tempered.CriticalKernelStatement

/-! # Localization of the kernel obstruction -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Langlands.Stabilization.StandardModel

universe u v w i g r o a I B O x c G V f h s b W Y k R d m n U₁ V₁ t l z y

private theorem reflected {Idx : Type I} [Fintype Idx] {S : Signs Idx} (a : S.raw)
    (reg : CriticalPlace.WeylRegular a) : ∀ j : {i // S.mult i = 2}, a.val j.val = 1 := by
  let z : {i // S.mult i = 2} → ℝ := fun j => if a.val j.val = 1 then 0 else 1
  have hz : z = 0 := reg z (fun j => by by_cases h : a.val j.val = 1 <;> simp [z, h])
  intro j
  by_contra h
  simpa [z, h] using congrFun hz j

private theorem finiteFixed {A : Type B} {J : Type I} [Finite J] (act : A → A)
    (coord : A → J → ℂˣ) (fibres : ∀ z, {t | coord t = z}.Finite)
    (inv : ∀ t j, coord (act t) j = (coord t j)⁻¹) : {t | act t = t}.Finite := by
  let sign : (J → Bool) → J → ℂˣ := fun e j => if e j then 1 else -1
  apply (Set.finite_iUnion fun e => fibres (sign e)).subset
  intro t ht
  change act t = t at ht
  refine Set.mem_iUnion.mpr ⟨fun j => decide (coord t j = 1), ?_⟩
  change coord t = _
  funext j
  have eq := inv t j
  rw [ht] at eq
  have square : (coord t j).val ^ 2 = 1 := by
    have hs : coord t j ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (coord t j * ·) eq).trans (mul_inv_cancel _)
    exact congrArg Units.val hs
  rcases sq_eq_one_iff.mp square with h | h
  · have h₁ : coord t j = 1 := Units.ext h
    simp [sign, h₁]
  · have hm : coord t j = -1 := Units.ext h
    simp [sign, hm]

set_option maxHeartbeats 1000000 in
theorem criticalKernel : CriticalKernelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,c,G,V,f,h,s,b,W,
    Y,k,R,d,m,n,U₁,V₁,t,l,z,y} := by
  intro P Idx inst L U compact S places deg p seed finite J N E D G₀ aff A
  constructor
  · choose τ hτ using A.archInfinite
    have inj : Function.Injective τ := by
      intro x y e
      exact Sum.inr.inj (Sum.inl.inj (A.inj ((hτ x).trans (by rw [e, hτ]))))
    have onto : Function.Surjective τ := by
      intro v
      obtain ⟨(j | j) | j, h⟩ := A.covers (.inl v) (by simp)
      · obtain ⟨_, eq⟩ := A.auxFinite j
        exact False.elim (Sum.inl_ne_inr (h.symm.trans eq))
      · exact ⟨j, Sum.inl.inj ((hτ j).symm.trans h)⟩
      · obtain ⟨_, eq⟩ := A.awayFinite j
        exact False.elim (Sum.inl_ne_inr (h.symm.trans eq))
    refine ⟨Equiv.ofBijective τ ⟨inj, onto⟩, hτ, ?_⟩
    intro e he
    exact Equiv.ext (fun j => Sum.inl.inj ((he j).symm.trans (hτ j)))
  · intro τ _
    obtain ⟨⟨v, hv, test⟩, mok⟩ := (deg.lifts p seed).2 finite
    obtain ⟨j, rfl⟩ := τ.surjective v
    refine ⟨j, hv, ?_⟩
    intro j' hj' mem
    have kernel : (U.diagram p).KernelTest (τ j') := by
      rcases hj' with rfl | h
      · exact test
      · exact mok h _ mem
    refine ⟨kernel, ?_⟩
    intro H σ W₀ grp M T gT ψ X Q det C s hs reg
    apply kernel (C.global (ψ.proj s))
    · rw [C.commutes, hs, map_one]
    · exact finiteFixed _ C.coord C.fibres
        (fun t j => C.invert s j (reflected _ reg j) t)

end Langlands.Endoscopy.Tempered
