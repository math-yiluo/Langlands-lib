import Langlands.Stabilization.Ordinary.Spectral.RecursiveSlice

/-! Regrouping the recursive slices over the fibres of transfer. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscretePowers DiscreteCoverage

universe w u v
variable {F : Type} [Field F] [NumberField F] {Λ Κ : Type*}

namespace AdelicDiscrete

private theorem sum_fibre_comp {α : Type*} (a : α → Λ) (q : Λ → Κ) (κ : Κ)
    (r : Λ → Set α) (s : Set α)
    (hr : ∀ x ω, x ∈ r ω ↔ a x = ω) (hs : ∀ x, x ∈ s ↔ q (a x) = κ)
    (f : α → ℂ) (b : Λ → ℂ) (d : ℂ)
    (hb : ∀ ω, HasSum (fun x : r ω => f x.val) (b ω))
    (hd : HasSum (fun x : s => f x.val) d) :
    HasSum (fun ω : {ω // q ω = κ} => b ω.val) d := by
  let e : (Σ ω : {ω // q ω = κ}, ↥(r ω.val)) ≃ ↥s := {
    toFun := fun y => ⟨y.2.val, (hs _).mpr
      ((congrArg q ((hr _ _).mp y.2.property)).trans y.1.property)⟩
    invFun := fun x => ⟨⟨a x.val, (hs _).mp x.property⟩, ⟨x.val, (hr _ _).mpr rfl⟩⟩
    left_inv := by
      rintro ⟨⟨ω, hω⟩, ⟨x, hx⟩⟩
      obtain rfl := (hr x ω).mp hx
      rfl
    right_inv := fun _ => rfl }
  exact ((e.hasSum_iff (f := fun x : s => f x.val)).mpr hd).sigma fun ω => hb ω.val

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}

/-- Summing the finer ordinary slices over a single fibre retains precisely
the character terms in the coarser slice. -/
theorem ordinarySlice_fibre (L : D.Level) {t : ℝ}
    (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)
    (c : ∀ j, InfChar D j → Λ) (q : Λ → Κ) (κ : Κ) (x : Tests D) :
    HasSum (fun ω : {ω // q ω = κ} => ordinarySlice L he c ω.val x)
      (ordinarySlice L he (fun j => q ∘ c j) κ x) := by
  obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L x).exists
  let d := fun j => q ∘ c j
  refine sum_fibre_comp (α := D.Support t) (label c) q κ
    (fun ω => {π | D.tag π ∈ fibre c ω}) {π | D.tag π ∈ fibre d κ}
    (mem_fibre c) (fun π => mem_fibre d π κ)
    (fun π => aDisc D (D.tag π) * M.value (D.tag π) f)
    (fun ω => ordinarySlice L he c ω (extend M f)) _ ?_ ?_
  · intro ω
    rw [ordinarySlice_extend L he c ω M f (he M h f)]
    exact selected_expansion M t (fibre c ω) f (he M h f)
  · rw [ordinarySlice_extend L he d κ M f (he M h f)]
    exact selected_expansion M t (fibre d κ) f (he M h f)

end AdelicDiscrete

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,v} A)

theorem residualSlice_fibre (i : ι) (p : P.Ω i → Λ) (q : Λ → Κ) (κ : Κ)
    (t : ℝ) (x : (A.site i).Test) :
    HasSum (fun ω : {ω // q ω = κ} => P.residualSlice i p ω.val t x)
      (P.residualSlice i (q ∘ p) κ t x) := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    simp only [P.residualSlice_eq, LinearMap.sub_apply]
    refine (ordinarySlice_fibre (A.site i).level ((A.site i).estimated t)
      (fun j => p ∘ P.coord i j) q κ x).sub ?_
    unfold properSlice
    apply A.combine_hasSum
    intro c _
    exact ih (A.next i c) (A.decrease i c) (p ∘ P.push i c) _ _

/-- The term on a proper auxiliary group at a grouped source label,
before transfer and multiplication by the elliptic weight. -/
def auxiliarySlice (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) : A.ChildForms i :=
  fun c => P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)

theorem auxiliarySlice_hasSum (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ)
    (c : ProperClass (A.site i).S) (x : (A.site (A.next i c)).Test) :
    HasSum (fun ν : {ν // p (P.push i c ν) = ω} =>
      P.residualSlice (A.next i c) id ν.val (t + (A.link i c).shift) x)
      (P.auxiliarySlice i p ω t c x) :=
  P.residualSlice_fibre (A.next i c) id (p ∘ P.push i c) ω _ x

/-- The grouped kernel condition follows from individual vanishing at all
auxiliary parameters lying above this label. -/
theorem sliceNull_of_fibres (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ)
    (h : ∀ c ν, p (P.push i c ν) = ω → (A.link i c).levels.kernel ≤ LinearMap.ker
      (P.residualSlice (A.next i c) id ν (t + (A.link i c).shift))) : P.SliceNull i p ω t := by
  intro c x hx
  apply LinearMap.mem_ker.mpr
  refine (P.auxiliarySlice_hasSum i p ω t c x).unique ?_
  exact hasSum_zero.congr_fun fun ν => LinearMap.mem_ker.mp (h c ν.val ν.property hx)

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
