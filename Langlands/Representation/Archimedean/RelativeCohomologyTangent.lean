import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Relative cochains on the tangent quotient -/

noncomputable section

open scoped BigOperators TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Group equivariance implies compact Lie algebra equivariance for weakly differentiable
coefficients along the tangent curves of a compatible pair. -/
theorem equivariantCochain_apply_lie [FiniteDimensional ℂ L] (hP : P.IsCompatible)
    (hρ : ∀ γ Y, P.IsTangent γ Y → ∀ (v : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π Y v)) 0)
    {q : ℕ} {f : L [⋀^Fin q]→ₗ[ℂ] V} (hf : f ∈ P.equivariantCochains ρ q)
    {X : L} (hX : X ∈ P.kAlgebra) (x : Fin q → L) :
    π X (f x) = ∑ i : Fin q, f (Function.update x i ⁅X, x i⁆) := by
  have hx : X ∈ Submodule.span ℂ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y} :=
    hP.kAlgebra_le_span_tangent X hX
  clear hX
  induction hx using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨γ, hγ⟩ := hY
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    let b := Module.finBasis ℂ L
    let e := b.equivFun
    let p : ℝ → Fin q → Fin (Module.finrank ℂ L) → ℂ :=
      fun t i => e (P.ad (γ t) (x i))
    have hp : HasDerivAt p (fun i => e ⁅Y, x i⁆) 0 :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
        change HasDerivAt (fun t => (b.coord j) (P.ad (γ t) (x i))) ((b.coord j) ⁅Y, x i⁆) 0
        exact hP.hasDerivAt_ad γ Y hγ (x i) (b.coord j)
    have hp0 : p 0 = fun i => e (x i) := by
      funext i
      simp [p, hP.tangent_zero γ Y hγ]
    let fℓ := (ℓ.compAlternatingMap f).toMultilinearMap
    let F : ContinuousMultilinearMap ℂ (fun _ : Fin q => Fin (Module.finrank ℂ L) → ℂ) ℂ :=
      ∑ j : Fin q → Fin (Module.finrank ℂ L),
        fℓ (fun i => b (j i)) • ContinuousMultilinearMap.compContinuousLinearMap
          (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin q) ℂ)
          (fun i => ContinuousLinearMap.proj (j i))
    have hF (a : Fin q → L) : F (fun i => e (a i)) = ℓ (f a) := by
      change F (fun i => e (a i)) = fℓ a
      calc
        _ = ∑ j : Fin q → Fin (Module.finrank ℂ L),
              (∏ i, b.coord (j i) (a i)) * fℓ (fun i => b (j i)) := by
          classical
          simp [F, e, Module.Basis.equivFun_apply, mul_comm]
        _ = fℓ (fun i => ∑ j, b.coord j (a i) • b j) := by
          rw [fℓ.map_sum]
          simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        _ = _ := congrArg fℓ (funext fun i => b.sum_repr (a i))
    have hFd := ((F.hasFDerivAt (p 0)).restrictScalars ℝ).comp_hasDerivAt 0 hp
    have hleft (t : ℝ) : F (p t) = ℓ (ρ (γ t) (f x)) := by
      exact (hF (fun i => P.ad (γ t) (x i))).trans (congrArg ℓ (hf (γ t) x))
    have hright : F.linearDeriv (p 0) (fun i => e ⁅Y, x i⁆) =
        ∑ i : Fin q, ℓ (f (Function.update x i ⁅Y, x i⁆)) := by
      rw [hp0, ContinuousMultilinearMap.linearDeriv_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hF]
      congr 1
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update_of_ne h]
    have hFd' : HasDerivAt (fun t => ℓ (ρ (γ t) (f x)))
        (∑ i : Fin q, ℓ (f (Function.update x i ⁅Y, x i⁆))) 0 := by
      change HasDerivAt (fun t => F (p t)) (F.linearDeriv (p 0) (fun i => e ⁅Y, x i⁆)) 0 at hFd
      rwa [funext hleft, hright] at hFd
    rw [map_sub, map_sum, (hρ γ Y hγ (f x) ℓ).unique hFd', sub_self]
  | zero =>
    simp
  | add Y Z _ _ hY hZ =>
    simp only [map_add, LinearMap.add_apply, hY, hZ, add_lie, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (f.map_update_add x i _ _).symm
  | smul a Y _ hY =>
    simp only [map_smul, LinearMap.smul_apply, hY, smul_lie, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (f.map_update_smul x i _ _).symm

/-- The compact group action on the tangent quotient of a pair. -/
def tangentAction : Representation ℂ K (L ⧸ P.kAlgebra.toSubmodule) :=
  P.ad.quotient P.kAlgebra.toSubmodule (fun k _ hx => P.ad_mem_kAlgebra k _ hx)

@[simp]
theorem tangentAction_apply_mkQ (k : K) (x : L) :
    P.tangentAction k (P.kAlgebra.toSubmodule.mkQ x) =
      P.kAlgebra.toSubmodule.mkQ (P.ad k x) := rfl

/-- The compact group action on an exterior power of the tangent quotient. -/
def tangentExteriorAction (q : ℕ) :
    Representation ℂ K (⋀[ℂ]^q (L ⧸ P.kAlgebra.toSubmodule)) where
  toFun k := exteriorPower.map q (P.tangentAction k)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' k k' := by
    rw [map_mul]
    exact exteriorPower.map_comp (P.tangentAction k') (P.tangentAction k)

@[simp]
theorem tangentExteriorAction_apply_ιMulti (q : ℕ) (k : K)
    (z : Fin q → L ⧸ P.kAlgebra.toSubmodule) :
    P.tangentExteriorAction q k (exteriorPower.ιMulti ℂ q z) =
      exteriorPower.ιMulti ℂ q (fun i => P.tangentAction k (z i)) :=
  exteriorPower.map_apply_ιMulti _ _

private theorem alternating_comp_section_eq {q : ℕ} (p : Submodule ℂ L)
    (s : (L ⧸ p) →ₗ[ℂ] L) (hs : ∀ z, p.mkQ (s z) = z)
    (f : L [⋀^Fin q]→ₗ[ℂ] V)
    (hf : ∀ (x : Fin q → L) (i : Fin q), x i ∈ p → f x = 0)
    (x : Fin q → L) :
    f (fun i => s (p.mkQ (x i))) = f x := by
  let y : Fin q → L := fun i => s (p.mkQ (x i))
  let w : Fin q → L := x - y
  have hw (i : Fin q) : w i ∈ p := by
    rw [← Submodule.Quotient.mk_eq_zero p]
    change p.mkQ (x i - s (p.mkQ (x i))) = 0
    rw [map_sub, hs, sub_self]
  have hx : w + y = x := sub_add_cancel _ _
  change f y = f x
  rw [← hx, f.map_add_univ]
  symm
  calc
    _ = f ((∅ : Finset (Fin q)).piecewise w y) := by
      apply Finset.sum_eq_single ∅
      · intro t _ ht
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        exact hf _ i (by simpa only [Finset.piecewise_eq_of_mem _ _ _ hi] using hw i)
      · simp
    _ = f y := by rw [Finset.piecewise_empty]

/-- The relative cochains of a compatible pair with differentiable coefficients are the compact
intertwiners from the exterior power of the tangent quotient. -/
def cochainsEquivTangentIntertwiners [FiniteDimensional ℂ L] (hP : P.IsCompatible)
    (hρ : ∀ γ Y, P.IsTangent γ Y → ∀ (v : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t => ℓ (ρ (γ t) v)) (ℓ (π Y v)) 0)
    (q : ℕ) : P.cochains ρ π q ≃ₗ[ℂ] (P.tangentExteriorAction q).IntertwiningMap ρ := by
  classical
  let p := P.kAlgebra.toSubmodule
  let mk := p.mkQ
  let wedge := exteriorPower.ιMulti ℂ q (M := L ⧸ p)
  let A := (P.tangentExteriorAction q).IntertwiningMap ρ
  let pull (T : A) : L [⋀^Fin q]→ₗ[ℂ] V := T.toLinearMap.compAlternatingMap (wedge.compLinearMap mk)
  let F : A →ₗ[ℂ] P.cochains ρ π q :=
    { toFun := fun T => by
        have he : pull T ∈ P.equivariantCochains ρ q := by
          intro k x
          change T (exteriorPower.ιMulti ℂ q (fun i => P.kAlgebra.toSubmodule.mkQ (P.ad k (x i)))) =
            ρ k (T (exteriorPower.ιMulti ℂ q (fun i => P.kAlgebra.toSubmodule.mkQ (x i))))
          simp only [← P.tangentAction_apply_mkQ, ← P.tangentExteriorAction_apply_ιMulti]
          exact Representation.IntertwiningMap.isIntertwining (P.tangentExteriorAction q) ρ T k _
        refine ⟨pull T, ⟨⟨?_, fun _ hY x => P.equivariantCochain_apply_lie hP hρ he hY x⟩, he⟩⟩
        intro x i hi
        change T (wedge (fun j => mk (x j))) = 0
        rw [wedge.map_coord_zero i ((Submodule.Quotient.mk_eq_zero p).mpr hi), map_zero]
      map_add' := fun T U => by apply Subtype.ext; ext; rfl
      map_smul' := fun c T => by apply Subtype.ext; ext; rfl }
  refine (LinearEquiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro T U h
    apply Representation.IntertwiningMap.ext
    apply exteriorPower.linearMap_ext
    ext z
    obtain ⟨x, hx⟩ := Function.Surjective.piMap (fun _ : Fin q => p.mkQ_surjective) z
    have h' := congrArg (fun c : P.cochains ρ π q => c.val x) h
    change T (wedge (fun i => mk (x i))) = U (wedge (fun i => mk (x i))) at h'
    exact hx ▸ h'
  · intro f
    obtain ⟨r, hr⟩ := Submodule.exists_isCompl p
    let s := r.subtype.comp (p.quotientEquivOfIsCompl r hr).toLinearMap
    have hs (z : L ⧸ p) : mk (s z) = z := Submodule.mk_quotientEquivOfIsCompl_apply hr z
    let g := exteriorPower.alternatingMapLinearEquiv (f.val.compLinearMap s)
    have hg (x : Fin q → L) : g (wedge (fun i => mk (x i))) = f.val x := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact alternating_comp_section_eq p s hs f.val f.prop.1.1 x
    let T : A :=
      { toLinearMap := g
        isIntertwining' := fun k => by
          apply exteriorPower.linearMap_ext
          ext z
          let x : Fin q → L := fun i => s (z i)
          have hz : (fun i => mk (x i)) = z := funext fun i => hs (z i)
          rw [← hz]
          change g (P.tangentExteriorAction q k (wedge (fun i => mk (x i)))) =
            ρ k (g (wedge (fun i => mk (x i))))
          have hkw : P.tangentExteriorAction q k (wedge (fun i => mk (x i))) =
              wedge (fun i => mk (P.ad k (x i))) := by
            simp only [wedge, mk, p, P.tangentExteriorAction_apply_ιMulti, P.tangentAction_apply_mkQ]
          rw [hkw, hg, hg]
          exact f.prop.2 k x }
    refine ⟨T, Subtype.ext ?_⟩
    exact AlternatingMap.ext hg

end Langlands.Archimedean.HarishChandraPair
