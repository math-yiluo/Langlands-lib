import Langlands.Endoscopy.Weighted.WeylContinuousClass
import Langlands.Endoscopy.Weighted.WeylGaloisCup

/-! # Weyl descent in continuous Galois cohomology -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology BrauerComparison ClassFieldTheory.Local

variable {W : Type*} [Group W]

section Density
variable {Γ M : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommGroup M] [MulDistribMulAction Γ M] [MulDistribMulAction W M] {π : W →* Γ}

theorem ExtendsLocally.lift_cycle {a : W × W → M} (h : ExtendsLocally (Prod.map π π) a)
    (hd : DenseRange π) (ha : ∀ w (m : M), π w • m = w • m)
    (hl : ∀ m : M, IsLocallyConstant (fun g : Γ => g • m)) (hc : IsMulCocycle₂ a) :
    IsMulCocycle₂ h.lift := by
  let f : Γ × Γ × Γ → M := fun p => h.lift (p.1 * p.2.1,p.2.2) * h.lift (p.1,p.2.1)
  let g : Γ × Γ × Γ → M := fun p => p.1 • h.lift p.2 * h.lift (p.1,p.2.1 * p.2.2)
  have hf : IsLocallyConstant f :=
    (h.lc.comp_continuous (show Continuous (fun p : Γ × Γ × Γ => (p.1 * p.2.1,p.2.2)) by
      fun_prop)).comp₂ (h.lc.comp_continuous (show Continuous
        (fun p : Γ × Γ × Γ => (p.1,p.2.1)) by fun_prop)) (· * ·)
  have hs : IsLocallyConstant (fun p : Γ × Γ × Γ => p.1 • h.lift p.2) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
    filter_upwards [(h.lc.comp_continuous continuous_snd).eventually_eq p,
      ((hl (h.lift p.2)).comp_continuous continuous_fst).eventually_eq p] with q h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁,h₂]
  have hg : IsLocallyConstant g := hs.comp₂ (h.lc.comp_continuous
    (show Continuous (fun p : Γ × Γ × Γ => (p.1,p.2.1 * p.2.2)) by fun_prop)) (· * ·)
  have he : f = g := by
    let : TopologicalSpace M := ⊥
    let : DiscreteTopology M := ⟨rfl⟩
    apply (hd.prodMap (hd.prodMap hd)).equalizer hf.continuous hg.continuous
    funext ⟨r,s,t⟩
    have e (x y) : h.lift (π x,π y) = a (x,y) := h.restrict (x,y)
    change h.lift (π r * π s,π t) * h.lift (π r,π s) =
      π r • h.lift (π s,π t) * h.lift (π r,π s * π t)
    rw [← map_mul, ← map_mul, e, e, e, e, ha, hc]
  exact fun r s t => congrFun he (r,s,t)

end Density

universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]

theorem lc_unit_action (F : Type u) [Field F] [Algebra F Ω] [Algebra.IsIntegral F Ω]
    (m : Ωˣ) : IsLocallyConstant (fun g : Gal(Ω/F) => g • m) := by
  let a : discreteUnitsRepresentation F Ω := Additive.ofMul m
  have h : Continuous (fun g : Gal(Ω/F) => (g,a)) := continuous_id.prodMk continuous_const
  have k := (IsLocallyConstant.iff_continuous _).mpr ((continuous_unitAction F Ω).comp h)
  exact k.comp (fun x : discreteUnitsRepresentation F Ω => Additive.toMul (x : Additive Ωˣ))

variable [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)

/-- Extend the factor set to the Galois group before taking its class. -/
def ExtendsLocally.unitClass {a : W × W → Ωˣ} (h : ExtendsLocally (Prod.map π π) a)
    (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m) (hc : IsMulCocycle₂ a) :
    continuousUnitCohomology F Ω 2 :=
  galoisClass h.lc (h.lift_cycle hd ha (lc_unit_action F) hc)

include hd ha in
theorem ExtendsLocally.unitClass_eq {a b : W × W → Ωˣ}
    (h : ExtendsLocally (Prod.map π π) a) (k : ExtendsLocally (Prod.map π π) b)
    (ca : IsMulCocycle₂ a) (cb : IsMulCocycle₂ b) {v : W → Ωˣ} (hv : ExtendsLocally π v)
    (he : ∀ r s, r • v s / v (r * s) * v r = a (r,s) / b (r,s)) :
    h.unitClass hd ha ca = k.unitClass hd ha cb := by
  have hs : LocallySplit (h.lift / k.lift) := by
    refine locallySplit_of_dense hd ha (lc_unit_action F) (h.lc.comp₂ k.lc (· / ·)) hv ?_
    intro r s
    exact (he r s).trans (congrArg₂ (· / ·) (h.restrict (r,s)) (k.restrict (r,s))).symm
  exact hs.galoisClass_eq _ _ _ _

section Twist
variable {H : Type} {U V A B R S : Type*} [Group H] [MulDistribMulAction H Ωˣ]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S}
  {K I : Type*} [Group K] {m : CoxeterMatrix I}
  {j i : W →* H} {ρ : K →* H} {α : W →* MulAut K}
  (T : Twist ρ j i α) (hx : X.IsCycle x) (hz : Y.IsCycle z)
  (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

/-- The continuous class at the indicated embedding of the acting group. -/
def ExtendsAlong.cupClass (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)
    (r : ExtendsAlong π j X p x z) (hj : ∀ w (a : Ωˣ), j w • a = w • a) :
    continuousUnitCohomology F Ω 2 :=
  (r.square hx hz h₀ h₁ E).unitClass hd ha (by
    intro a b c
    have h := (E.boundary (TorusLogCup.lift h₀ h₁ z) hz).cup_cycle hx (j a) (j b) (j c)
    rw [hj] at h
    simp only [map_mul]
    exact h)

include T in
theorem unit_twist (hj : ∀ g (a : Ωˣ), j g • a = g • a)
    (hm : ∀ k (a : Ωˣ), ρ k • a = a) (g : W) (a : Ωˣ) : i g • a = g • a := by
  rw [T.eq, mul_smul, hm, hj]

/-- The simple reflection tests compare the two classes in continuous H². -/
theorem continuous_descent (hj : ∀ g (a : Ωˣ), j g • a = g • a)
    (hm : ∀ k (a : Ωˣ), ρ k • a = a) (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (test : ∀ b, ReflectionTest E (ρ (cs.simple b)) x z)
    (r : ExtendsAlong π j X p x z) (w : ExtendsLocally π T.w) :
    r.cupClass hx hz E h₀ h₁ hd ha hj =
      (r.twist T w hx hz).cupClass hx hz E h₀ h₁ hd ha (unit_twist T hj hm) := by
  have h := galois_descent T hx hz π hd ha (lc_unit_action F) hj hm cs hp E h₀ h₁ test r w
  unfold ExtendsAlong.cupClass ExtendsLocally.unitClass
  exact h.galoisClass_eq _ _ _ _

end Twist
end Langlands.Endoscopy.Weighted.WeylCup
