import Langlands.Endoscopy.Weighted.DiagramAdjacentTori
import Langlands.Endoscopy.Weighted.AbsolutePinningParameter

/-! # The twist and the reflection on adjacent torus coordinates -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
open Nonstandard DiagramRootSymmetry WeylCup Principal
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple) {r : Roots C} (p : C.WallPairs r)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {K : Type} [CommGroup K] {U : AbsoluteTorus Q Z K}

private def exchange {I : Type} (σ : Equiv.Perm I) (e : I → Bool) : MulAut ((I → K) × (I → K)) where
  toFun t := (fun j => if e j then t.2 (σ j) else t.1 (σ j),
    fun j => if e j then t.1 (σ j) else t.2 (σ j))
  invFun t := (fun j => if e (σ.symm j) then t.2 (σ.symm j) else t.1 (σ.symm j),
    fun j => if e (σ.symm j) then t.1 (σ.symm j) else t.2 (σ.symm j))
  left_inv t := by apply Prod.ext <;> funext j <;> simp <;> split <;> simp_all
  right_inv t := by apply Prod.ext <;> funext j <;> simp <;> split <;> simp_all
  map_mul' t u := by apply Prod.ext <;> funext j <;> simp <;> split <;> rfl

def tuple (t : D.I → K) : (C.highestLifts r → K) × (C.highestLifts r → K) :=
  (fun j => t (p.leg j false),fun j => t (p.leg j true))

/-- The permutation on the two columns of simple coordinates. -/
structure Twist (τ : Equiv.Perm D.I) (K : Type) [CommGroup K] where
  perm : MulAut ((C.highestLifts r → K) × (C.highestLifts r → K))
  apply : ∀ t, perm (p.tuple t) = p.tuple (t ∘ τ)

variable {p}

def twist (p : C.WallPairs r) (τ : Equiv.Perm D.I)
    (hτ : ∀ j, diagramRestriction C (τ j) = diagramRestriction C j)
    (hs : ∀ x y z, D.datum.root x = D.datum.root y + D.datum.root z →
      D.datum.root (τ x) = D.datum.root (τ y) + D.datum.root (τ z)) : p.Twist τ K := by
  choose e he using fun j => p.permutes hb j τ hτ hs
  refine ⟨exchange (C.onHighest r τ hτ) e,?_⟩
  intro t
  apply Prod.ext
  · funext j
    simp only [tuple,exchange,MulEquiv.coe_mk,Equiv.coe_fn_mk,Function.comp_apply,(he j).1]
    cases e j <;> rfl
  · funext j
    simp only [tuple,exchange,MulEquiv.coe_mk,Equiv.coe_fn_mk,Function.comp_apply,(he j).2]
    cases e j <;> rfl

theorem Twist.constant {τ : Equiv.Perm D.I} (L : p.Twist τ K) (t : K) :
    L.perm ((fun _ => t),(fun _ => t)) = ((fun _ => t),(fun _ => t)) := L.apply (fun _ => t)

namespace InDatum
variable (d : p.InDatum Q) (q : U.Cover) (L : p.Twist U.τ K)
  {h : Λ} {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g)
  (he : ∀ j b, g (Q.coroot (p.leg j b)) = -Q.coroot (p.leg j (!b)))

include L in
theorem differential (u : M) :
    (d.ad q).roots (Z.d u) = (d.sc q).roots u / L.perm ((d.sc q).roots u) := by
  let t := fun k => U.root k (q.π u)
  change p.tuple (fun k => U.root k (Z.d u)) = p.tuple t / L.perm (p.tuple t)
  rw [L.apply]
  exact Prod.ext (funext fun j => q.diff (p.leg j false) u) (funext fun j => q.diff (p.leg j true) u)

include ha he in
theorem reflect_member (b : Bool) (t : C.highestLifts r → K) :
    Z.act₀ h (p.cochars U b t) = (p.cochars U (!b) t)⁻¹ := by
  change Z.act₀ h (∏ j, U.coroot (p.leg j b) (t j)) = (∏ j, U.coroot (p.leg j (!b)) (t j))⁻¹
  rw [map_prod,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ => ha.coroot_inv (he j b) (t j)

/-- The action for the pinning adjustment with the pulled-back permutation. -/
def action : (d.sc q).Action (d.ad q) Z h where
  twist := L.perm
  diff := d.differential q L
  reflect₁ := reflect_member ha he false
  reflect₂ := reflect_member ha he true

include ha in
theorem reflect_value (hg : ∀ y, g y = y - ∑ j ∈ C.highestLifts r, (Q.root' j y) • Q.coroot j)
    (u : M) : (d.sc q).α (Z.act₀ h u) = ((d.sc q).β u)⁻¹ := by
  rw [q.reflect ha hg,d.highest_value q,← d.highest q]
  let R := d.sc q
  change R.α (u / R.highest (R.α u * R.β u)) = _
  rw [map_div,Adjacent.highest,MonoidHom.mul_apply,map_mul,R.aa,R.ab,sq,mul_inv_cancel_right]
  change R.α u / (R.α u * R.β u) = (R.β u)⁻¹
  rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel,one_mul]

end InDatum

variable {F : Type} [Field F] {U₀ : AbsoluteTorus Q Z Fˣ}

theorem Twist.fixed (L : p.Twist U₀.τ Fˣ) (d : p.InDatum Q) (q : U₀.Cover) {v : N} {c : D.I → Fˣ}
    (hc : U₀.FixedCoefficients (C.lifts r) v c) :
    (d.ad q).roots v * L.perm (p.tuple c) = p.tuple c := by
  rw [L.apply]
  exact Prod.ext (funext fun j => hc _ (C.mem_lifts.mpr (p.restrict j false)))
    (funext fun j => hc _ (C.mem_lifts.mpr (p.restrict j true)))

end Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
