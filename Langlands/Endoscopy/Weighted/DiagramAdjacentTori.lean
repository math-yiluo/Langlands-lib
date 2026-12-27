import Langlands.Endoscopy.Weighted.AbsoluteTorusCover
import Langlands.Endoscopy.Weighted.DiagramWallPairs

/-! # Paired coordinates in the two degrees of the absolute torus complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
open Nonstandard DiagramRootSymmetry WeylCup Principal Multiplicative
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple) {r : Roots C} (p : C.WallPairs r)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}

/-- The two sums and Cartan entries needed in either order of the lattices. -/
structure InDatum (Q : RootDatum D.I X Y) : Prop where
  root : ∀ j, Q.root j.val = Q.root (p.leg j false) + Q.root (p.leg j true)
  coroot : ∀ j, Q.coroot j.val = Q.coroot (p.leg j false) + Q.coroot (p.leg j true)
  adjacent : ∀ j b, Q.pairing (p.leg j (!b)) (p.leg j b) = -1
  orthogonal : ∀ j k b c, j ≠ k → Q.pairing (p.leg j b) (p.leg k c) = 0

include hb in
theorem geometric : p.InDatum D.datum := ⟨p.root,p.coroot,p.adjacent hb,p.orthogonal hb⟩

include hb in
theorem dual : p.InDatum D.datum.flip := by
  refine ⟨p.coroot,p.root,?_,fun j k b c e => p.orthogonal hb k j c b (Ne.symm e)⟩
  intro j b
  have h := p.adjacent hb j (!b)
  rw [Bool.not_not] at h
  exact h

variable {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {K : Type} [CommGroup K] {U : AbsoluteTorus Q Z K}

def chars (U : AbsoluteTorus Q Z K) (b : Bool) : N →* (C.highestLifts r → K) :=
  MonoidHom.pi fun j => U.root (p.leg j b)

def cochars (U : AbsoluteTorus Q Z K) (b : Bool) : (C.highestLifts r → K) →* M :=
  MonoidHom.mk' (fun t => ∏ j : C.highestLifts r, U.coroot (p.leg j b) (t j)) (by
    intro t u
    simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib])

namespace InDatum
variable {p} (d : p.InDatum Q) (q : U.Cover)

include d in
theorem cartan (b c : Bool) (t : C.highestLifts r → K) :
    p.chars U b (q.π (p.cochars U c t)) = if b = c then t ^ 2 else t⁻¹ := by
  funext j
  change U.root (p.leg j b) (q.π (∏ k : C.highestLifts r, U.coroot (p.leg k c) (t k))) = _
  rw [q.roots_product (fun k => p.leg k c),Finset.prod_eq_single j]
  · split
    · next h => subst c; rw [Q.pairing_same,Pi.pow_apply]; norm_num
    · next h =>
        have he : b = !c := by cases b <;> cases c <;> simp_all
        rw [he,d.adjacent,zpow_neg_one,Pi.inv_apply]
  · intro k _ hk
    rw [d.orthogonal j k b c (Ne.symm hk),zpow_zero]
  · simp

/-- The simply connected coordinates use roots through the projection. -/
def sc : Adjacent M (C.highestLifts r → K) where
  α := (p.chars U false).comp q.π
  β := (p.chars U true).comp q.π
  a := p.cochars U false
  b := p.cochars U true
  aa t := d.cartan q false false t
  ab t := d.cartan q false true t
  ba t := d.cartan q true false t
  bb t := d.cartan q true true t

/-- The adjoint coordinates use coroots through the projection. -/
def ad : Adjacent N (C.highestLifts r → K) where
  α := p.chars U false
  β := p.chars U true
  a := q.π.comp (p.cochars U false)
  b := q.π.comp (p.cochars U true)
  aa t := d.cartan q false false t
  ab t := d.cartan q false true t
  ba t := d.cartan q true false t
  bb t := d.cartan q true true t

theorem projection (u : M) : (d.sc q).roots u = (d.ad q).roots (q.π u) := rfl

theorem highest (t : C.highestLifts r → K) : (d.sc q).highest t = U.coroots (C.highestLifts r) t := by
  change (∏ j : C.highestLifts r, U.coroot (p.leg j false) (t j)) * (∏ j : C.highestLifts r, U.coroot (p.leg j true) (t j)) =
    ∏ j : C.highestLifts r, U.coroot j.val (t j)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : Q.flip.rootSpanMem ℤ j.val = Q.flip.rootSpanMem ℤ (p.leg j false) +
      Q.flip.rootSpanMem ℤ (p.leg j true) := Subtype.ext (d.coroot j)
  unfold AbsoluteTorus.coroot
  rw [he,U.eval_add]

theorem highest_value (v : N) : U.roots (C.highestLifts r) v = (d.ad q).α v * (d.ad q).β v := by
  funext j
  have he : Q.rootSpanMem ℤ j.val = Q.rootSpanMem ℤ (p.leg j false) +
      Q.rootSpanMem ℤ (p.leg j true) := Subtype.ext (d.root j)
  change U.ad v (ofAdd (Q.rootSpanMem ℤ j.val)) = _
  rw [he,ofAdd_add,map_mul]; rfl

theorem kernel_highest {v : N} (hv : v ∈ (d.ad q).kernel) : U.roots (C.highestLifts r) v = 1 := by
  obtain ⟨ha,hb⟩ := (d.ad q).mem_kernel v |>.mp hv
  rw [d.highest_value q,ha,hb,mul_one]

include hb in
theorem kernel_iff (v : N) : v ∈ (d.ad q).kernel ↔ ∀ k ∈ C.lifts r, U.root k v = 1 := by
  rw [Adjacent.mem_kernel]
  constructor
  · rintro ⟨h₀,h₁⟩ k hk
    obtain ⟨j,b,rfl⟩ := p.covers hb (C.mem_lifts.mp hk)
    cases b
    · exact congrFun h₀ j
    · exact congrFun h₁ j
  · intro h
    exact ⟨funext fun j => h _ (C.mem_lifts.mpr (p.restrict j false)),
      funext fun j => h _ (C.mem_lifts.mpr (p.restrict j true))⟩

variable {h : Λ} {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g)

include ha in
theorem fixed_sc (hg : ∀ y, g y = y - ∑ j ∈ C.highestLifts r, (Q.root' j y) • Q.coroot j)
    (u : M) (hu : u ∈ (d.sc q).kernel) : Z.act₀ h u = u :=
  q.fixed ha hg u (d.kernel_highest q (v := q.π u) hu)

include ha in
theorem fixed_ad (hf : ∀ x, f x = x - ∑ j ∈ C.highestLifts r, (Q.coroot' j x) • Q.root j)
    (v : N) (hv : v ∈ (d.ad q).kernel) : Z.act₁ h v = v :=
  U.fixed ha hf v (d.kernel_highest q hv)

end InDatum
end Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs
