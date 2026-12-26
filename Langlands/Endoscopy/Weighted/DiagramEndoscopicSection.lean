import Langlands.Endoscopy.Weighted.DiagramEndoscopicProjection

/-! # The normalizer section of the dual endoscopic group -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry Principal
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {s : D.Y →+ Additive ℂˣ} {I : Type*} {u : I → D'.X} (hu : C.EndoscopicRoots s u)
  [Fintype D.I]

/-- Pullback of an endoscopic root to the original root lattice. -/
def endoscopicLift (hb : T.θ.indexEquiv '' D.simple = D.simple) (hu : C.EndoscopicRoots s u)
    (i : I) : D.datum.rootSpan ℤ :=
  let r := C.endoscopicIndex hb hu i
  innerPower (C.multiple r) (C.dualValue hb s r) • C.rootNorm r

include hb hu

theorem endoscopicLift_eq {i : I} {r : Roots C} (hi : C.endoscopicIndex hb hu i = r) :
    C.endoscopicLift hb hu i = innerPower (C.multiple r) (C.dualValue hb s r) • C.rootNorm r := by
  rw [← hi]; rfl

theorem endoscopicLift_apply (i : I) (x : D.Y) :
    D.datum.toLinearMap (C.endoscopicLift hb hu i).val x = D'.datum.toLinearMap (u i) (T.π x) := by
  let r := C.endoscopicIndex hb hu i
  let l := innerPower (C.multiple r) (C.dualValue hb s r)
  rw [(C.endoscopic_spec hb hu i).2]
  change D.datum.toLinearMap (l • (C.rootNorm r).val) x =
    D'.datum.toLinearMap (l • (C.orbitAt hb r).χ) (T.π x)
  rw [map_nsmul, LinearMap.smul_apply, map_nsmul, LinearMap.smul_apply, (C.norm_pair hb r).2]

theorem endoscopicLift_unique {i : I} {v : D.datum.rootSpan ℤ}
    (h : ∀ x, D.datum.toLinearMap v.val x = D'.datum.toLinearMap (u i) (T.π x)) :
    v = C.endoscopicLift hb hu i := by
  apply Subtype.ext
  apply (LinearMap.IsPerfPair.bijective_left D.datum.toLinearMap).injective
  exact LinearMap.ext fun x => (h x).trans (C.endoscopicLift_apply hb hu i x).symm

variable {Λ L : Type*} [Group Λ] [Group L]
  (a : DiagramRootSymmetry C Λ) (o : RootOrientation L I) (pull : Λ →* L)
  (hp : ∀ b, b ∈ o.pos ↔ a.positive (C.endoscopicIndex hb hu b).val)
  (ha : ∀ g b y, D'.datum.toLinearMap (u (o.act (pull g) b)) (T.π (C.g y)) =
    D'.datum.toLinearMap (u b) (T.π (C.g (a.act g⁻¹ y))))
  [Fintype I] {U J J' M : Type*} [CommGroup U] [Group J] [Group J'] [CommGroup M]
  [MulDistribMulAction L J] [MulDistribMulAction Λ J']
  {j : U →* J} {word : L → J} {t : I → U}
  (d : o.signs.Section (fun b => t b.val) j word)
  (m : J →* J') (hm : ∀ g x, m (pull g • x) = g • m x)
  {n : Λ → J'} (hn : ∀ g, m (word (pull g)) = n g)
  (k : M →* J') (ev : a.Pos → ℂˣ →* M)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)

include he in
/-- The inner sign label identity uses the quotient pullback on the root
lattice and the orbit sum evaluated at minus one. -/
theorem endoscopic_labels (hinj : Function.Injective u) (f : D.datum.rootSpan ℤ →+ Additive M)
    (ht : ∀ b (v : D.datum.rootSpan ℤ),
      (∀ x, D.datum.toLinearMap v.val x = D'.datum.toLinearMap (u b) (T.π x)) →
        m (j (t b)) = k (f v).toMul)
    (hf : ∀ i : a.Pos, (f (C.rootNorm i.val)).toMul = ev i (-1)) :
    ((C.endoscopicProjection a o pull hb hu hp ha).restriction (t := t) d m hm hn).Labels k
      (fun i => ev i ((e i).innerSign (C.dualValue hb s i.val))) := by
  apply RootOrientation.Projection.inner_labels _ d m hm hn k ev e (fun i => C.dualValue hb s i.val)
  · exact C.endoscopic_injective hb hu hinj
  · intro i hi
    rw [propext (he i)]
    exact innerPower_zero (fun e' => hi ((C.endoscopic_occurs hb hu i.val).mpr e'))
  · intro i b hb'
    rw [propext (he i),ht b _ (C.endoscopicLift_apply hb hu b),
      C.endoscopicLift_eq hb hu (r := i.val) (i := b) hb', map_nsmul, toMul_nsmul,hf,map_pow]

end Langlands.Endoscopy.Weighted.DiagramAmbient
