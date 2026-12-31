import Langlands.Endoscopy.Weighted.ReferenceDiagramLifts
import Langlands.Endoscopy.Weighted.DiagramChamberDirection

/-! # The two sections on a common system of directions -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Principal WeylCup DiagramRootSymmetry Multiplicative
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

namespace AbsoluteWord
section Span
variable {J U U' M V : Type*} [Group J] [CommGroup U] [CommGroup U'] [CommGroup M]
  [AddCommGroup V] {I : Type} (w : I → V) (hw : Submodule.span ℤ (Set.range w) = ⊤)
  (f : V →+ Additive U) (m : U →* J)

include hw in
/-- Recover a sign in the coordinate torus from membership on generators. -/
theorem readSigns (j : M →* J) (hj : Function.Injective j)
    (h : ∀ i, m (f (w i)).toMul ∈ j.range) :
    ∃ a : V →+ Additive M, ∀ x, j (a x).toMul = m (f x).toMul := by
  have hmem (v : V) : m (f v).toMul ∈ j.range := by
    have hv : v ∈ Submodule.span ℤ (Set.range w) := by rw [hw]; trivial
    refine Submodule.span_induction (p := fun x _ => m (f x).toMul ∈ j.range) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i,rfl⟩; exact h i
    · rw [map_zero,toMul_zero,map_one]; exact j.range.one_mem
    · intro x y _ _ hx hy
      rw [map_add,toMul_add,map_mul]; exact j.range.mul_mem hx hy
    · intro n x _ hx
      rw [map_zsmul,toMul_zsmul,map_zpow]; exact j.range.zpow_mem hx n
  choose a ha using show ∀ x, ∃ y, j y = m (f x).toMul from hmem
  refine ⟨AddMonoidHom.mk' (fun x => Additive.ofMul (a x)) ?_,ha⟩
  intro x y
  apply Additive.toMul.injective
  apply hj
  change j (a (x + y)) = j (a x * a y)
  rw [ha,map_add,toMul_add,map_mul,map_mul,ha,ha]

include hw in
/-- Agreement in the ambient group extends from the simple labels to their lattice. -/
theorem compareSigns (g : V →+ Additive U') (k : U' →* J)
    (h : ∀ i, m (f (w i)).toMul = k (g (w i)).toMul) (x : V) :
    m (f x).toMul = k (g x).toMul := by
  have hx : x ∈ Submodule.span ℤ (Set.range w) := by rw [hw]; trivial
  refine Submodule.span_induction (p := fun v _ => m (f v).toMul = k (g v).toMul) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩; exact h i
  · simp
  · intro x y _ _ hx hy
    rw [map_add f,map_add g,toMul_add,toMul_add,map_mul,map_mul,hx,hy]
  · intro n y _ hy
    rw [map_zsmul f,map_zsmul g,toMul_zsmul,toMul_zsmul,map_zpow,map_zpow,hy]
end Span

variable {D Q : BasedDatum.{0,0,0}}

/-- Pull an endoscopic character back to the original lattice. -/
def pullCharacter (l : Q.X →ₗ[ℤ] D.X) {R : BasedDatum.{0,0,0}} (p : R.Y →+ D.Y) :
    Q.X →ₗ[ℤ] R.X :=
  R.datum.toPerfPair.symm.toLinearMap.comp (p.toIntLinearMap.dualMap.comp (D.datum.toLinearMap.comp l))

/-- Map cocharacters in the opposite direction. -/
def pushCocharacter (l : Q.X →ₗ[ℤ] D.X) {R : BasedDatum.{0,0,0}} (p : R.Y →+ D.Y) :
    R.Y →ₗ[ℤ] Q.Y :=
  Q.datum.flip.toPerfPair.symm.toLinearMap.comp (l.dualMap.comp (D.datum.flip.toLinearMap.comp p.toIntLinearMap))

variable {R : BasedDatum.{0,0,0}} (l : Q.X →ₗ[ℤ] D.X) (p : R.Y →+ D.Y)

theorem pullCharacter_pair (x : Q.X) (y : R.Y) :
    R.datum.toLinearMap (pullCharacter l p x) y = D.datum.toLinearMap (l x) (p y) :=
  DFunLike.congr_fun (R.datum.toPerfPair.apply_symm_apply ((D.datum.toLinearMap (l x)).comp p.toIntLinearMap)) y

theorem pushCocharacter_pair (x : Q.X) (y : R.Y) :
    D.datum.toLinearMap (l x) (p y) = Q.datum.toLinearMap x (pushCocharacter l p y) :=
  (DFunLike.congr_fun (Q.datum.flip.toPerfPair.apply_symm_apply
    ((D.datum.flip.toLinearMap (p y)).comp l)) x).symm

section Simple
variable (D : BasedDatum.{0,0,0})

theorem span_coroot : Submodule.span ℤ (Set.range fun i : D.base.support =>
    D.datum.flip.rootSpanMem ℤ i) = ⊤ := by
  simpa only [Set.image_eq_range] using! D.base.flip.spanIntRootSupport

theorem span_root : Submodule.span ℤ (Set.range fun i : D.base.support =>
    D.datum.rootSpanMem ℤ i) = ⊤ := by
  simpa only [Set.image_eq_range] using! D.base.spanIntRootSupport
end Simple
end AbsoluteWord

namespace WeylCup.Normalizers.Alignment
open AbsoluteWord
variable {Λ Γ J : Type} [Group Λ] [Group Γ] [Group J] {J' Y M N : Type*} [Group J']
  [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N} {π : J →* J'}
  [MulDistribMulAction Λ J] {B₀ : TwistedSpace J' Y} {T₀ : TwistedCoordinates Z B₀ π}
  [MulAction Λ Y] {A₀ : Normalizers T₀} {y : Y} {v : N}
  {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} {a : DiagramRootSymmetry C Λ}
  (d : A₀.Alignment y v) (L : SignedAction Γ a.orientation.signs)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  (z : G.Y) (hz : ∀ i : Roots C, a.positive i.val ↔ 0 < i.val z)
  (hzD : ∀ i ∈ D.base.support, 0 < D.datum.root' i (C.g z))
  [Fintype D.I] {p : AbsoluteWord.{0,0,0,0} D.I A₀.ambient} {r : Λ →* D.datum.Aut}
  (hr : ∀ g t, (r g).coweightEquiv (C.g t) = C.g (a.act g⁻¹ t))

section Geometry
variable {F : Type} [Field F] [CharZero F] {ε : D'.X →+ Additive Fˣ}
  {δ : Λ →* MulAut Fˣ} (c : a.orientation.Evaluation δ Z)
  (hc : HasDiagramCentralizerRoots C ε) (h : DiagramFolding C)
  [Fintype G.I] {q : AbsoluteWord.{0,0,0,0} G.I A₀.lie} {r' : Λ →* G.datum.Aut}
  (u : LatticeSection D p r D.datum.coroot) (w : LatticeSection G q r' G.datum.coroot)

/-- The two geometric sections, from a dominant cocharacter and transport
of the simple coroot signs in the two pinnings. -/
def geometricPair (hzG : ∀ i ∈ G.base.support, 0 < G.datum.root' i z)
    (hr' : ∀ g t, (r' g).coweightEquiv t = a.act g⁻¹ t)
    (hu : ∀ i : D.base.support, p.transport (u.sign (D.datum.coroot i)).toMul ∈ T₀.j.range)
    (hw : ∀ i : G.base.support, q.transport (w.sign (G.datum.coroot i)).toMul =
      A₀.g⁻¹ * p.transport (u.sign (C.g (G.datum.coroot i))).toMul * A₀.g)
    (hn : ∀ i : a.Pos, p.transport (u.sign (C.corootNorm i.val).val).toMul = T₀.j (c.coroot i.val (-1)))
    (hv : ∀ i : a.Pos, c.root i.val v = C.normValue hb ε i.val) :
    Σ x : L.Words c.coordinates T₀.j A₀.ambient A₀.lie A₀.g v
      (fun i => (e i).outerSign F) (fun i => (e i).innerSign (c.coordinates.root i v)),
      x.Sections D.I G.I := by
  let f := u.sign.comp (D.datum.flip.rootSpan ℤ).subtype.toAddMonoidHom
  let f' := w.sign.comp (G.datum.flip.rootSpan ℤ).subtype.toAddMonoidHom
  let k := (MulAut.conj A₀.g⁻¹).toMonoidHom.comp (p.m.comp p.j)
  let hread := readSigns _ (span_coroot D) f (p.m.comp p.j) T₀.j T₀.inj hu
  let b := hread.choose
  have hb' (x) : T₀.j (b x).toMul = p.transport (f x).toMul := hread.choose_spec x
  have hcmp := compareSigns _ (span_coroot G) f' (q.m.comp q.j)
    (u.sign.comp (C.g.comp (G.datum.flip.rootSpan ℤ).subtype).toAddMonoidHom) k
    (fun i => by simpa only [k,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
      inv_inv,transport] using! hw i)
  have ht (i : G.I) (x : D.datum.flip.rootSpan ℤ) (hx : C.g (G.datum.coroot i) = x.val) :
      q.transport (w.sign (G.datum.coroot i)).toMul = A₀.g⁻¹ * T₀.j (b x).toMul * A₀.g := by
    rw [hb']
    have ht := hcmp (G.datum.flip.rootSpanMem ℤ i)
    change q.transport (w.sign (G.datum.coroot i)).toMul = k (u.sign (C.g (G.datum.coroot i))).toMul at ht
    rw [hx] at ht
    simpa only [k,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,transport] using! ht
  have hnorm (i : a.Pos) : (b (C.corootNorm i.val)).toMul = c.coroot i.val (-1) :=
    T₀.inj ((hb' _).trans (hn i))
  have hp := C.positive_of_chamber hb a p.o z (u.positive_iff _ hzD) hz
  have ha (g i t) : diagramRestriction C (p.o.act (p.pull g) i) t =
      diagramRestriction C i (a.act g⁻¹ t) := by
    change D.datum.root' _ (C.g t) = D.datum.root' _ (C.g _)
    rw [u.root,hr]
  have hq := C.centralizer_chamber hb hc a q.o z (w.positive_iff _ hzG) hz
  have hg (g i t) : G.datum.root' (q.o.act (q.pull g) i) t = G.datum.root' i (a.act g⁻¹ t) := by
    rw [w.root,hr']
  let out := geometricOuter hb e he T₀.j p u.weyl hp ha c.coordinates.coroot f u.law hn
  let inn := geometricInner hb e he T₀.j A₀.g hc h q w.weyl hq hg c.coordinates.coroot b
    _ w.law ht hnorm (fun i => c.coordinates.root i v) hv
  exact ⟨d.ofSections c.coordinates L _ _ out.restriction inn.restriction out.labels inn.labels,
    p,q,out,inn⟩
end Geometry

section Dual
variable {Q : BasedDatum.{0,0,0}} {s : D.Y →+ Additive ℂˣ}
  (c : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z)
  (l : Q.X →ₗ[ℤ] D'.X) (hs : C.EndoscopicRoots s (fun i => l (Q.datum.root i)))
  (hi : Function.Injective (fun i => l (Q.datum.root i)))
  [Fintype Q.I] {q : AbsoluteWord.{0,0,0,0} Q.I A₀.lie} {r' : Λ →* Q.datum.Aut}
  (u : LatticeSection D p r D.datum.root) (w : LatticeSection Q q r' Q.datum.root)

/-- The two dual sections. The map from endoscopic characters to quotient
characters determines both lattice maps used in the comparison. -/
def dualPair (hzQ : ∀ i ∈ Q.base.support, 0 < Q.datum.root' i (pushCocharacter l T.π (C.g z)))
    (hr' : ∀ g t, (r' g).coweightEquiv (pushCocharacter l T.π (C.g t)) =
        pushCocharacter l T.π (C.g (a.act g⁻¹ t)))
    (hu : ∀ i : D.base.support, p.transport (u.sign (D.datum.root i)).toMul ∈ T₀.j.range)
    (hw : ∀ i : Q.base.support, q.transport (w.sign (Q.datum.root i)).toMul =
      A₀.g⁻¹ * p.transport (u.sign (pullCharacter l T.π (Q.datum.root i))).toMul * A₀.g)
    (hn : ∀ i : a.Pos, p.transport (u.sign (C.rootNorm i.val).val).toMul = T₀.j (c.coroot i.val (-1)))
    (hv : ∀ i : a.Pos, c.root i.val v = C.dualValue hb s i.val ∨
      c.root i.val v = (C.dualValue hb s i.val)⁻¹) :
    Σ x : L.Words c.coordinates T₀.j A₀.ambient A₀.lie A₀.g v
      (fun i => (e i).outerSign ℂ) (fun i => (e i).innerSign (c.coordinates.root i v)),
      x.Sections D.I Q.I := by
  let f := u.sign.comp (D.datum.rootSpan ℤ).subtype.toAddMonoidHom
  let f' := w.sign.comp (Q.datum.rootSpan ℤ).subtype.toAddMonoidHom
  let k := (MulAut.conj A₀.g⁻¹).toMonoidHom.comp (p.m.comp p.j)
  let hread := readSigns _ (span_root D) f (p.m.comp p.j) T₀.j T₀.inj hu
  let b := hread.choose
  have hb' (x) : T₀.j (b x).toMul = p.transport (f x).toMul := hread.choose_spec x
  have hcmp := compareSigns _ (span_root Q) f' (q.m.comp q.j)
    (u.sign.comp ((pullCharacter l T.π).comp (Q.datum.rootSpan ℤ).subtype).toAddMonoidHom) k
    (fun i => by simpa only [k,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
      inv_inv,transport] using! hw i)
  have ht (i : Q.I) (x : D.datum.rootSpan ℤ)
      (hx : ∀ t, D.datum.toLinearMap x.val t = D'.datum.toLinearMap (l (Q.datum.root i)) (T.π t)) :
      q.transport (w.sign (Q.datum.root i)).toMul = A₀.g⁻¹ * T₀.j (b x).toMul * A₀.g := by
    have he : pullCharacter l T.π (Q.datum.root i) = x.val := by
      apply D.datum.toPerfPair.injective
      exact LinearMap.ext fun t => (pullCharacter_pair l T.π _ t).trans (hx t).symm
    rw [hb']
    have ht := hcmp (Q.datum.rootSpanMem ℤ i)
    change q.transport (w.sign (Q.datum.root i)).toMul =
      k (u.sign (pullCharacter l T.π (Q.datum.root i))).toMul at ht
    rw [he] at ht
    simpa only [k,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,transport] using! ht
  have hnorm (i : a.Pos) : (b (C.rootNorm i.val)).toMul = c.coroot i.val (-1) :=
    T₀.inj ((hb' _).trans (hn i))
  have hp := C.positive_of_chamber hb a p.o z (u.positive_iff _ hzD) hz
  have ha (g i t) : diagramRestriction C (p.o.act (p.pull g) i) t =
      diagramRestriction C i (a.act g⁻¹ t) := by
    change D.datum.root' _ (C.g t) = D.datum.root' _ (C.g _)
    rw [u.root,hr]
  have hq := C.endoscopic_chamber hb hs a q.o z (fun i => by
    rw [pushCocharacter_pair]; exact w.positive_iff _ hzQ i) hz
  have hg (g i t) : D'.datum.toLinearMap (l (Q.datum.root (q.o.act (q.pull g) i))) (T.π (C.g t)) =
      D'.datum.toLinearMap (l (Q.datum.root i)) (T.π (C.g (a.act g⁻¹ t))) := by
    rw [pushCocharacter_pair,pushCocharacter_pair]
    change Q.datum.root' _ (pushCocharacter l T.π (C.g t)) = Q.datum.root' i _
    rw [w.root,hr']
  let out := dualOuter hb e he T₀.j p u.weyl hp ha c.coordinates.coroot f u.law hn
  let inn := dualInner hb e he T₀.j A₀.g l hs hi q w.weyl hq hg c.coordinates.coroot b
    _ w.law ht hnorm (fun i => c.coordinates.root i v) hv
  exact ⟨d.ofSections c.coordinates L _ _ out.restriction inn.restriction out.labels inn.labels,
    p,q,out,inn⟩
end Dual
end WeylCup.Normalizers.Alignment
end Langlands.Endoscopy.Weighted
