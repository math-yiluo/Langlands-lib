import Langlands.Endoscopy.Weighted.DiagramChamberLift

/-! # Reorienting both words by their absolute sections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Principal WeylCup DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ}
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {I : Type} [Fintype I] {n m : Λ → J} {j : M →* J}

namespace AbsoluteWord

/-- An absolute section with its label products in the cochain torus
and Weyl lifts of the integral chambers. -/
structure Projected (u : AbsoluteWord I n) (a : DiagramRootSymmetry C Λ)
    (j : M →* J) (y : a.Pos → M) where
  p : a.orientation.Projection u.o u.pull
  t : I → u.U
  law : u.Law t
  labels : (p.restriction (t := t) law u.m u.equiv u.agrees).Labels j y
  lifts : ∀ {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i), ∃ l : ChamberLift w u, l.projection = p

namespace Projected
variable {u : AbsoluteWord I n} {y : a.Pos → M} (d : u.Projected a j y)
  {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

def restriction := d.p.restriction (t := d.t) d.law u.m u.equiv u.agrees

def lift : ChamberLift w u := (d.lifts w).choose

theorem chamber : d.restriction.Chamber w.signs (d.lift w).l := by
  have he : (d.lift w).projection = d.p := (d.lifts w).choose_spec
  have h := (d.lift w).sign
  rw [he] at h
  exact d.p.chamber h d.law u.m u.equiv u.agrees

theorem inversions (b : u.o.pos) :
    u.o.signs.neg ((d.lift w).l * u.pull h * (d.lift w).l⁻¹)
      (u.o.select (u.o.act (d.lift w).l b.val)) = true ↔ d.p.positiveIndex b = i := by
  rw [(d.lift w).inversions,show (d.lift w).projection = d.p from (d.lifts w).choose_spec]

end Projected

variable (hb : T.θ.indexEquiv '' D.simple = D.simple)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)
  (j : M →* J)
section Outer
variable [Fintype D.I] (u : AbsoluteWord D.I n) (d : WeylAction D u)
  (hp : ∀ i, i ∈ u.o.pos ↔ a.positive (C.primitiveRestriction hb i).val)
  (ha : ∀ g i y, diagramRestriction C (u.o.act (u.pull g) i) y =
    diagramRestriction C i (a.act g⁻¹ y))

/-- Ambient geometric labels come from absolute coroots. -/
def geometricOuter {K : Type} [Field K] (ev : a.Pos → Kˣ →* M)
    (f : D.datum.flip.rootSpan ℤ →+ Additive u.U)
    (ht : u.Law (fun b => (f (D.datum.flip.rootSpanMem ℤ b)).toMul))
    (hf : ∀ i : a.Pos, u.transport (f (C.corootNorm i.val)).toMul = j (ev i (-1))) :
    u.Projected a j (fun i => ev i ((e i).outerSign K)) where
  p := C.ambientProjection a u.o u.pull hb hp ha
  t b := (f (D.datum.flip.rootSpanMem ℤ b)).toMul
  law := ht
  labels := C.geometric_labels hb a u.o u.pull hp ha u.m u.equiv u.agrees j ev e he f ht hf
  lifts w := d.ambient w hb _ (fun _ => rfl)

/-- The dual ambient word uses absolute roots. -/
def dualOuter (ev : a.Pos → ℂˣ →* M) (f : D.datum.rootSpan ℤ →+ Additive u.U)
    (ht : u.Law (fun b => (f (D.datum.rootSpanMem ℤ b)).toMul))
    (hf : ∀ i : a.Pos, u.transport (f (C.rootNorm i.val)).toMul = j (ev i (-1))) :
    u.Projected a j (fun i => ev i ((e i).outerSign ℂ)) where
  p := C.ambientProjection a u.o u.pull hb hp ha
  t b := (f (D.datum.rootSpanMem ℤ b)).toMul
  law := ht
  labels := C.dual_labels hb a u.o u.pull hp ha u.m u.equiv u.agrees j ev e he f ht hf
  lifts w := d.ambient w hb _ (fun _ => rfl)

end Outer

section Inner
variable [Fintype D.I] (g : J)

def geometricInner {K : Type} [Field K] [CharZero K] {ε : D'.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots C ε) (h : DiagramFolding C)
    [Fintype G.I] (u : AbsoluteWord G.I m) (d : WeylAction G u)
    (hp : ∀ i, i ∈ u.o.pos ↔ a.positive (C.centralizerIndex hb hc i).val)
    (ha : ∀ g i y, G.datum.root' (u.o.act (u.pull g) i) y = G.datum.root' i (a.act g⁻¹ y))
    (ev : a.Pos → Kˣ →* M) (f : D.datum.flip.rootSpan ℤ →+ Additive M)
    (t : G.I → u.U) (ht : u.Law t)
    (hm : ∀ i x, C.g (G.datum.coroot i) = (x : D.datum.flip.rootSpan ℤ).val →
      u.transport (t i) = g⁻¹ * j (f x).toMul * g)
    (hf : ∀ i : a.Pos, (f (C.corootNorm i.val)).toMul = ev i (-1))
    (x : a.Pos → Kˣ) (hx : ∀ i, x i = C.normValue hb ε i.val) :
    u.Projected a ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => ev i ((e i).innerSign (x i))) where
  p := C.centralizerProjection a u.o u.pull hb hc hp ha
  t := t
  law := ht
  labels := by
    simp only [hx]
    apply C.centralizer_labels hb hc h a u.o u.pull hp ha ht u.m u.equiv u.agrees _ ev e he f _ hf
    simpa only [transport,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using hm
  lifts w := d.centralizer w hb hc _ (fun _ => rfl)

def dualInner {Q : BasedDatum.{0,0,0}} [Fintype Q.I] {s : D.Y →+ Additive ℂˣ}
    (l : Q.X →ₗ[ℤ] D'.X) (hu : C.EndoscopicRoots s (fun i => l (Q.datum.root i)))
    (hi : Function.Injective (fun i => l (Q.datum.root i)))
    (u : AbsoluteWord Q.I m) (d : WeylAction Q u)
    (hp : ∀ i, i ∈ u.o.pos ↔ a.positive (C.endoscopicIndex hb hu i).val)
    (ha : ∀ g i y, D'.datum.toLinearMap (l (Q.datum.root (u.o.act (u.pull g) i))) (T.π (C.g y)) =
      D'.datum.toLinearMap (l (Q.datum.root i)) (T.π (C.g (a.act g⁻¹ y))))
    (ev : a.Pos → ℂˣ →* M) (f : D.datum.rootSpan ℤ →+ Additive M)
    (t : Q.I → u.U) (ht : u.Law t)
    (hm : ∀ i (x : D.datum.rootSpan ℤ),
      (∀ z, D.datum.toLinearMap x.val z = D'.datum.toLinearMap (l (Q.datum.root i)) (T.π z)) →
      u.transport (t i) = g⁻¹ * j (f x).toMul * g)
    (hf : ∀ i : a.Pos, (f (C.rootNorm i.val)).toMul = ev i (-1))
    (x : a.Pos → ℂˣ) (hx : ∀ i, x i = C.dualValue hb s i.val ∨ x i = (C.dualValue hb s i.val)⁻¹) :
    u.Projected a ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => ev i ((e i).innerSign (x i))) where
  p := C.endoscopicProjection a u.o u.pull hb hu hp ha
  t := t
  law := ht
  labels := by
    have hx' (i : a.Pos) : (e i).innerSign (x i) = (e i).innerSign (C.dualValue hb s i.val) := by
      rcases hx i with h|h
      · rw [h]
      · rw [h,PinnedArgument.Row.innerSign_inv]
    simp only [hx']
    apply C.endoscopic_labels hb hu a u.o u.pull hp ha ht u.m u.equiv u.agrees _ ev e he hi f _ hf
    simpa only [transport,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using hm
  lifts w := d.endoscopic w hb l hu _ (fun _ => rfl)

end Inner
end AbsoluteWord

namespace WeylCup.SignedAction.Words
variable {K : Type*} [CommGroup K] {δ : Λ →* MulAut K} {X : TorusComplex Λ M N}
  {r : a.orientation.signs.Coordinates δ X} {L : SignedAction Γ a.orientation.signs}
  {g : J} {v : N} {A₀ B₀ : a.Pos → K} (x : L.Words r j n m g v A₀ B₀)
  {I' : Type} [Fintype I'] {u : AbsoluteWord I n} {u' : AbsoluteWord I' m}
  (p : u.Projected a j (fun i => r.coroot i (A₀ i)))
  (q : u'.Projected a ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B₀ i)))
  {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

/-- Evaluate the two transported absolute words in the same adjacent chamber. -/
def atChamber : x.ChamberWords w.signs :=
  x.chamberWords w.signs p.restriction q.restriction p.labels q.labels (p.chamber w) (q.chamber w)

end WeylCup.SignedAction.Words
end Langlands.Endoscopy.Weighted
