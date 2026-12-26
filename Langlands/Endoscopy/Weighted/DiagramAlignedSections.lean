import Langlands.Endoscopy.Weighted.DiagramEndoscopicSection

/-! # Signed normalizer words from the four absolute sections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Principal WeylCup DiagramRootSymmetry
open scoped Classical

variable {Λ Γ : Type} [Group Λ] [Group Γ] {J J' Y M N : Type*} [Group J] [Group J']
  [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N} {π : J →* J'}
  [MulDistribMulAction Λ J] {B₀ : TwistedSpace J' Y} {T₀ : TwistedCoordinates Z B₀ π}
  [MulAction Λ Y] {A₀ : Normalizers T₀} {y : Y} {v : N}

/-- A normalizer word in the original coordinates, before specifying the
labels of its section or passing to the common directions. -/
structure AbsoluteWord (I : Type) (n : Λ → J) where
  L : Type*
  [groupL : Group L]
  G : Type*
  [groupG : Group G]
  [action : MulDistribMulAction L G]
  U : Type*
  [groupU : CommGroup U]
  o : RootOrientation L I
  j : U →* G
  word : L → G
  pull : Λ →* L
  m : G →* J
  equiv : ∀ h x, m (pull h • x) = h • m x
  agrees : ∀ h, m (word (pull h)) = n h

attribute [instance] AbsoluteWord.groupL AbsoluteWord.groupG AbsoluteWord.action AbsoluteWord.groupU

namespace AbsoluteWord
variable {I : Type} {n : Λ → J} (w : AbsoluteWord I n)

def Law (t : I → w.U) : Prop := w.o.signs.Section (fun i => t i.val) w.j w.word

def transport (x : w.U) := w.m (w.j x)

end AbsoluteWord

theorem PinnedArgument.Row.innerSign_inv (e : PinnedArgument.Row) {K : Type*} [Field K] (z : Kˣ) :
    e.innerSign z⁻¹ = e.innerSign z := by
  simp [innerSign, inv_eq_iff_eq_inv, inv_neg]

namespace WeylCup.Normalizers.Alignment
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} {a : DiagramRootSymmetry C Λ}
  (d : A₀.Alignment y v) (L : SignedAction Γ a.orientation.signs)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  [Fintype D.I] (p : AbsoluteWord D.I A₀.ambient)
  (hp : ∀ i, i ∈ p.o.pos ↔ a.positive (C.primitiveRestriction hb i).val)
  (ha : ∀ g i y, diagramRestriction C (p.o.act (p.pull g) i) y =
    diagramRestriction C i (a.act g⁻¹ y))

section Geometric
variable {F : Type} [Field F] [CharZero F] {ε : D'.X →+ Additive Fˣ}
  {δ : Λ →* MulAut Fˣ} (c : a.orientation.Evaluation δ Z)
  (hc : HasDiagramCentralizerRoots C ε) (h : DiagramFolding C)
  [Fintype G.I] (q : AbsoluteWord G.I A₀.lie)
  (hq : ∀ i, i ∈ q.o.pos ↔ a.positive (C.centralizerIndex hb hc i).val)
  (hg : ∀ g i y, G.datum.root' (q.o.act (q.pull g) i) y = G.datum.root' i (a.act g⁻¹ y))

/-- Derive the geometric word laws from transport of the absolute coroot
labels of the ambient group and its connected centralizer. -/
def geometricSections
    (f : D.datum.flip.rootSpan ℤ →+ Additive M) (f₀ : D.datum.flip.rootSpan ℤ →+ Additive p.U)
    (t : G.I → q.U)
    (h₀ : p.Law (fun b => (f₀ (D.datum.flip.rootSpanMem ℤ b)).toMul)) (h₁ : q.Law t)
    (hf₀ : ∀ x, p.transport (f₀ x).toMul = T₀.j (f x).toMul)
    (ht : ∀ i x, C.g (G.datum.coroot i) = (x : D.datum.flip.rootSpan ℤ).val →
      q.transport (t i) = A₀.g⁻¹ * T₀.j (f x).toMul * A₀.g)
    (hf : ∀ i : a.Pos, (f (C.corootNorm i.val)).toMul = c.coroot i.val (-1))
    (hv : ∀ i : a.Pos, c.root i.val v = C.normValue hb ε i.val) :
    L.Words c.coordinates T₀.j A₀.ambient A₀.lie A₀.g v
      (fun i => (e i).outerSign F) (fun i => (e i).innerSign (c.coordinates.root i v)) := by
  apply d.ofSections c.coordinates L _ _
    ((C.ambientProjection a p.o p.pull hb hp ha).restriction
      (t := fun b => (f₀ (D.datum.flip.rootSpanMem ℤ b)).toMul) h₀ p.m p.equiv p.agrees)
    ((C.centralizerProjection a q.o q.pull hb hc hq hg).restriction
      (t := t) h₁ q.m q.equiv q.agrees)
  · apply C.geometric_labels hb a p.o p.pull hp ha p.m p.equiv p.agrees T₀.j
      c.coordinates.coroot e he f₀ h₀
    intro i
    exact (hf₀ (C.corootNorm i.val)).trans (congrArg T₀.j (hf i))
  · have hv' : ∀ i, c.coordinates.root i v = C.normValue hb ε i.val := hv
    simp only [hv']
    apply C.centralizer_labels hb hc h a q.o q.pull hq hg h₁ q.m q.equiv q.agrees _
      c.coordinates.coroot e he f _ hf
    simpa only [AbsoluteWord.transport, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv] using ht
end Geometric

section Dual
variable {s : D.Y →+ Additive ℂˣ} {I : Type} {u : I → D'.X}
  (c : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z) (hu : C.EndoscopicRoots s u)
  [Fintype I] (q : AbsoluteWord I A₀.lie)
  (hq : ∀ i, i ∈ q.o.pos ↔ a.positive (C.endoscopicIndex hb hu i).val)
  (hg : ∀ g i y, D'.datum.toLinearMap (u (q.o.act (q.pull g) i)) (T.π (C.g y)) =
    D'.datum.toLinearMap (u i) (T.π (C.g (a.act g⁻¹ y))))

/-- The dual word laws use the original root lattice, allowing either
orientation of the norm coordinate on each dual row. -/
def dualSections (hinj : Function.Injective u)
    (f : D.datum.rootSpan ℤ →+ Additive M) (f₀ : D.datum.rootSpan ℤ →+ Additive p.U)
    (t : I → q.U)
    (h₀ : p.Law (fun b => (f₀ (D.datum.rootSpanMem ℤ b)).toMul)) (h₁ : q.Law t)
    (hf₀ : ∀ x, p.transport (f₀ x).toMul = T₀.j (f x).toMul)
    (ht : ∀ i (x : D.datum.rootSpan ℤ),
      (∀ z, D.datum.toLinearMap x.val z = D'.datum.toLinearMap (u i) (T.π z)) →
      q.transport (t i) = A₀.g⁻¹ * T₀.j (f x).toMul * A₀.g)
    (hf : ∀ i : a.Pos, (f (C.rootNorm i.val)).toMul = c.coroot i.val (-1))
    (hv : ∀ i : a.Pos, c.root i.val v = C.dualValue hb s i.val ∨
      c.root i.val v = (C.dualValue hb s i.val)⁻¹) :
    L.Words c.coordinates T₀.j A₀.ambient A₀.lie A₀.g v
      (fun i => (e i).outerSign ℂ) (fun i => (e i).innerSign (c.coordinates.root i v)) := by
  apply d.ofSections c.coordinates L _ _
    ((C.ambientProjection a p.o p.pull hb hp ha).restriction
      (t := fun b => (f₀ (D.datum.rootSpanMem ℤ b)).toMul) h₀ p.m p.equiv p.agrees)
    ((C.endoscopicProjection a q.o q.pull hb hu hq hg).restriction
      (t := t) h₁ q.m q.equiv q.agrees)
  · apply C.dual_labels hb a p.o p.pull hp ha p.m p.equiv p.agrees T₀.j
      c.coordinates.coroot e he f₀ h₀
    intro i
    exact (hf₀ (C.rootNorm i.val)).trans (congrArg T₀.j (hf i))
  · have hv' (i : a.Pos) : (e i).innerSign (c.coordinates.root i v) =
        (e i).innerSign (C.dualValue hb s i.val) := by
      change (e i).innerSign (c.root i.val v) = _
      rcases hv i with h|h
      · rw [h]
      · rw [h,PinnedArgument.Row.innerSign_inv]
    simp only [hv']
    apply C.endoscopic_labels hb hu a q.o q.pull hq hg h₁ q.m q.equiv q.agrees _
      c.coordinates.coroot e he hinj f _ hf
    simpa only [AbsoluteWord.transport, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv] using ht
end Dual

end WeylCup.Normalizers.Alignment
end Langlands.Endoscopy.Weighted
