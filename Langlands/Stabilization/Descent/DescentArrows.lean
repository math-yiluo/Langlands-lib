import Langlands.Stabilization.Descent.DescentProjection

/-! # The local complexes behind the three pairwise comparisons -/

noncomputable section

namespace Langlands.Stabilization.Descent

open TwistedElliptic
open scoped RestrictedProduct

universe u v w

/-- A local square for `I`, `I/Z(G)^θ`, `G` and `G♯`, in that order.
The second differential to the target is induced by `1-θ` on the torus of `G`. -/
structure DescentSquare where
  Γ : Type u
  [grp : Group Γ]
  [top : TopologicalSpace Γ]
  U : CoeffComplex Γ
  V : CoeffComplex Γ
  X : CoeffComplex Γ
  Y : CoeffComplex Γ
  [shortU : Subsingleton U.A]
  [shortV : Subsingleton V.A]
  [shortX : Subsingleton X.A]
  [shortY : Subsingleton Y.A]
  proj : U.Map V
  inc : U.Map X
  sharp : X.Map Y
  incSharp : V.Map Y
  squareB : ∀ b, incSharp.b (proj.b b) = sharp.b (inc.b b)
  squareC : ∀ c, incSharp.c (proj.c c) = sharp.c (inc.c c)
  onto : Function.Surjective proj.c
  θ : X.C ≃* X.C
  fixed : ∀ c, θ (inc.c c) = inc.c c
  T : Type u
  [grpT : CommGroup T]
  δ : Γ →* Monoid.End T
  ι : T →* X.C
  inj : Function.Injective ι
  n : Y.C →* T
  equiv : ∀ σ t, n (Y.γ σ t) = δ σ (n t)
  twist : ∀ x, ι (n (sharp.c x)) = x / θ x

attribute [instance] DescentSquare.grp DescentSquare.top DescentSquare.grpT
  DescentSquare.shortU DescentSquare.shortV DescentSquare.shortX DescentSquare.shortY

namespace DescentSquare

variable (L : DescentSquare.{u})

/-- The shifted torus giving local `H¹` in the first component. -/
abbrev first : CoeffComplex L.Γ where
  A := PUnit
  B := L.V.B
  C := PUnit
  α := 1
  β := L.V.β
  γ := 1
  f := 1
  g := 1
  naturalF := by intros; simp
  naturalG := by intros; rfl
  complex := by intros; rfl

/-- The complex of `Ssc → (1-θ)S`. -/
abbrev target : CoeffComplex L.Γ where
  A := PUnit
  B := L.Y.B
  C := L.T
  α := 1
  β := L.Y.β
  γ := L.δ
  f := 1
  g := L.n.comp L.Y.g
  naturalF := by intros; simp
  naturalG := by intro σ y; simp [L.Y.naturalG, L.equiv]
  complex := by intros; simp

private def forget {D : CoeffComplex L.Γ} [Subsingleton D.A]
    (b : D.B →* L.V.B) (h : ∀ σ x, b (D.β σ x) = L.V.β σ (b x)) :
    D.Map L.first where
  a := 1
  b := b
  c := 1
  actA := by intros; simp
  actB := h
  actC := by intros; simp
  squareF := by intro x; rw [Subsingleton.elim x 1, map_one]; exact map_one b
  squareG := by intro x; rfl

def left12 : L.U.Map L.first := L.forget L.proj.b L.proj.actB

def left13 : L.V.Map L.first := L.forget (MonoidHom.id _) (by intros; rfl)

/-- The map out of the shifted torus. Its last square uses a lift to the fixed torus. -/
def q1 : L.first.Map L.target where
  a := 1
  b := L.incSharp.b
  c := 1
  actA := by intros; simp
  actB := L.incSharp.actB
  actC := by intros; simp
  squareF := by intro x; exact map_one L.incSharp.b
  squareG := by
    intro (b : L.V.B)
    change 1 = L.n (L.Y.g (L.incSharp.b b))
    rw [← L.incSharp.squareG]
    obtain ⟨c,hc⟩ := L.onto (L.V.g b)
    apply L.inj
    rw [← hc, L.squareC, L.twist, L.fixed, div_eq_mul_inv, mul_inv_cancel, map_one]

def q2 : L.X.Map L.target where
  a := 1
  b := L.sharp.b
  c := L.n.comp L.sharp.c
  actA := by intros; simp
  actB := L.sharp.actB
  actC := by
    intro σ x
    exact (congrArg L.n (L.sharp.actC σ x)).trans (L.equiv _ _)
  squareF := by intro x; rw [Subsingleton.elim x 1, map_one]; exact map_one L.sharp.b
  squareG := fun x => congrArg L.n (L.sharp.squareG x)

def q3 : L.Y.Map L.target where
  a := 1
  b := MonoidHom.id _
  c := L.n
  actA := by intros; simp
  actB := by intros; rfl
  actC := L.equiv
  squareF := by intro x; rw [Subsingleton.elim x 1, map_one]; rfl
  squareG := by intro x; rfl

/-- Local commutativity on continuous hypercohomology for each pair. -/
def Commutes : Prop :=
  (∀ t, L.q1.onH0 (L.left12.onH0 t) = L.q2.onH0 (L.inc.onH0 t)) ∧
  (∀ t, L.q1.onH0 (L.left13.onH0 t) = L.q3.onH0 (L.incSharp.onH0 t)) ∧
  (∀ t, L.q2.onH0 t = L.q3.onH0 (L.sharp.onH0 t))

variable {W : Type v} (M : W → DescentSquare.{u})

abbrev Adeles (K : ∀ v, Subgroup (M v).target.H0) :=
  Πʳ v, [(M v).target.H0, K v]

/-- Two global values obtained by reducing adelic classes whose entries
come from the same local inputs along the two paths. -/
def Via {K : ∀ v, Subgroup (M v).target.H0} {Q : Type w} [CommGroup Q]
    (reduce : Adeles M K →* Q) (D : ∀ v, CoeffComplex (M v).Γ)
    (f g : ∀ v, (D v).H0 → (M v).target.H0) (x y : Q) : Prop :=
  ∃ (t : ∀ v, (D v).H0) (a b : Adeles M K),
    (∀ v, a v = f v (t v)) ∧ (∀ v, b v = g v (t v)) ∧ reduce a = x ∧ reduce b = y

end DescentSquare

open DescentSquare

/-- Pairwise compatibility from local torus squares and adelic factorization. -/
def DescentArrowsStatement : Prop :=
  (∀ L : DescentSquare.{u}, L.Commutes) ∧
  ∀ (W : Type v) (M : W → DescentSquare.{u}) (K : ∀ v, Subgroup (M v).target.H0)
    (Q : Type w) [CommGroup Q] [TopologicalSpace Q] (reduce : Adeles M K →* Q)
    (Q₁ Q₂ Q₃ : Type w) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    (R : DescentDiagram Q₁ Q₂ Q₃) (a : Q₁ →ₜ* Q) (b : Q₂ →ₜ* Q) (c : Q₃ →ₜ* Q),
    (∀ i, Via M reduce (fun v => (M v).U)
      (fun v t => (M v).q1.onH0 ((M v).left12.onH0 t))
      (fun v t => (M v).q2.onH0 ((M v).inc.onH0 t)) (a (R.l12 i)) (b (R.r12 i))) →
    (∀ j, Via M reduce (fun v => (M v).V)
      (fun v t => (M v).q1.onH0 ((M v).left13.onH0 t))
      (fun v t => (M v).q3.onH0 ((M v).incSharp.onH0 t)) (a (R.l13 j)) (c (R.r13 j))) →
    (∀ k, Via M reduce (fun v => (M v).X)
      (fun v t => (M v).q2.onH0 t)
      (fun v t => (M v).q3.onH0 ((M v).sharp.onH0 t)) (b (R.l23 k)) (c (R.r23 k))) →
    R.Compatible a b c

end Langlands.Stabilization.Descent
