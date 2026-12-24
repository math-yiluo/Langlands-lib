import Langlands.Stabilization.Descent.DescentArrows

/-! # The local boundary and the forward inclusion in the descent image lemma -/

noncomputable section

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u v w

namespace DescentSquare

variable (L : DescentSquare.{u})

/-- The geometric point groups of the simply connected cover and the ambient
group, together with the torus embeddings in the local diagram. -/
structure Ambient where
  S : Type u
  G : Type u
  [grpS : Group S]
  [grpG : Group G]
  [act : MulDistribMulAction L.Γ S]
  π : S →* G
  sc : L.Y.B →* S
  torus : L.X.C →* G
  equiv : ∀ σ t, sc (L.Y.β σ t) = σ • sc t
  injSC : Function.Injective sc
  injT : Function.Injective torus
  cover : ∀ t, π (sc (L.sharp.b t)) = torus (L.X.g t)
  preimage : ∀ s, π s ∈ torus.range → ∃ t, sc (L.sharp.b t) = s

attribute [instance] Ambient.grpS Ambient.grpG Ambient.act

namespace Ambient

variable {L} (P : L.Ambient)

/-- Lifts at one place and representatives for the three contributions and
the localization of the global cocycle. The letter `i` includes the map
from the simply connected cover of the centralizer. -/
structure Lifts where
  x : P.S
  i : P.S
  k : P.S
  y : P.S
  z : L.X.C
  zv : L.X.C
  b : L.X.C
  ζ : L.X.C
  fixed : L.θ ζ = ζ
  central : Commute (P.π i) (P.torus b)
  factor : P.torus zv * P.π x = P.torus ζ * P.π i * (P.torus b * P.π k)
  centralK : ∀ σ : L.Γ, k * (σ • k)⁻¹ ∈ Subgroup.center P.S
  one : L.first.cycles
  two : L.X.cycles
  three : L.Y.cycles
  base : L.target.cycles
  oneB : ∀ σ, P.sc (L.incSharp.b (one.val.2.1 σ)) = i * (σ • i)⁻¹
  twoB : ∀ σ, P.sc (L.sharp.b (two.val.2.1 σ)) = σ • x * x⁻¹ * y * (σ • y)⁻¹
  threeB : ∀ σ, P.sc (three.val.2.1 σ) = k * (σ • k)⁻¹
  baseB : ∀ σ, P.sc (base.val.2.1 σ) = y * (σ • y)⁻¹
  twoC : two.val.2.2 = z / zv
  threeC : three.val.2.2 = L.sharp.c b
  baseC : base.val.2.2 = L.n (L.sharp.c z)

namespace Lifts

variable {P} (d : P.Lifts)

def τ : P.S := d.x * d.k⁻¹ * d.i⁻¹

def total : L.target.cycles :=
  L.q1.cycles d.one * L.q2.cycles d.two * L.q3.cycles d.three

/-- Explicit trivialization of the ratio of the local cocycles. -/
def Comparison : Prop :=
  (∃ t : L.X.B, P.sc (L.sharp.b t) = d.τ ∧
    L.target.boundary (1, L.sharp.b t) = (d.total / d.base).val) ∧
  L.q1.onH0 (L.first.classOf d.one) * L.q2.onH0 (L.X.classOf d.two) *
    L.q3.onH0 (L.Y.classOf d.three) = L.target.classOf d.base

end Lifts
end Ambient

variable {W : Type v} (M : W → DescentSquare.{u})

/-- Componentwise description of four adelic classes using local lifts. -/
def Components {K : ∀ v, Subgroup (M v).target.H0} (P : ∀ v, (M v).Ambient)
    (A B C D : Adeles M K) : Prop :=
  ∀ v, ∃ d : (P v).Lifts,
    A v = (M v).q1.onH0 ((M v).first.classOf d.one) ∧
    B v = (M v).q2.onH0 ((M v).X.classOf d.two) ∧
    C v = (M v).q3.onH0 ((M v).Y.classOf d.three) ∧
    D v = (M v).target.classOf d.base

end DescentSquare

open DescentSquare DescentDiagram

/-- The forward inclusion of VII.7.7 from the local lift formulas,
the adelic representatives and annihilation of global classes. -/
def DescentBoundaryStatement : Prop :=
  (∀ (L : DescentSquare.{u}) (P : L.Ambient) (d : P.Lifts), d.Comparison) ∧
  ∀ (W : Type v) (M : W → DescentSquare.{u}) (K : ∀ v, Subgroup (M v).target.H0)
    (P : ∀ v, (M v).Ambient) (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (F : CoeffComplex Γ) (diag : F.H0 →* Adeles M K)
    (Q : Type w) [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (reduce : Adeles M K →* Q)
    (U Q₁ Q₂ Q₃ : Type w) [CommGroup U] [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    (R : DescentDiagram Q₁ Q₂ Q₃) (a : Q₁ →ₜ* Q) (b : Q₂ →ₜ* Q) (c : Q₃ →ₜ* Q)
    (qInf : U →* R.Infinity) (q₀ : R.Infinity →ₜ* Q),
    (∀ t, reduce (diag t) = 1) →
    (∀ x, q₀ (R.project x) = combine a b c x) →
    (∀ u, ∃ (x : Q₁ × Q₂ × Q₃) (A B C : Adeles M K) (g : F.H0),
      qInf u = R.project x ∧ a x.1 = reduce A ∧ b x.2.1 = reduce B ∧
        c x.2.2 = reduce C ∧ Components M P A B C (diag g)) →
    qInf.range ≤ q₀.toMonoidHom.ker

end Langlands.Stabilization.Descent
