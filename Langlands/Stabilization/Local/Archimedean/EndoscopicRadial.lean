import Langlands.Stabilization.Local.Archimedean.DifferentialComparison
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi

/-! # Endoscopic differential operators on the regular torus of a K-space -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y i r h q

/-- Matrix realization of the operators, with scalar entries in `R`. The
transfer factors `Δ` are in a row trivialization as on IX.2.3 pp. 1010–1011,
with the common scalar absorbed. `T` lists contributing elliptic parameters. -/
structure EndoscopicRadial (S : DifferentialSystem.{u,v,w,x,y}) [Algebra ℂ S.Op] where
  I : Type i
  [finite : Fintype I]
  [dec : DecidableEq I]
  R : Type r
  [ring : Ring R]
  [alg : Algebra ℂ R]
  matrix : (I → I → R) →ₗ[ℂ] S.Op
  Δ : I → I → ℂ
  inversion : ∀ (a : I → ℂ) (i : I),
    ∑ j, ((Fintype.card I : ℂ)⁻¹ * (Δ j i)⁻¹) * (∑ k, Δ j k * a k) = a i
  T : S.Levi → S.Levi → I → Type h
  [params : ∀ M G j, Fintype (T M G j)]
  weight : ∀ M G j, T M G j → ℂ
  stable : ∀ M G j, T M G j → S.Sym →ₗ[ℂ] R

attribute [instance] EndoscopicRadial.finite EndoscopicRadial.dec EndoscopicRadial.ring
  EndoscopicRadial.alg EndoscopicRadial.params

namespace EndoscopicRadial
variable {S : DifferentialSystem.{u,v,w,x,y}} [Algebra ℂ S.Op]
  (A : EndoscopicRadial.{u,v,w,x,y,i,r,h} S)

def invFactor (i j : A.I) : ℂ := (Fintype.card A.I : ℂ)⁻¹ * (A.Δ j i)⁻¹

def row (M G : S.Levi) (j : A.I) : S.Sym →ₗ[ℂ] A.R :=
  ∑ s, A.weight M G j s • A.stable M G j s

/-- The matrix entry of IX.2.3 (6). -/
def entry (M G : S.Levi) (i k : A.I) : S.Sym →ₗ[ℂ] A.R :=
  ∑ j, (A.invFactor i j * A.Δ j k) • A.row M G j

def operator (M G : S.Levi) : S.Sym →ₗ[ℂ] S.Op :=
  A.matrix.comp (LinearMap.pi fun i => LinearMap.pi fun k => A.entry M G i k)

def diag (D : A.R) : S.Op := A.matrix fun i k => if i = k then D else 0

/-- Transport to a common chart, including the stable equation in each
branch, factorization of indices on the contributing fibres, and transfer
there. `Y` is zero outside the indicated fibre. -/
structure Descent (J : S.Levi → (G : S.Levi) → S.Test G → S.Fun) where
  F : Type q
  [group : AddCommGroup F]
  [complex : Module ℂ F]
  [action : Module A.R F]
  [tower : IsScalarTower ℂ A.R F]
  [comm : SMulCommClass A.R ℂ F]
  component : A.I → S.Fun →+ F
  separate : ∀ f g, (∀ i, component i f = component i g) → f = g
  apply_matrix : ∀ D f i, component i (A.matrix D • f) = ∑ k, D i k • component k f
  B : ∀ M G j, A.T M G j → S.Test G → F
  Y : ∀ M L G j, A.T M L j → A.T M G j → S.Test G → F
  inner : ∀ M L G j, A.T M L j → A.T M G j → ℂ
  expansion : ∀ M G, M ≤ G → ∀ f i, component i (J M G f) =
    ∑ j, A.invFactor i j • ∑ t, A.weight M G j t • B M G j t f
  lowerEq : ∀ M G, M ≤ G → ∀ j t (z : S.centre G) f,
    B M G j t (z • f) = ∑ L ∈ S.between M G, ∑ s, A.stable M L j s z • Y M L G j s t f
  factor : ∀ M L G, M ≤ L → L ≤ G → ∀ j s t f,
    Y M L G j s t f = 0 ∨ A.weight M G j t = A.weight M L j s * inner M L G j s t
  transfer : ∀ M L G, M ≤ L → L ≤ G → ∀ j s f,
    ∑ t, inner M L G j s t • Y M L G j s t f = ∑ k, A.Δ j k • component k (J L G f)

attribute [instance] Descent.group Descent.complex Descent.action Descent.tower Descent.comm

end EndoscopicRadial

/-- The matrix equation of IX.2.3, its uniqueness, preservation of a common
coefficient submodule and reduction to a scalar diagonal for constant rows. -/
def EndoscopicRadialStatement : Prop :=
  ∀ (S : DifferentialSystem.{u,v,w,x,y}) [Algebra ℂ S.Op]
    (A : EndoscopicRadial.{u,v,w,x,y,i,r,h} S),
    (∀ (J : S.Levi → (G : S.Levi) → S.Test G → S.Fun)
      (detect : ∀ G (D : S.Op), (∀ f, D • J G G f = 0) → D = 0)
      (_ : A.Descent.{_,_,_,_,_,_,_,_,q} J),
      (S.companion J detect).SolvesEquations (fun M G => A.operator M G) ∧
        ∀ D, (S.companion J detect).SolvesEquations D →
          ∀ M G, M ≤ G → ∀ z ∈ S.centre G, D M G z = A.operator M G z) ∧
    (∀ M G z (P : Submodule ℂ A.R), (∀ j s, A.stable M G j s z ∈ P) →
      ∀ i k, A.entry M G i k z ∈ P) ∧
    ∀ M G z D, (∀ j, A.row M G j z = D) → A.operator M G z = A.diag D

end Langlands.Stabilization.Local.Archimedean
