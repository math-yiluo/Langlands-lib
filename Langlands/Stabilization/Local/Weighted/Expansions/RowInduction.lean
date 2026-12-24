import Langlands.Stabilization.Local.Weighted.Expansions.RhoInduction
import Langlands.Stabilization.Local.Weighted.Expansions.LeviGerm
import Langlands.Stabilization.Local.Weighted.Expansions.StableRow

/-! # Induction on the two factors of the ordinary germ coefficient -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {s : A.Index → A.Index →₀ ℂ} {t : B.Index → B.Index →₀ ℂ}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype I] [Fintype K]

/-- Pass to the full germ space in the first factor. -/
def includeGerm {T : Type*} {l : Filter T} (V : Submodule ℂ (Germ l ℂ))
    (Q : Type*) [AddCommGroup Q] [Module ℂ Q] : V ⊗[ℂ] Q →ₗ[ℂ] Germ l ℂ ⊗[ℂ] Q :=
  TensorProduct.map V.subtype LinearMap.id

/-- The ordinary coefficient of the row before restricting the input to the stable fibre. -/
def StableRow.ordinary (Y : StableRow.{u,v,w,x,y,z} q t F N I W) (J : Submodule ℤ (I → ℤ)) :=
  rationalRhoJ F N q Y.r Y.D Y.S Y.n J Y.b (Y.hb J)

/-- Geometric input to induction. All lower rows use the same normalized
orbital generators, with arbitrary permutations of the indices. -/
structure OrbitRows (D : LeviRootRestriction E I K) (Y : StableRow.{u,v,w,x,y,z} q t F N I W)
    (X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W) where
  r : B.Q →ₗ[ℂ] A.Q
  hr : ∀ f ∈ vanishing B q, r f ∈ vanishing A p
  ann : ∀ l, orbitalAnn p (X l).r ≤ (orbitalAnn q Y.r).comap (induceAt p q r hr)
  ι : Type b
  basis : Module.Basis ι ℂ (geometricAt A p)
  χ : (I → ℤ) → Module.Dual ℝ E
  ψ : (K → ℤ) → Module.Dual ℝ E
  c : (I → ℤ) → E
  ρ : Y.κ → (I → ℤ) → E
  τ : ι → (K → ℤ) → E
  orbit : ∀ i, ∀ j ∈ (Y.D.repr (induceAt p q r hr (basis i))).support,
    OrbitProjection D χ ψ c (ρ j) (τ i)
  top : Y.S = D.T ∧ Y.n = D.n
  lower : ∀ l, (X l).S = D.lower l ∧ (X l).n = D.n
  weight : ∀ j, ∀ C ∈ rootBases D.T D.n, Y.b j C = basisWeight χ (ρ j) C
  weights : ∀ i l, ∃ k, (X l).D k = basis i ∧ ∀ C ∈ rootBases (D.lower l) D.n,
    (X l).b k C = basisWeight ψ (τ i) C

namespace LeviRootRestriction

/-- Restriction in the common denominator coordinates, including control of the image. -/
def Restricts (D : LeviRootRestriction E I K) (N : ℕ)
    (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ) : Prop :=
  ∀ l : D.levis, (∀ J b, R l (germ F K (rationalClassSum F N (D.lower l) D.n J b)) =
    germ F I (rationalClassSum F N (D.lower l) D.n J b ∘ torusMap D.M)) ∧
    ∀ J ∈ classes (D.lower l) D.n, (rationalU F N (D.lower l) D.n J).map (R l) ≤
      rationalU F N D.T D.n (J.map (integralPull D.M))

end LeviRootRestriction

namespace OrbitRows

variable {D : LeviRootRestriction E I K} {Y : StableRow.{u,v,w,x,y,z} q t F N I W}
  {X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W} (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X)

/-- Induce on the second factor, restricting logarithmic germs on the first. -/
def transport (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ)
    (l : D.levis) (J : Submodule ℤ (K → ℤ)) :=
  TensorProduct.map ((R l).comp (rationalU F N (X l).S (X l).n J).subtype)
    ((orbitalAnn p (X l).r).mapQ (orbitalAnn q Y.r) (induceAt p q O.r O.hr) (O.ann l))

end OrbitRows

/-- Tensor form of ordinary induction for the rows used in the stable recursion. -/
def RowInductionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (q : Filter B.Index)
    (s : A.Index → A.Index →₀ ℂ) (t : B.Index → B.Index →₀ ℂ)
    (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (E : Type a) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (Y : StableRow.{u,v,w,x,y,z} q t F N I W)
    (X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W)
    (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X),
    (∃ R, D.Restricts (F := F) N R) ∧
    ∀ R, D.Restricts (F := F) N R → ∀ (J : Submodule ℤ (I → ℤ)) (γ : geometricAt A p),
      includeGerm _ _ (Y.ordinary J (induceAt p q O.r O.hr γ)) =
        ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) •
          ∑ J' ∈ D.above l J, O.transport R l J' ((X l).ordinary J' γ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.OrbitRows
#check Langlands.Stabilization.Local.Weighted.Expansions.RowInductionStatement
