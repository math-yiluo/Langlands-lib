import Langlands.Stabilization.Local.Weighted.Expansions.Sigma
import Langlands.Stabilization.Local.Weighted.LeviRegrouping

/-! # A Levi summand of the stable expansion -/

noncomputable section

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z t

/-- One Levi's data for all the lattice classes in II.3.5(1). The indices `U`
are nonidentity parameters. The smaller terms enter before projection to the
ambient induction quotient. -/
structure StableRow {A : Tests.{u,v}} (p : Filter A.Index) (s : A.Index → A.Index →₀ ℂ)
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
    (W : Type w) [Group W] [TopologicalSpace W] where
  B : Tests.{u,v}
  r : B.Q →ₗ[ℂ] A.Q
  κ : Type z
  D : Module.Basis κ ℂ (geometricAt A p)
  S : Finset (I → ℤ)
  n : ℕ
  b : κ → Finset (I → ℤ) → ℝ
  hb : ∀ J j, germ F I (rationalClassSum F N S n J (b j)) ∈ rationalU F N S n J
  U : Type x
  [finiteU : Fintype U]
  E : U → WeightedTransfer B W
  S' : U → Finset (I → ℤ)
  B' : U → Tests.{u,v}
  r' : ∀ i, (B' i).Q →ₗ[ℂ] A.Q
  hU : ∀ J (i : {i // contributes E S' n J i}),
    rationalU F N (S' i.val) n J ≤ rationalU F N S n J
  ha : ∀ J (i : {i // contributes E S' n J i}), orbitalAnn p (r' i.val) ≤ orbitalAnn p r
  smaller : ∀ J (i : {i // contributes E S' n J i}), stableFibre p s →ₗ[ℂ]
    rationalU F N (S' i.val) n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p (r' i.val))

attribute [instance] StableRow.finiteU

namespace StableRow

variable {A : Tests.{u,v}} {p : Filter A.Index} {s : A.Index → A.Index →₀ ℂ}
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I : Type} [Fintype I]
  {W : Type w} [Group W] [TopologicalSpace W] (R : StableRow.{u,v,w,x,y,z} p s F N I W)

/-- Ordinary and stable evaluation use the appropriate induction quotient. -/
def evaluate (J : Submodule ℤ (I → ℤ)) {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (f : Module.Dual ℂ Q) : rationalU F N R.S R.n J ⊗[ℂ] Q →ₗ[ℂ] Germ (atOne F I) ℂ :=
  let V := rationalU F N R.S R.n J
  V.subtype ∘ₗ (TensorProduct.rid ℂ (↥V)).toLinearMap ∘ₗ f.lTensor (↥V)

/-- The ordinary coefficient on stable inputs. -/
def rho (J : Submodule ℤ (I → ℤ)) :=
  (rationalRhoJ F N p R.r R.D R.S R.n J R.b (R.hb J)).comp (forgetStable p s)

/-- The recursive coefficient with values in the ordinary quotient. -/
def sigma (J : Submodule ℤ (I → ℤ)) :=
  sigmaJ p s R.E R.S' R.n J R.r R.B' R.r' F N R.S R.D R.b (R.hb J)
    (R.hU J) (R.ha J) (R.smaller J)

/-- The smaller coefficient after projection, extended by zero on missing classes
and nonelliptic parameters. -/
def projected (i : R.U) (J : Submodule ℤ (I → ℤ)) : stableFibre p s →ₗ[ℂ]
    rationalU F N R.S R.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p R.r) :=
  if h : contributes R.E R.S' R.n J i then
    (TensorProduct.map (Submodule.inclusion (R.hU J ⟨i, h⟩))
      ((orbitalAnn p (R.r' i)).mapQ (orbitalAnn p R.r) LinearMap.id (R.ha J ⟨i, h⟩))).comp
      (R.smaller J ⟨i, h⟩)
  else 0

/-- The indices for the identity parameter (`none`) or a smaller datum. -/
def indices : Option R.U → Finset (Submodule ℤ (I → ℤ))
  | none => classes R.S R.n
  | some i => classes (R.S' i) R.n

/-- Use the actual endoscopic indices at both levels of II.3.7(3). -/
def projection {L : Type t} {T : Type*} {B : Tests.{u,v}} (E : T → WeightedTransfer B W)
    (rows : L → StableRow.{u,v,w,x,y,z} p s F N I W) (π : ∀ l, T → Option (rows l).U) :
    LeviProjection L T (fun l => Option (rows l).U) where
  project := π
  ambientElliptic i := (E i).datum.IsElliptic
  ambientIndex i := matrixCenterIndex (E i).datum
  leviElliptic l i := i.elim True fun j => ((rows l).E j).datum.IsElliptic
  leviIndex l i := i.elim 1 fun j => matrixCenterIndex ((rows l).E j).datum

end StableRow
end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableRow
#check Langlands.Stabilization.Local.Weighted.Expansions.StableRow.projection
