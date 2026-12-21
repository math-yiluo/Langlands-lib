import Langlands.Ngo.Nonstandard.SupportedProduct
import Langlands.Ngo.Nonstandard.ReverseTrace

/-! # Using globalizations in the reverse trace comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting Geometry.Perverse ReductiveLieOrbit.PicardData
universe u r b v i j y z p q s t l m n o a w

attribute [local instance 30000] adicDerived
attribute [local instance] LatticeModel.group_lft LatticeModel.space_lft
  cameral_isAffine cameral_locallyOfFiniteType fieldΩ valuationΩ algebraΩ extensionΩ actionM
  picardCommGroup neutralPicardGroup

namespace PairedPlace
attribute [local instance] field valuation topology localField baseField group
variable (P : PairedPlace.{b,v,i,j,y,z,p,q,s,t,l,m,n,o})

/-- Local scheme models with the prescribed neutral kernels, admitting
supported product presentations in all sufficiently large degrees. -/
def Globalizes : Prop :=
  ∃ (κ : Type a) (_ : Field κ) (_ : Finite κ) (U : P.P.SchemeModel κ) (V : P.Q.SchemeModel κ),
    (P.P.latticeExtensions U P.X.fixedField).HasNeutralKernel P.I ∧
    (P.Q.latticeExtensions V P.Y.fixedField).HasNeutralKernel P.I' ∧
    ∃ n₀ : ℕ, ∀ d : ℕ, 0 < d → n₀ ≤ d → ∃ D : TracePair κ U.G V.G U.a V.a,
      D.degree = d ∧ D.Realized.{a,w}

theorem matches_of_globalizes (h : P.Globalizes) : P.Matches := by
  obtain ⟨κ, hκ, hf, U, V, hx, hy, n₀, hD⟩ := h
  exact matchedLieIntegrals_of_supported_products P.ψ P.g P.h P.J P.K U V
    P.X.fixedField P.Y.fixedField hx hy P.good P.together P.paired P.reg n₀ hD

end PairedPlace

attribute [local instance] FiberAction.lft FiberAction.qc FiberAction.space_lft
  FiberAction.space_qc FiberAction.sep

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (C F : Db ℓ X.left)

/-- Present the two stalks and their scalar extensions by products for which
each contributing paired place admits a separate globalization. -/
def GlobalizationsAt (x : X.left.finitePoints) : Prop :=
  let K := X.left.residueField x.1
  let : Finite K := x.2
  let : Algebra k K := (X.hom.residueFieldAlgebraMap x.1).toAlgebra
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let : Fact (ringChar K ≠ ℓ) := by rw [← Algebra.ringChar_eq k K]; infer_instance
  let : Fact (ringChar (AlgebraicClosure K)).Prime := by
    rw [← Algebra.ringChar_eq K (AlgebraicClosure K)]; infer_instance
  let : Fact (ringChar (AlgebraicClosure K) ≠ ℓ) := by
    rw [← Algebra.ringChar_eq K (AlgebraicClosure K)]; infer_instance
  ∃ L R : FiberAction K, IsStableFiber ℓ X x C L.G L.a ∧ IsStableFiber ℓ X x F R.G R.a ∧
    ∀ d : ℕ, 0 < d → ∃ P : ExtensionProduct.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} L R d,
      ∀ i, (P.localData i).Globalizes.{b,v,i,j,y,z,p,q,s,t,l,m,n,o,a,w}

theorem GlobalizationsAt.localComparison (x : X.left.finitePoints)
    (h : GlobalizationsAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o,a,w} ℓ X C F x) :
    LocalComparisonAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} ℓ X C F x := by
  unfold GlobalizationsAt at h
  extract_lets at h
  obtain ⟨L, R, hl, hr, hp⟩ := h
  refine ⟨L, R, hl, hr, ?_⟩
  intro d hd
  obtain ⟨P, hP⟩ := hp d hd
  exact ⟨P, fun i => (P.localData i).matches_of_globalizes (hP i)⟩

/-- The global trace identity follows from the geometric inputs alone once
the contributing local data can be globalized on good opens. -/
theorem arithmeticTrace_eq_of_globalizations (h : ∀ x, GlobalizationsAt ℓ X C F x)
    (d : ℕ) (hd : 0 < d) (y : X.hom.fieldPoints (FiniteField.galoisExtension k d)) :
    arithmeticTrace ℓ X d y C = arithmeticTrace ℓ X d y F :=
  arithmeticTrace_eq_of_local_matches ℓ X C F (fun x => (h x).localComparison ℓ X C F x) d hd y

end Langlands.Ngo.Nonstandard
