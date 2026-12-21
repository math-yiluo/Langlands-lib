import Langlands.Ngo.Nonstandard.FundamentalLemma
import Langlands.Ngo.Nonstandard.ReverseTrace
import Langlands.Ngo.Nonstandard.PureTrace
import Langlands.Ngo.Nonstandard.ArithmeticComparison

/-! # From the local nonstandard theorem to the arithmetic grading -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Henniart.Laumon
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open IntegralModel Counting Geometry.Perverse ReductiveLieOrbit.PicardData
universe u r b v i j y z p q s t l m n o

attribute [local instance 30000] adicDerived
attribute [local instance] cameral_isAffine cameral_locallyOfFiniteType
  fieldΩ valuationΩ algebraΩ extensionΩ actionM picardCommGroup neutralPicardGroup

namespace LocalPair
attribute [local instance] field valuation topology localField baseField finite algebra group
variable (P : LocalPair.{b,v,i,j,y,z})

/-- The counting data at a pinned local pair in a reverse product. -/
structure PlaceModels where
  𝓙 : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp
  𝓚 : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp
  L : P.s.PicardData.{b,p,s,l} 𝓙
  R : P.t.PicardData.{b,q,t,m} 𝓚
  X : Extensions.{n,b,p,s,l} L
  Y : Extensions.{o,b,q,t,m} R
  I : BoundedTorusModel P.J.group
  I' : BoundedTorusModel P.K.group
  hx : X.HasNeutralKernel I
  hy : Y.HasNeutralKernel I'

/-- Retain the actual stabilizers, orbit representatives and both volume factors
when passing from a pinned disc to a paired place in the product. -/
def toPlace (H : PlaceModels.{b,v,i,j,y,z,p,q,s,t,l,m,n,o} P) :
    PairedPlace.{b,v,i,j,y,z,p,q,s,t,l,m,n,o} where
  F := P.F
  A := P.A
  B := P.B
  ψ := P.ψ
  k := P.k
  S := Spec (.of ↥𝒪[P.F])
  f := Spec.algebraMap P.k ↥𝒪[P.F]
  D := P.D
  ρ := P.ρ
  a := P.a
  b := P.b
  M := P.M
  N := P.N
  W := P.W
  V := P.V
  g := P.g
  h := P.h
  r := Spec.algebraMap ↥𝒪[P.F] P.F
  c := P.c
  J := P.J
  K := P.K
  s := P.s
  t := P.t
  𝓙 := H.𝓙
  𝓚 := H.𝓚
  P := H.L
  Q := H.R
  X := H.X
  Y := H.Y
  I := H.I
  I' := H.I'
  hx := H.hx
  hy := H.hy
  good := P.good
  together := P.together
  paired := P.paired
  reg := P.reg

end LocalPair

/-- The place belongs to the image of the pinned formal-disc construction. -/
def PairedPlace.IsPinned (Q : PairedPlace.{b,v,i,j,y,z,p,q,s,t,l,m,n,o}) : Prop :=
  ∃ (P : LocalPair) (H : P.PlaceModels), P.toPlace H = Q

theorem PairedPlace.IsPinned.matches {Q : PairedPlace.{b,v,i,j,y,z,p,q,s,t,l,m,n,o}}
    (h : Q.IsPinned) (hn : NonstandardStatement.{b,v,i,j,y,z}) : Q.Matches := by
  obtain ⟨P, H, rfl⟩ := h
  exact hn P

attribute [local instance] FiberAction.lft FiberAction.qc FiberAction.space_lft
  FiberAction.space_qc FiberAction.sep

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (C F : Db ℓ X.left)

/-- Stable stalk realizations with product presentations over every residue
extension degree, built at pinned discs on both sides. -/
def PinnedProductsAt (x : X.left.finitePoints) : Prop :=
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
      ∀ i, (P.localData i).IsPinned

variable (hn : NonstandardStatement.{b,v,i,j,y,z})
include hn

theorem PinnedProductsAt.localComparison (x : X.left.finitePoints)
    (h : PinnedProductsAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} ℓ X C F x) :
    LocalComparisonAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} ℓ X C F x := by
  unfold PinnedProductsAt at h
  extract_lets at h
  obtain ⟨L, R, hl, hr, hp⟩ := h
  refine ⟨L, R, hl, hr, ?_⟩
  intro d hd
  obtain ⟨P, hP⟩ := hp d hd
  exact ⟨P, fun i => (hP i).matches hn⟩

variable (h : ∀ x, PinnedProductsAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} ℓ X C F x)
include h

/-- Reverse the local comparison over every extension of the ground field. -/
theorem arithmeticTrace_eq_of_nonstandard (d : ℕ) (hd : 0 < d)
    (y : X.hom.fieldPoints (FiniteField.galoisExtension k d)) :
    arithmeticTrace ℓ X d y C = arithmeticTrace ℓ X d y F :=
  arithmeticTrace_eq_of_local_matches ℓ X C F
    (fun x => (h x).localComparison ℓ X C F hn x) d hd y

/-- Separate the perverse degrees in the reverse comparison by arithmetic weights. -/
theorem gradedComparison_of_nonstandard (ρ : PadicAlgCl ℓ →+* ℂ) (w : ℝ)
    (hC : PurePerverseFactors ℓ X ρ (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w C)
    (hF : PurePerverseFactors ℓ X ρ (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0) w F)
    (hind : LinearIndepOn ℤ (classTrace ℓ X) (simpleClasses ℓ X (fun _ => True))) :
    GradedComparison (perverseGrading X.hom C) (perverseGrading X.hom F) := by
  refine common_pure_of_trace_eq ℓ X ρ _ w C F hC hF hind ?_
  exact funext fun z => arithmeticTrace_eq_of_nonstandard ℓ X C F hn h z.1.val z.1.property z.2

end Langlands.Ngo.Nonstandard
