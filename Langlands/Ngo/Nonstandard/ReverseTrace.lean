import Langlands.Ngo.Nonstandard.ReverseProduct
import Langlands.Ngo.Nonstandard.StableFiber
import WeilConjectures.WeilSheaf.TraceFunction

/-! # Local comparisons and trace functions on the anisotropic locus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint Geometry.Perverse

universe u r b v i j y z p q s t l m n o

attribute [local instance 30000] adicDerived
attribute [local instance] NeutralSequence.middle_lft NeutralSequence.quotient_lft
  ReverseProduct.lft ReverseProduct.qc ReverseProduct.space_lft ReverseProduct.space_qc ReverseProduct.sep

/-- The scheme action used to present a stable fiber over its field of definition. -/
structure FiberAction (K : Type u) [Field K] where
  G : CommGroupScheme (Spec (.of K))
  [lft : LocallyOfFiniteType G.X.hom]
  [qc : QuasiCompact G.X.hom]
  Y : Over (Spec (.of K))
  [space_lft : LocallyOfFiniteType Y.hom]
  [space_qc : QuasiCompact Y.hom]
  [sep : IsSeparated Y.hom]
  a : SchemeAction G.toGrp Y

attribute [local instance] FiberAction.lft FiberAction.qc FiberAction.space_lft
  FiberAction.space_qc FiberAction.sep

section
variable {K : Type u} [Field K] (L R : FiberAction K)

/-- A product presentation over an extension realizes the scalar extension
of the original group, scheme and action. -/
def FiberAction.Realizes {E : Type u} [Field E] [Algebra K E] [Finite E]
    {I : Type*} {V : I → PlaceFactor} (A : ReverseProduct E V) : Prop :=
  ∃ (g : ((GroupScheme.baseChange (Spec.algebraMap K E)).obj L.G.toGrp) ≅ A.seq.P.toGrp)
    (f : (Over.pullback (Spec.algebraMap K E)).obj L.Y ≅ A.Y),
    IsActionMap (Lie.pullAction (Spec.algebraMap K E) L.a) A.action g.hom f.hom

/-- A pair of factorizations after extension, sharing the index set of
places and carrying a comparison of the two quotient neutral groups. -/
structure ExtensionProduct (d : ℕ) where
  E : Type u
  [field : Field E]
  [finite : Finite E]
  [algebra : Algebra K E]
  degree : Module.finrank K E = d
  I : Type r
  [places : Fintype I]
  localData : I → PairedPlace.{b,v,i,j,y,z,p,q,s,t,l,m,n,o}
  A : ReverseProduct E (fun i => (localData i).left)
  B : ReverseProduct E (fun i => (localData i).right)
  left : L.Realizes A
  right : R.Realizes B
  map : finiteTypeIdentityComponent A.seq.A.toGrp ⟶ finiteTypeIdentityComponent B.seq.A.toGrp
  [isFinite : IsFinite map.hom.hom.left]
  [surj : Surjective map.hom.hom.left]

namespace ExtensionProduct
attribute [local instance] field finite algebra places isFinite surj

variable {L R} {d : ℕ} (P : ExtensionProduct L R d)

/-- The local fundamental lemma with matching Haar measures at each place. -/
def Matches : Prop := ∀ i, (P.localData i).Matches

theorem powerTrace_eq [Finite K] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] [Fact (ringChar (AlgebraicClosure K)).Prime]
    [Fact (ringChar (AlgebraicClosure K) ≠ ℓ)] (h : P.Matches) :
    stablePowerTrace ℓ K L.G L.a d = stablePowerTrace ℓ K R.G R.a d := by
  have : Fact (ringChar P.E).Prime := ⟨CharP.char_is_prime P.E _⟩
  have : Fact (ringChar P.E ≠ ℓ) := by rw [← Algebra.ringChar_eq K P.E]; infer_instance
  have : Fact (ringChar (AlgebraicClosure P.E)).Prime := by
    rw [← Algebra.ringChar_eq P.E (AlgebraicClosure P.E)]; infer_instance
  have : Fact (ringChar (AlgebraicClosure P.E) ≠ ℓ) := by
    rw [← Algebra.ringChar_eq P.E (AlgebraicClosure P.E)]; infer_instance
  obtain ⟨g, f, hf⟩ := P.left
  obtain ⟨g', f', hf'⟩ := P.right
  rw [← P.degree, stablePowerTrace_eq_of_iso ℓ K L.G L.a P.E P.A.seq.P P.A.action g f hf,
    stablePowerTrace_eq_of_iso ℓ K R.G R.a P.E P.B.seq.P P.B.action g' f' hf']
  exact ReverseProduct.trace_eq_of_matches ℓ P.localData P.A P.B P.map h

end ExtensionProduct
end

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (C F : Db ℓ X.left)

/-- At a finite point, present both stalks over the residue field. In each
positive degree ask for paired products with matched local Lie integrals. -/
def LocalComparisonAt (x : X.left.finitePoints) : Prop :=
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
    ∀ d : ℕ, 0 < d → ∃ P : ExtensionProduct.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} L R d, P.Matches

theorem LocalComparisonAt.powerTrace_eq (x : X.left.finitePoints)
    (h : LocalComparisonAt ℓ X C F x) (d : ℕ) (hd : 0 < d) :
    localPowerTrace ℓ X x C d = localPowerTrace ℓ X x F d := by
  unfold LocalComparisonAt at h
  extract_lets at h
  obtain ⟨L, R, hL, hR, hp⟩ := h
  obtain ⟨P, hP⟩ := hp d hd
  rw [hL.powerTrace, hR.powerTrace]
  exact P.powerTrace_eq ℓ hP

/-- Recover equality at all rational points over finite extensions from the
local comparisons, including those away from the good open. -/
theorem arithmeticTrace_eq_of_local_matches (h : ∀ x, LocalComparisonAt ℓ X C F x)
    (d : ℕ) (hd : 0 < d) (y : X.hom.fieldPoints (FiniteField.galoisExtension k d)) :
    arithmeticTrace ℓ X d y C = arithmeticTrace ℓ X d y F := by
  have : Finite (FiniteField.galoisExtension k d) := Module.finite_of_finite k
  let x : X.left.finitePoints :=
    ⟨_, X.hom.base_mem_finitePoints_of_fieldPoints _ y (IsLocalRing.closedPoint _)⟩
  exact (localPowerTrace_eq_iff ℓ X x C F).mpr ((h x).powerTrace_eq ℓ X C F x) d hd y rfl

end Langlands.Ngo.Nonstandard
