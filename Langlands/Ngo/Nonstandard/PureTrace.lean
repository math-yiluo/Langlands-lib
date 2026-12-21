import Langlands.Ngo.Nonstandard.TraceDetection
import Langlands.Geometry.Perverse.PerverseOrthogonalityProof

/-! # Separation of perverse degrees by arithmetic weights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (ι : PadicAlgCl ℓ →+* ℂ)

/-- Arithmetic simple perverse classes of one specified weight. -/
def pureClasses (v : ℝ) : Set (Skeleton (Heart ℓ X.left)) :=
  simpleClasses ℓ X (fun S => ArithmeticPure ι v X S.obj)

theorem disjoint_pureClasses_lt {v w : ℝ} (h : v < w) :
    Disjoint (pureClasses ℓ X ι v) (pureClasses ℓ X ι w) := by
  rw [Set.disjoint_left]
  rintro x ⟨S, hS, pS, eS⟩ ⟨T, _, pT, eT⟩
  let e := (heart ℓ X.left).ι.mapIso (Skeleton.isoOfEq (eS.trans eT.symm))
  have hz := ((perverseOrthogonality k ℓ X 0 S.obj T.obj ⟨S.property.1⟩ ⟨T.property.2⟩).2
    ι v w pS.1 pT.2 h).1 e.hom
  apply Simple.not_isZero S
  apply (isZero_heart_iff ℓ S).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  exact e.hom_inv_id.symm.trans (by rw [hz, zero_comp])

theorem disjoint_pureClasses {v w : ℝ} (h : v ≠ w) :
    Disjoint (pureClasses ℓ X ι v) (pureClasses ℓ X ι w) := by
  rcases h.lt_or_gt with h | h
  · exact disjoint_pureClasses_lt ℓ X ι h
  · exact (disjoint_pureClasses_lt ℓ X ι h).symm

/-- Weight convention for perverse constituents of a complex pure of weight `w`. -/
def PurePerverseFactors (hX : HasMiddleCut ℓ X.left 0) (w : ℝ) (K : Db ℓ X.left) : Prop :=
  ∀ i : ℤ, OnSimpleSubquotients (fun S => ArithmeticPure ι (w + i) X S.obj)
    ((perverseCohomology ℓ X.left hX i).obj K)

/-- Trace independence on simples suffices for equal traces of complexes with
pure perverse factors of matching weights to give the same graded factors. -/
theorem common_pure_of_trace_eq (hX : HasMiddleCut ℓ X.left 0) (w : ℝ) (K L : Db ℓ X.left)
    (hK : PurePerverseFactors ℓ X ι hX w K) (hL : PurePerverseFactors ℓ X ι hX w L)
    (hind : LinearIndepOn ℤ (classTrace ℓ X) (simpleClasses ℓ X (fun _ => True)))
    (he : traceFamily ℓ X K = traceFamily ℓ X L) (i : ℤ) :
    CommonSemisimplification ((perverseCohomology ℓ X.left hX i).obj K)
      ((perverseCohomology ℓ X.left hX i).obj L) := by
  refine common_perverse_of_trace_eq ℓ X hX K L (fun j S => ArithmeticPure ι (w + j) X S.obj)
    hK hL ?_ (hind.mono ?_) he i
  · intro a b x ha hb
    by_contra h
    exact Set.disjoint_left.mp (disjoint_pureClasses ℓ X ι
      (show w + (a : ℝ) ≠ w + (b : ℝ) by simpa using h)) ha hb
  · intro x hx
    obtain ⟨_, S, hs, _, e⟩ := Set.mem_iUnion.mp hx
    exact ⟨S, hs, trivial, e⟩

end Langlands.Ngo.Nonstandard
