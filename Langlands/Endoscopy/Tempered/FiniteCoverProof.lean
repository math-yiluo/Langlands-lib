import Langlands.Endoscopy.Tempered.FiniteLocalTools
import Langlands.Endoscopy.Tempered.ConnectedLeviDescentProof
import Langlands.Endoscopy.Tempered.LeviResolutionProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Detection from a parabolic meeting every component -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.FiniteLocal
open Langlands.Endoscopy.Classification Induction Whittaker
open ConnectedLevi LeviSections
open scoped Classical

universe u v w i g r o a j l t

set_option maxHeartbeats 2800000

variable {P : TablePlace.{u,v,w,i,g,r,o,a}}

namespace Chart
variable (E : Chart.{u,v,w,i,g,r,o,a,j} P)

/-- Inflate an inclusion of a Levi constituent and incorporate the half modulus. -/
def inclusion {b : P.residualOcc} {d : E.J}
    (f : (E.C.rep d).IntertwiningMap (res E.L P.inducingAt b)) :
    (E.σ d).IntertwiningMap (restricted (model P) (identity P) (P.inducingAt b)) := by
  let g : Representation.IntertwiningMap ((E.C.rep d).comp E.q)
      ((res E.L P.inducingAt b).comp E.q) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' x := f.isIntertwining' (E.q x) }
  exact twistIntertwining (half P).toMonoidHom g

def projection {b : P.residualOcc} {d : E.J}
    (f : Representation.IntertwiningMap (res E.L P.inducingAt b) (E.C.rep d)) :
    Representation.IntertwiningMap (restricted (model P) (identity P) (P.inducingAt b)) (E.σ d) := by
  let g : Representation.IntertwiningMap ((res E.L P.inducingAt b).comp E.q)
      ((E.C.rep d).comp E.q) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' x := f.isIntertwining' (E.q x) }
  exact twistIntertwining (half P).toMonoidHom g

abbrev Series := Branches E.L P.inducingAt E.C (lift P).act.toMulEquiv E.W
  (fun b => (P.pairedAt b).extension)

def pairing (S : E.Series) (d : FixedClass E.C E.W) : (E.τ d.val).Equiv (E.σ d.val) := by
  let g : Representation.Equiv (((E.C.rep d.val).comp E.W.symm.toMonoidHom).comp E.q)
      ((E.C.rep d.val).comp E.q) :=
    { toLinearEquiv := (S.B d).toLinearEquiv
      isIntertwining' x := (S.B d).isIntertwining' (E.q x) }
  exact twistEquiv (half P).toMonoidHom g

def tag (d : E.J) : Option (FixedClass E.C E.W) :=
  if h : Nonempty (Representation.Equiv ((E.C.rep d).comp E.W.symm.toMonoidHom) (E.C.rep d))
  then some ⟨d,h⟩ else none

end Chart

namespace Cover
variable (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P)
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K)

include hc in
private theorem restriction (b : P.residualOcc) (d : C.E.J)
    (i : (C.E.C.rep d).IntertwiningMap (res C.E.L P.inducingAt b))
    (f : SmoothFunctions (intersection P) (C.E.σ d)) (h : P.H) :
    output (model P) (identity P) (P.inducingAt b) (P.pairedAt b)
      (includeSection (model P) (identity P) (P.inducingAt b) C.E.cover (C.E.inclusion i) f) h =
      i (eval (intersection P) (C.E.τ d) (C.T d f) h) := by
  let j := includeSection (model P) (identity P) (P.inducingAt b) C.E.cover (C.E.inclusion i)
  have hj (y : P.H) : eval _ _ (j f) y = i (eval _ _ f y) := by
    let e := openSubgroupInductionEquiv P.parabolic (identity P)
      (inducing (model P) (P.inducingAt b)) C.E.cover
    exact congrArg (fun x => eval _ _ x y) (e.apply_symm_apply
      (smoothInducedMap (intersection P) (C.E.inclusion i) f))
  apply separate hc (C.E.packet.admissible b).1
  intro ℓ
  let m : SmoothDual (res C.E.L P.inducingAt b) :=
    ⟨ℓ.val, isSmoothVector_comp C.E.L.toSubgroup.subtype continuous_subtype_val ℓ.property⟩
  let : IsTopologicalGroup C.E.L := inferInstanceAs (IsTopologicalGroup C.E.L.toSubgroup)
  apply (C.full b (j f) h m).compare (C.integral d f h (contragredientMap i m))
  intro n
  let y : identity P := ⟨(lift P).rep⁻¹ * n * h, (identity P).mul_mem
    ((identity P).mul_mem ((identity P).inv_mem C.D.lift) (C.D.inside n.property)) h.property⟩
  exact (congrArg m.val (hj y)).trans (onH_apply (identity P)
    (fun x => (contragredientMap i m).val (eval _ _ f x)) y).symm

variable (S : C.E.Series)

/-- All copies of a fixed label receive the same paired operator. -/
def decomposition
    (cofinal : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) :
    Decomposition.{g,r,o,j,r,0} (model P) (identity P) C.E.cover P.inducingAt
      (lift P) P.pairedAt (fun d : FixedClass C.E.C C.E.W => C.E.σ d.val)
      (fun d => C.E.τ d.val) (fun d => C.T d.val) (C.E.pairing S) := by
  let fin := S.fin
  exact {
    I := S.I
    fin := S.fin
    X b k := C.E.C.V (S.label b k)
    δ b k := C.E.σ (S.label b k)
    inc b k := C.E.inclusion ((S.pieces b).inc k)
    proj b k := C.E.projection ((S.pieces b).proj k)
    resolve b := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      exact (S.pieces b).total x
    injective b k := Function.LeftInverse.injective ((S.pieces b).retract k)
    tag b k := C.E.tag (S.label b k)
    exchanged b k ht := by
      unfold Chart.tag at ht
      split at ht
      · contradiction
      next hn =>
        exact ⟨S.exchanged b k hn, fun f h =>
          ⟨_, C.restriction cofinal b (S.label b k) ((S.pieces b).inc k) f h⟩⟩
    fixed b k d ht := by
      unfold Chart.tag at ht
      split at ht
      · next h =>
          have htag := Option.some.inj ht
          subst d
          refine ⟨Representation.Equiv.refl _, ?_, ?_⟩
          · intro x
            change (S.pieces b).proj k ((P.pairedAt b).extension ((S.pieces b).inc k x)) =
              S.B ⟨S.label b k,h⟩ x
            have he := S.fixed ⟨S.label b k,h⟩ b ((S.pieces b).inc k) x
            exact (congrArg ((S.pieces b).proj k) he).trans ((S.pieces b).retract k _)
          · intro f y
            exact C.restriction cofinal b (S.label b k) ((S.pieces b).inc k) f y
      · contradiction
  }

private theorem surj {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
    {X : Type r} [AddCommGroup X] [Module ℂ X] {σ τ : Representation ℂ (Q A H) X}
    (T : (smoothInduced (Q A H) σ).IntertwiningMap (smoothInduced (Q A H) τ))
    (B : τ.Equiv σ) (hi : InverseLaw T) : Function.Surjective (paired A H T B) := by
  obtain ⟨R, _, hR⟩ := hi
  let e := smoothInducedEquiv (Q A H) B
  intro y
  refine ⟨R (e.symm y), ?_⟩
  change e (T (R (e.symm y))) = y
  rw [hR, e.apply_symm_apply]

include hc in
private theorem occurs (d : FixedClass C.E.C C.E.W) :
    ∃ b k, (C.decomposition S hc).tag b k = some d := by
  obtain ⟨b,k,hk⟩ := S.onto d.val
  refine ⟨b, k, ?_⟩
  change C.E.tag (S.label b k) = some d
  rw [hk]
  unfold Chart.tag
  split
  · rfl
  next hn => exact (hn d.property).elim

end Cover

set_option maxHeartbeats 6000000 in
/-- Resolve the paired restrictions and identify the distinguished generic tag. -/
theorem coverResult (P : TablePlace.{u,v,w,i,g,r,o,a})
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (hc : ∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K)
    (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P) :
    Nonempty P.Detection.{u,v,w,i,g,r,o,a,j,max g r,0,l,t} := by
  let _ := C.E.normal
  let _ := C.E.index
  let _ := C.E.fin
  obtain ⟨S⟩ := connectedLeviDescent C.E.L C.E.components P.inducingAt C.E.C
    (lift P).act.toMulEquiv C.E.W (fun b => (P.pairedAt b).extension) C.E.packet C.E.twists
  obtain ⟨d, hg, hu⟩ := C.generic.generic
  let d₀ : FixedClass C.E.C C.E.W := ⟨d, C.fixed d hg⟩
  obtain ⟨D, _, occurs⟩ := leviResolution (model P) (identity P) C.E.cover P.inducingAt
    (lift P) P.pairedAt (fun b => P.R.adm P.p ((P.B.packet P.p.residual).toSupport b))
    (fun e : FixedClass C.E.C C.E.W => C.E.σ e.val) (fun e => C.E.τ e.val)
    (fun e => C.T e.val) (C.E.pairing S) (C.decomposition S hc)
  refine ⟨{
    ε := C.ε
    conj := C.conj
    preserves := C.preserves
    J := FixedClass C.E.C C.E.W
    V := fun e => SmoothFunctions (intersection P) (C.E.σ e.val)
    Y := fun e => C.E.Y e.val
    adm := C.adm
    T := fun e => paired (model P) (identity P) (C.T e.val) (C.E.pairing S e)
    S := D
    U := C.generic.U
    χ := C.generic.χ
    split := C.split
    d₀ := d₀
    line := ?_
    unique := ?_
    occurs := (occurs d₀).mpr (C.occurs hc S d₀)
    surj := Cover.surj (model P) (identity P) (C.T d) (C.E.pairing S d₀) (C.inverse d) }⟩
  · exact (C.generic.heredity d).some.finrank_eq.symm.trans (C.generic.one d hg)
  · intro e he hgen
    exact he (Subtype.ext (hu e.val ((C.generic.heredity e.val).some.toEquiv.nontrivial_congr.mpr hgen)))

end Langlands.Endoscopy.Tempered.FiniteLocal
