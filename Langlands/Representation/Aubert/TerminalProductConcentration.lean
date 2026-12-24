import Langlands.Endoscopy.CoTempered.MixedTerminalProduct
import Langlands.Representation.Derivative.ProductVanishing
import Langlands.Representation.Aubert.TerminalDegreeTransport

/-! # Concentration of the actual cut complex of a binary product -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear SmoothRep Aubert Aubert.ActualCutComplex InputSequence
universe u v
set_option maxHeartbeats 2200000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n m : ℕ}
    {X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- The terms of the ordinary matrix complex vanish strictly above `m`. -/
def VanishesAbove (D : E.TopologicalData) {n : ℕ}
    (X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
    (m : ℕ) : Prop :=
  letI := D.topology
  ∀ k, m < k → Subsingleton ((diagram D X.representation).Degree k)

theorem VanishesAbove.of_subsingleton (h : Subsingleton X) : VanishesAbove.{u,v} D X m := by
  let := D.topology
  intro k _
  have e : Representation.IntertwiningMap.id X.representation = 0 := by
    ext x
    exact Subsingleton.elim _ _
  have f (x : (diagram D X.representation).Degree k) : x = 0 := by
    rw [← degreeMap_id D k x, e, degreeMap_zero]
  exact ⟨fun x y => (f x).trans (f y).symm⟩

theorem VanishesAbove.middle (s : InputSequence.{u,v} D n X Y Z)
    (hx : VanishesAbove.{u,v} D X m) (hz : VanishesAbove.{u,v} D Z m) :
    VanishesAbove.{u,v} D Y m := by
  let := D.topology
  intro k hk
  have : Subsingleton ((ordinary.{u,v} (D := D) s.finiteX).V k) := hx k hk
  have : Subsingleton ((ordinary.{u,v} (D := D) s.finiteZ).V k) := hz k hk
  let i := ordinaryMap.{u,v} (D := D) s.finiteX s.finiteY s.i
  have h : Function.Surjective (i.map k).toLinearMap := by
    intro y
    change y ∈ (i.map k).toLinearMap.range
    rw [s.ordinary_exact.ker k]
    exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  exact h.subsingleton

theorem VanishesAbove.homology (h : VanishesAbove.{u,v} D X m)
    (hX : letI := D.topology; X.HasFiniteLength)
    (e : letI := D.topology; (ordinary.{u,v} (D := D) hX).ExactBelow m) : letI := D.topology
    (diagram D X.representation).HomologyConcentratedAt m := by
  let := D.topology
  intro k hk x hx
  rcases lt_or_gt_of_ne hk with hl | hg
  · have hb : x ∈ (ordinary.{u,v} (D := D) hX).boundary k := by
      rw [e k hl]
      exact hx
    cases k <;> exact hb
  · have := h k hg
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

variable {a b i j : ℕ}
    {A : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}

/-- The extra cut between the factors increases the vanishing bound by one. -/
theorem SupportAt.productVanishesAbove (s : SupportAt.{u,v} D A i) (t : SupportAt.{u,v} D B j)
    (ha : 0 < a) (hb : 0 < b) (hA : letI := D.topology; A.HasFiniteLength)
    (hB : letI := D.topology; B.HasFiniteLength) : letI := D.topology
    VanishesAbove.{u,v} D ((D.binaryNormalizedProductFunctor a b).obj (A,B)) (i+j+1) := by
  let := D.topology
  let Φ := D.binaryNormalizedProductFunctor.{u,max u v} a b
  refine s.inductionOn hA (fun U _ => VanishesAbove.{u,v} D (Φ.obj (U,B)) (i+j+1))
    (fun U _ h0 => VanishesAbove.of_subsingleton
      (Derivative.ProductVanishing.subsingleton_binary D (U,B) (.inl h0))) ?_
    (fun e => VanishesAbove.middle (e.rightProduct b B hB))
  intro U hU hu su
  refine t.inductionOn hB (fun V _ => VanishesAbove.{u,v} D (Φ.obj (U,V)) (i+j+1))
    (fun V _ h0 => VanishesAbove.of_subsingleton
      (Derivative.ProductVanishing.subsingleton_binary D (U,V) (.inr h0))) ?_
    (fun e => VanishesAbove.middle (e.leftProduct a U hU))
  intro V hV hv sv
  have c := (su.cuspidal ha hu).product (sv.cuspidal hb hv) ha hb
  exact ((c.support (by omega)).concentrated (by omega)
    (binaryProduct_preservesFiniteLength.{u,v} E D a b U V hU hV)).2.2.2

/-- Concentration for arbitrary finite length inputs on the indicated supports. -/
theorem SupportAt.productHomology (s : SupportAt.{u,v} D A i) (t : SupportAt.{u,v} D B j)
    (ha : 0 < a) (hb : 0 < b) (hA : letI := D.topology; A.HasFiniteLength)
    (hB : letI := D.topology; B.HasFiniteLength) : letI := D.topology
    (diagram D ((D.binaryNormalizedProductFunctor a b).obj (A,B)).representation).HomologyConcentratedAt
      (i+j+1) := by
  let := D.topology
  exact (s.productVanishesAbove t ha hb hA hB).homology
    (binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB)
    (s.productClass t ha hb hA hB).resolves.1

end Langlands.Endoscopy.TwistedAubert.GLComplex
