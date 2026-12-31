import Langlands.Stabilization.Geometric.GlobalProjectedRows

/-! # Transport of a reference transfer row through a common presentation -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V S : Finset (Place F)}
    {A B : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement S} {Z : B.Enlargement S}
    {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place} {l : M.endoClasses N}
    {D : CoefficientSystem.{0,0,0,0} F} {X : D.Resolved}

namespace StableLeviLabel.Presentation

variable (a : Presentation V S)

/-- Compare the splitting model with the projected distribution on
specified pairs of added tests at the reference Levi. -/
structure ReferenceRow (Y : A.Enlargement S) (l : M.endoClasses N) where
  classes : M.classes N ≃ A.Z.unramifiedClasses A.V S
  pairs : Set (Y.P.tests × a.Y.P.tests)
  transfer : ∀ t ∈ pairs, a.Y.I.stableOrbital a.added t.2 =
    Finsupp.linearCombination ℂ (fun k => Y.P.orbital (classes k)) (M.transferVector l) t.1

/-- The sum form allows the transfer law on inserted pairs at a proper
datum to be used directly. -/
def ReferenceRow.of_sum (e : M.classes N ≃ A.Z.unramifiedClasses A.V S)
    (s : Set (Y.P.tests × a.Y.P.tests))
    (h : ∀ t ∈ s, a.Y.I.stableOrbital a.added t.2 =
      ((M.transferVector l).embDomain e.toEmbedding).sum fun j c => c * Y.P.orbital j t.1) :
    a.ReferenceRow Y l where
  classes := e
  pairs := s
  transfer t ht := by
    refine (h t ht).trans ?_
    refine Eq.trans (b := Finsupp.linearCombination ℂ Y.P.orbital
      ((M.transferVector l).embDomain e.toEmbedding) t.1) ?_ ?_
    · rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,LinearMap.sum_apply]
      rfl
    · rw [Finsupp.linearCombination_embDomain]
      rfl

def ReferenceRow.direct (e : M.classes N ≃ a.Z.unramifiedClasses V S)
    (h : a.Y.I.transferRow a.added = (M.transferVector l).embDomain e.toEmbedding) :
    a.ReferenceRow a.Y l :=
  ReferenceRow.of_sum a e {t | t.1 = t.2} (by
    rintro ⟨x,y⟩ (he : x = y)
    subst y
    exact (a.Y.I.transfer_law _ x).trans (by rw [h]))

def enlargedFactor (u : a.T.space) (v : a.Y.P.tests) : StableFactor F :=
  ⟨a.Y.atLevel.setting,a.Y.P.tensor u v,a.d.val⟩

/-- Cancel the original evaluation in two compatible representations.
The source need not be quasi-split. -/
theorem added_of_tensors (hr : Z.Coverage) {d : Option Z.D.ΔE}
    {y : B.D.ΔE} {k : Z.I.Stable} (hd : d = some (Z.I.productE y k))
    (hi : B.ζ.IsUnipotentPart S (Z.I.productE y k).1)
    {f : B.T.space} {u : a.T.space} (hf : B.D.endoscopic y f ≠ 0)
    (ho : (hr.original f d).Represents (some (a.representative u)))
    {g : Z.P.tests} {v : a.Y.P.tests}
    (ht : (⟨Z.atLevel.setting,Z.P.tensor f g,d⟩ : OriginalFactor F).Represents
      (some (a.enlargedFactor u v))) : Z.I.stableOrbital k g = a.Y.I.stableOrbital a.added v := by
  have he := ho.eval_eq
  rw [Enlargement.Coverage.original,hd,hr.restrict_product y k hi] at he
  change B.D.endoscopic y f = a.D.endoscopic a.original.val u at he
  have ht' := ht.eval_eq
  rw [hd] at ht'
  change Z.D.endoscopic (Z.I.productE y k) (Z.P.tensor f g) =
    a.label.evaluate (a.Y.P.tensor u v) at ht'
  rw [Z.I.productE_apply,a.evaluate_tensor,← he] at ht'
  exact mul_left_cancel₀ hf ht'

end StableLeviLabel.Presentation

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {U W : X.StableBlock S} {E : U.Presentations V} {G : W.Presentations V}
    (C : Common E G) (i : U.Index)

/-- An added test on each side has the same value at the projected label
when the two pullbacks agree under the common added orbital form. -/
def SameValue (x : (E.data i).Y.P.tests) (v : (G.data (C.change.matching.index i)).Y.P.tests) : Prop :=
  let t := C.target.data (C.left.change.matching.index i)
  t.Y.I.stableOrbital t.added ((C.left.tensor i).extra x) =
    t.Y.I.stableOrbital t.added ((C.rightTensor i).extra v)

theorem sameValue_iff (x : (E.data i).Y.P.tests) (v : (G.data (C.change.matching.index i)).Y.P.tests) :
    C.SameValue i x v ↔ (E.data i).Y.I.stableOrbital (E.data i).added x =
      (G.data (C.change.matching.index i)).Y.I.stableOrbital
        (G.data (C.change.matching.index i)).added v := by
  rw [(C.left.tensor i).added_eq x,(C.rightTensor i).added_eq v]
  rfl

/-- Move the source tests by their orbital values and the auxiliary tests
by the common pullbacks. The original representative works for every
added test in the chosen spanning family. -/
structure RowTests (R : (E.data i).ReferenceRow Y l) (hr : Z.Coverage) (d : Option Z.D.ΔE) where
  measured : Z.Measures
  classes : A.Z.unramifiedClasses A.V S ≃ B.Z.unramifiedClasses B.V S
  tests : Set (finiteHecke B.ζ (S \ B.V))
  span : Submodule.span ℂ tests = ⊤
  lift : ∀ f : B.T.space,
    let b := G.data (C.change.matching.index i)
    ∃ u : b.T.space, (hr.original f d).Represents (some (b.representative u)) ∧
      ∀ g ∈ tests, ∃ t ∈ R.pairs, ∃ v : b.Y.P.tests,
        (∀ j, Y.P.orbital j t.1 = Z.finiteOrbitals measured.inclusion (classes j) g) ∧
        C.SameValue i t.2 v ∧
        (⟨Z.atLevel.setting,Z.P.tensor f (Submodule.inclusion measured.inclusion g),d⟩ :
          OriginalFactor F).Represents (some (b.enlargedFactor u v))

namespace RowTests

variable {C i} {R : (E.data i).ReferenceRow Y l} {hr : Z.Coverage} {d : Option Z.D.ΔE}
    (T : C.RowTests i R hr d)

theorem measures (hi : ∀ x, d = some x → B.ζ.IsUnipotentPart S x.1) :
    Z.MeasuresImage d l (R.classes.trans T.classes) := by
  intro y k hd
  obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne y
  obtain ⟨u,ho,hu⟩ := T.lift f
  refine ⟨⟨T.measured.inclusion,T.measured.measured,T.tests,T.span,?_⟩⟩
  intro g hg
  obtain ⟨t,ht,v,hx,hv,he⟩ := hu g hg
  have h := (G.data (C.change.matching.index i)).added_of_tensors hr hd (hi _ hd) hf ho he
  refine h.trans (((C.sameValue_iff i _ _).mp hv).symm.trans ((R.transfer t ht).trans ?_))
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Equiv.trans_apply,hx]

end RowTests
end CoefficientSystem.Resolved.StableBlock.Common

namespace CoefficientCase

theorem Enlargement.identity_of_sourceImage (Z : B.Enlargement S) (L : Z.atLevel.LowerFamilies)
    (ht : ∀ e, (Z.C.proper.aux e).ToralImages) (e : Option Z.C.proper.reps.Index)
    (d : ↥(Z.sourceCase L e).D.Δ)
    (hi : (Z.sourceCase L e).ζ.IsUnipotentPart (Z.sourceCase L e).V d.val.1)
    (x : Z.D.ΔE) (hx : Z.sourceImage L e d = some x) : B.ζ.IsUnipotentPart S x.1 := by
  cases e with
  | none =>
    obtain rfl : d.val = x := Option.some.inj hx
    exact hi
  | some e => exact ((ht e).preservesIdentity d x hx).mp hi

namespace StableLevel.Sources.ProductData

open CoefficientSystem.Resolved.StableBlock

variable {p : B.ζ.Part B.V} {R : StableLevel B p S} {L : R.Sources} {z : R.Position}
    (P : L.ProductData X z) {U : X.StableBlock S} {E : U.Presentations V}
    {G : P.block.Presentations V} (C : Common E G) (i : U.Index)
    (H : (E.data i).ReferenceRow Y l)

abbrev image (j : P.block.Index) :=
  (R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 ⟨⟨P.part,j.val⟩,j.property.2⟩

theorem measured_of_tests (m : M.Levi)
    (T : C.RowTests i H P.rows (P.image (C.change.matching.index i)))
    (ho : ∀ k, M.weighted m N k = R.orbitalAt z.1 (T.classes (H.classes k))) :
    P.Measured m l (C.change.matching.index i) := by
  refine ⟨H.classes.trans T.classes,T.measures ?_,ho⟩
  exact (R.X.atLevi z.1).identity_of_sourceImage (L.lowerAt z.1) P.toral z.2
    ⟨⟨P.part,(C.change.matching.index i).val⟩,(C.change.matching.index i).property.2⟩ P.identity

end StableLevel.Sources.ProductData
end CoefficientCase
end Langlands.Stabilization.Geometric
