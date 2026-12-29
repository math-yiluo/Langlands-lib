import Langlands.Stabilization.Geometric.RegularOrbitSupport

/-! # Intrinsic local orbital quotients of the measured places -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory
open scoped CategoryTheory.MonObj Classical

universe u w w'
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  orbitMeasurableSpace orbitBorelSpace

theorem OrbitalLift.integral_scale {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {x : H} (m n : QuotientMeasure x) (f : H → ℂ) :
    orbitalIntegral x m.ν f = (scaleUnit m n : ℂ) * orbitalIntegral x n.ν f := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [Descent.orbitalScale_spec m n, integral_smul_nnreal_measure, NNReal.smul_def,Complex.real_smul]
  rfl

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}

namespace LeviMeasuredPlaces
variable (D : LeviMeasuredPlaces.{u,w} ζ K) (E : LeviMeasuredPlaces.{u,w'} ζ K)

def OnlyRegular : Prop :=
  ∀ i q, ((M.localGroup i.val).component (D.argument i q).j).StronglyRegular (D.argument i q).y

/-- Equality of orbital integrals, without reference to a system of indices or measures. -/
def Agree (M : GlobalKGroup F) (v : Place F)
    (f g : (M.localGroup v).toMultipleGroup.points → ℂ) : Prop :=
  ∀ j (x : ((M.localGroup v).component j).points),
    ((M.localGroup v).component j).StronglyRegular x → ∀ m : QuotientMeasure x,
      orbitalIntegral x m.ν (fun a => f ⟨j,a⟩) = orbitalIntegral x m.ν (fun a => g ⟨j,a⟩)

variable {D E} (i : V)

theorem agree_of_equal {f g : (D.places.tests i).Test} (h : D.CoversRegular)
    (he : (D.places.tests i).classOf f = (D.places.tests i).classOf g) :
    Agree M i.val (D.places.embed i f) (D.places.embed i g) := by
  intro j x hx m
  obtain ⟨q,hq⟩ := h i j x hx
  have eq := (D.local_value i q f).2.trans
    (((D.places.tests i).classOf_eq_iff f g).mp he q |>.trans (D.local_value i q g).2.symm)
  generalize D.argument i q = t at hq eq
  obtain ⟨a,y,n⟩ := t
  cases hq
  rw [integral_scale m n,integral_scale m n (fun z => D.places.embed i g ⟨_,z⟩),eq]

theorem equal_of_agree {f g : (D.places.tests i).Test} (h : D.OnlyRegular)
    (he : Agree M i.val (D.places.embed i f) (D.places.embed i g)) :
    (D.places.tests i).classOf f = (D.places.tests i).classOf g := by
  refine ((D.places.tests i).classOf_eq_iff f g).mpr fun q => ?_
  exact (D.local_value i q f).2.symm.trans
    ((he _ _ (h i q) (D.argument i q).m).trans (D.local_value i q g).2)

variable (D E)

def sameTests : (D.places.tests i).Test ≃ₗ[ℂ] (E.places.tests i).Test := by
  rcases i with ⟨w|v,h⟩ <;> exact LinearEquiv.refl ℂ _

theorem embed_same (a : (D.places.tests i).Test) :
    E.places.embed i (sameTests D E i a) = D.places.embed i a := by
  rcases i with ⟨w|v,h⟩ <;> rfl

theorem ordinary_same : D.places.ordinary i = E.places.ordinary i := by
  rcases i with ⟨w|v,h⟩ <;> rfl

variable {D E}

/-- Forget any additional arguments, allowing an arbitrary change of regular measures. -/
def regularMap (h : D.CoversRegular) (k : E.OnlyRegular) :
    (D.places.tests i).Q →ₗ[ℂ] (E.places.tests i).Q :=
  (D.places.tests i).kernel.liftQ
    ((E.places.tests i).classOf.comp (sameTests D E i).toLinearMap) (by
      intro a ha
      rw [← Tests.ker_classOf, LinearMap.mem_ker] at ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_zero
        (E.places.tests i).classOf]
      apply equal_of_agree i k
      rw [embed_same,map_zero]
      simpa only [map_zero] using agree_of_equal i h (f := a) (g := 0) (by rwa [map_zero]))

theorem regularMap_class (h : D.CoversRegular) (k : E.OnlyRegular)
    (a : (D.places.tests i).Test) :
    regularMap i h k ((D.places.tests i).classOf a) =
      (E.places.tests i).classOf (sameTests D E i a) := rfl

theorem regularMap_surjective (h : D.CoversRegular) (k : E.OnlyRegular) :
    Function.Surjective (regularMap i h k) := by
  intro x
  obtain ⟨a,rfl⟩ := (E.places.tests i).kernel.mkQ_surjective x
  obtain ⟨b,rfl⟩ := (sameTests D E i).surjective a
  exact ⟨(D.places.tests i).classOf b,rfl⟩

theorem regularMap_compact (h : D.CoversRegular) (k : E.OnlyRegular)
    {x : (D.places.tests i).Q} (hx : D.places.Compact i x) :
    E.places.Compact i (regularMap i h k x) := by
  obtain ⟨a,ha,rfl⟩ := (D.places.compact_iff i x).mp hx
  refine (E.places.compact_iff i _).mpr ⟨sameTests D E i a,?_,rfl⟩
  rwa [embed_same,← ordinary_same D E i]

theorem regularMap_zero (h : D.CoversRegular) (k : E.OnlyRegular)
    (a : (D.places.tests i).Index) (b : (E.places.tests i).Index)
    (hab : (⟨(D.argument i a).j,(D.argument i a).y⟩ :
      (M.localGroup i.val).toMultipleGroup.points) =
      ⟨(E.argument i b).j,(E.argument i b).y⟩)
    (x : (D.places.tests i).Q) (hx : (D.places.tests i).eval a x = 0) :
    (E.places.tests i).eval b (regularMap i h k x) = 0 := by
  obtain ⟨f,rfl⟩ := (D.places.tests i).kernel.mkQ_surjective x
  change (D.places.tests i).orbital a f = 0 at hx
  change (E.places.tests i).orbital b (sameTests D E i f) = 0
  rw [← (E.local_value i b _).2, embed_same]
  rw [← (D.local_value i a _).2] at hx
  generalize D.argument i a = t at hab hx
  generalize E.argument i b = s at hab ⊢
  obtain ⟨j,y,m⟩ := t
  obtain ⟨j',y',n⟩ := s
  cases hab
  rw [integral_scale n m,hx,mul_zero]

set_option maxHeartbeats 2400000 in
theorem regularMap_projected (h : D.CoversRegular) (k : E.OnlyRegular)
    (l : GlobalLeviEmbedding M G) {x : (D.places.tests i).Q}
    (hx : D.places.Projected l i x) : E.places.Projected l i (regularMap i h k x) := by
  rcases i with ⟨a | v,hv⟩
  · exact False.elim hx
  let i : V := ⟨.inr v,hv⟩
  intro j
  obtain ⟨S,hS,hxS⟩ := hx j
  refine ⟨S,hS,fun b hb => ?_⟩
  obtain ⟨⟨j',a⟩,ha⟩ := h i j (E.finite v hv j b).y (k i ⟨j,b⟩)
  change (⟨j',(D.finite v hv j' a).y⟩ :
    (M.localGroup (.inr v)).toMultipleGroup.points) = ⟨j,(E.finite v hv j b).y⟩ at ha
  obtain ⟨rfl,hy⟩ := Sigma.mk.inj ha
  refine regularMap_zero i h k ⟨j',a⟩ ⟨j',b⟩ ha x ?_
  apply hxS a
  let : ValuativeRel (AtPlace F (.inr v)) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    (CompletionPadic.topologicalData v).localField
  have he : (D.places.chart v hv j').ht a = (E.places.chart v hv j').ht b :=
    congrArg ((M.localGroup (.inr v)).component j').padicChart.height (eq_of_heq hy)
  rwa [he]

theorem regularMap_inverse (h : D.CoversRegular) (k : E.OnlyRegular)
    (h' : E.CoversRegular) (k' : D.OnlyRegular) :
    Function.LeftInverse (regularMap i h' k') (regularMap i h k) := by
  intro x
  obtain ⟨a,rfl⟩ := (D.places.tests i).kernel.mkQ_surjective x
  change (D.places.tests i).classOf (sameTests E D i (sameTests D E i a)) =
    (D.places.tests i).classOf a
  apply congrArg
  apply D.places.faithful i
  rw [embed_same,embed_same]

def regularEquiv (h : D.CoversRegular) (k : E.OnlyRegular)
    (h' : E.CoversRegular) (k' : D.OnlyRegular) :
    (D.places.tests i).Q ≃ₗ[ℂ] (E.places.tests i).Q :=
  LinearEquiv.ofLinearMap (regularMap i h k) (regularMap i h' k')
    (LinearMap.ext (regularMap_inverse i h' k' h k))
    (LinearMap.ext (regularMap_inverse i h k h' k'))

theorem regularEquiv_compact (h : D.CoversRegular) (k : E.OnlyRegular)
    (h' : E.CoversRegular) (k' : D.OnlyRegular) (x : (D.places.tests i).Q) :
    E.places.Compact i (regularEquiv i h k h' k' x) ↔ D.places.Compact i x := by
  refine ⟨fun hx => ?_,regularMap_compact i h k⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    (show D.places.Compact i ((regularEquiv i h k h' k').symm
      (regularEquiv i h k h' k' x)) from regularMap_compact i h' k' hx)

theorem regularEquiv_projected (h : D.CoversRegular) (k : E.OnlyRegular)
    (h' : E.CoversRegular) (k' : D.OnlyRegular)
    (l : GlobalLeviEmbedding M G) (x : (D.places.tests i).Q) :
    E.places.Projected l i (regularEquiv i h k h' k' x) ↔ D.places.Projected l i x := by
  refine ⟨fun hx => ?_,regularMap_projected i h k l⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    (show D.places.Projected l i ((regularEquiv i h k h' k').symm
      (regularEquiv i h k h' k' x)) from regularMap_projected i h' k' l hx)

end LeviMeasuredPlaces

variable (hζ : ζ.IsUnitary) (K : ArchCompact W V) (frame : V → HaarFrame.{u})

theorem regularPlaces_only : (regularPlaces K frame hζ).OnlyRegular := by
  rintro ⟨w|v,hv⟩ q <;> exact q.2.property

theorem regularPlaces_equal (i : V) (f g : ((regularPlaces K frame hζ).places.tests i).Test) :
    let D := regularPlaces K frame hζ
    (D.places.tests i).classOf f = (D.places.tests i).classOf g ↔
      LeviMeasuredPlaces.Agree M i.val (D.places.embed i f) (D.places.embed i g) :=
  ⟨LeviMeasuredPlaces.agree_of_equal i (regularPlaces_cover hζ K frame),
    LeviMeasuredPlaces.equal_of_agree i (regularPlaces_only hζ K frame)⟩

end Langlands.Stabilization.Geometric
