import Langlands.Ngo.Hitchin.ComponentDeck
import Langlands.Ngo.Hitchin.NormalizedNorm
import Langlands.AlgebraicGeometry.StratifiedMonodromyGeometry
import Langlands.AlgebraicGeometry.CurveFinitePullbackDegree
import WeilConjectures.AlgebraicGeometry.Curve.NormalSmooth

/-! # The curve of the marked component -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry
universe u

namespace Langlands.Ngo.Hitchin.ComponentDeck

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

/-- The geometric properties of the component cover and its source curve. -/
structure CurveProperties (p : Z ⟶ X) (q : X ⟶ Spec (.of k)) : Prop where
  finite : IsFinite p
  flat : Flat p
  onto : Surjective p
  presentation : LocallyOfFinitePresentation p
  integral : IsIntegral Z
  proper : IsProper (p ≫ q)
  smooth : SmoothOfRelativeDimension 1 (p ≫ q)

variable [IsLocallyNoetherian Z] (x : Z) (f : Z ⟶ X) [IsFinite f]
  (U : X.Opens) [Etale (f ∣_ U)]

/-- A component meeting the étale part of a finite cover of an irreducible
scheme already maps onto the base. -/
theorem onto_of_etale [IrreducibleSpace X] (hx : f x ∈ U) :
    Surjective (inclusion x ≫ f) := by
  have : IsClosedImmersion (inclusion x) := closed x
  let p := inclusion x ≫ f
  have : IsFinite p := by unfold p; infer_instance
  have : Etale (p ∣_ U) := by
    unfold p
    rw [morphismRestrict_comp]
    infer_instance
  let g := (p ∣_ U) ≫ U.ι
  have : Nonempty (p ⁻¹ᵁ U).toScheme := ⟨⟨⟨x, rfl⟩, hx⟩⟩
  have : Etale g := by unfold g; infer_instance
  have hd : Dense (Set.range g) := g.isOpenMap.isOpen_range.dense (Set.range_nonempty g)
  have hs : Set.range g ⊆ Set.range p := by
    unfold g
    rw [morphismRestrict_ι]
    rintro _ ⟨z, rfl⟩
    exact ⟨(p ⁻¹ᵁ U).ι z, rfl⟩
  exact ⟨fun y => p.isClosedMap.isClosed_range.closure_subset (hd.mono hs y)⟩

/-- A finite normal cover of a smooth proper integral curve over a perfect
field yields a smooth proper integral curve on each component meeting the
étale locus, with finite flat projection. -/
theorem curve_of_etale [PerfectField k] [IsNormal Z] [IsIntegral X]
    (q : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] [IsProper q]
    (hx : f x ∈ U) : CurveProperties (inclusion x ≫ f) q := by
  let p := inclusion x ≫ f
  have : IsClosedImmersion (inclusion x) := closed x
  have : IsFinite p := by unfold p; infer_instance
  have : Surjective p := onto_of_etale x f U hx
  have hn : IsNormal (part x) := inferInstance
  have : IsIntegral (part x) := connectedLocallyNoetherianDomainStalksIntegral (part x)
    inferInstance inferInstance hn.stalk_isDomain
  have : Flat p := by
    let : X.Over (Spec (.of k)) := ⟨q⟩
    have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 q›
    apply Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (k := k)
    have h := (genericPoint_spec (part x)).image p.continuous
    rw [Set.image_univ, Set.range_eq_univ.mpr p.surjective, closure_univ] at h
    exact h.eq (genericPoint_spec X)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  have hp : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  refine ⟨inferInstance, inferInstance, inferInstance, hp, inferInstance, inferInstance, ?_⟩
  apply smoothOfRelativeDimension_one_of_isIntegrallyClosed_stalk (p ≫ q)
    (fun z => ⟨hn.stalk_isDomain z, hn.stalk_normal z⟩)
  rw [StratifiedMonodromy.finite_dim p, topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 q]
  simp

section Split

variable {B : Scheme.{u}} {C₀ : Over B} {T C P : Over C₀.left}
  {rs : C.left.Opens} {π : T ⟶ C} {s : Spec (.of k) ⟶ B}
  {a : Parameter C₀ C (Over.mk s)} {t : Spec (.of k) ⟶ T.left}
  {r : Spec (.of k) ⟶ P.left} {ν : Z ⟶ (splitCameralCover C₀ P π a).left}

/-- The finite map on the component of a marked normalization. -/
abbrev markedProjection (ν : Z ⟶ (splitCameralCover C₀ P π a).left) (z : Spec (.of k) ⟶ Z) :=
  splitCurveMap (inclusion (z (IsLocalRing.closedPoint k)) ≫ ν)

/-- The connected component used for the induced torus has the geometric
properties required for the degree of a restricted unit torsor. -/
theorem normalized_curve [PerfectField k] [SmoothOfRelativeDimension 1 C₀.hom]
    [IsProper C₀.hom] [GeometricallyConnected C₀.hom]
    [IsFinite π.left] [Etale (π.left ∣_ rs)] [IsFinite P.hom] [Etale P.hom]
    [IsNoetherian (splitCameralCover C₀ P π a).left] (hν : IsCurveNormalization ν)
    (z : Spec (.of k) ⟶ Z) (hz : IsSplitMark C₀ a π (𝟙 _) t r (z ≫ ν))
    (ht : Set.range (t ≫ π.left) ⊆ rs) :
    CurveProperties (markedProjection ν z).left (projection C₀ (Over.mk s)) := by
  let q : (family C₀ (Over.mk s)).left ⟶ Spec (.of k) := projection C₀ (Over.mk s)
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s C₀.hom).flip inferInstance
  have : GeometricallyConnected q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s C₀.hom).flip inferInstance
  have : IsProper q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s C₀.hom).flip inferInstance
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : IsLocallyNoetherian (family C₀ (Over.mk s)).left := LocallyOfFiniteType.isLocallyNoetherian q
  have : ConnectedSpace (family C₀ (Over.mk s)).left :=
    GeometricallyConnected.connectedSpace_of_subsingleton q
  have : IsNormal (family C₀ (Over.mk s)).left :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  have : IsIntegral (family C₀ (Over.mk s)).left :=
    connectedLocallyNoetherianDomainStalksIntegral _ inferInstance inferInstance fun _ => inferInstance
  have : Smooth C₀.hom := SmoothOfRelativeDimension.smooth 1 C₀.hom
  let d := (splitCameralCover C₀ P π a).hom
  let V := regularOpen C₀ rs a
  have : IsFinite ν := hν.1
  have : IsNormal Z := hν.2.1
  have : Etale (d ∣_ V) := MarkedSplitCameralProof.split_etale C₀ rs a π
  have : IsIso (ν ∣_ (d ⁻¹ᵁ V)) := split_normalization_regular rs hν
  have : Etale ((ν ≫ d) ∣_ V) := by rw [morphismRestrict_comp]; infer_instance
  have he : t ≫ π.left = z ≫ (ν ≫ d) ≫ a.left := by
    rw [← hz.2.1]
    simp only [Category.assoc, (cameral_isPullback C₀ π a).w]
    rfl
  let m := z (IsLocalRing.closedPoint k)
  have hm : (ν ≫ d) m ∈ V := ht ⟨IsLocalRing.closedPoint k, by rw [he]; rfl⟩
  change CurveProperties ((inclusion m ≫ ν) ≫ d) q
  rw [Category.assoc]
  exact curve_of_etale m (ν ≫ d) V q hm

end Split
end Langlands.Ngo.Hitchin.ComponentDeck
