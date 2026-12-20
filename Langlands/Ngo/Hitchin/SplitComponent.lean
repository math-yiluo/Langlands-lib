import Langlands.Ngo.Hitchin.ComponentCurve
import Langlands.Ngo.Hitchin.SplitCameralPair

/-! # The marked connected component of the normalized split cameral cover -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open ComponentDeck

variable {B : Scheme.{u}} (X : Over B) {T C P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  (π : T ⟶ C) (F : DeckSections P H φ) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} (a : Parameter X C (Over.mk s))
  (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left)
  (L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ))

/-- A normalization and marked lift realizing the prescribed inertia and
component stabilizer of the split cameral cover. -/
structure SplitComponent where
  Z : Scheme.{u}
  noeth : IsLocallyNoetherian Z
  ν : Z ⟶ (splitCameralCover X P π a).left
  normal : IsCurveNormalization ν
  z : Spec (.of k) ⟶ Z
  marked : IsSplitMark X a π (𝟙 _) t r (z ≫ ν)
  τ : SemidirectProduct W D φ →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom))
  comm : ∀ g, (τ g).asIso.hom.left ≫ ν = ν ≫ (splitCameralAction X a π F α hπ g).asIso.hom.left
  pair : (componentInertia (underlyingAction τ) (z (IsLocalRing.closedPoint k)),
    componentStabilizer (underlyingAction τ) (z (IsLocalRing.closedPoint k))) = L

variable {X π F α hπ a t r L}

theorem IsSplitCameralPair.exists_component (h : IsSplitCameralPair X π F α hπ a t r L) :
    Nonempty (SplitComponent X π F α hπ a t r L) := by
  obtain ⟨Z, ν, hν⟩ := h.2.2.1
  obtain ⟨⟨z, hz, -⟩, hs⟩ := h.2.2.2 Z ν hν
  obtain ⟨τ, hτ, e⟩ := hs z hz
  have : IsNoetherian (splitCameralCover X P π a).left := h.1
  have : IsFinite ν := hν.1
  exact ⟨⟨Z, LocallyOfFiniteType.isLocallyNoetherian ν, ν, hν, z, hz, τ, hτ, e⟩⟩

namespace SplitComponent

attribute [local instance] noeth

variable (A : SplitComponent X π F α hπ a t r L)

abbrev point : A.Z := A.z (IsLocalRing.closedPoint k)

/-- The component map to the split cameral cover. -/
abbrev toSplit : part A.point ⟶ (splitCameralCover X P π a).left := inclusion A.point ≫ A.ν

/-- The component projection to the curve over the parameter field. -/
abbrev projection := markedProjection A.ν A.z

theorem mark_spec : IsSplitMark X a π (𝟙 _) t r (ComponentDeck.mark A.z ≫ A.toSplit) := by
  unfold toSplit point
  rw [mark_inclusion_assoc]
  exact A.marked

theorem stabilizer : L.2 = componentStabilizer (underlyingAction A.τ) A.point :=
  (congrArg Prod.snd A.pair).symm

/-- The actual action of the second subgroup in the pair on the component. -/
def deck : L.2 →* Aut (Over.mk (A.toSplit ≫ (splitCameralCover X P π a).hom)) :=
  overAction A.point A.ν A.τ A.stabilizer.le

@[reassoc] theorem deck_comm (g : L.2) :
    (A.deck g).asIso.hom.left ≫ A.toSplit =
      A.toSplit ≫ (splitCameralAction X a π F α hπ g).asIso.hom.left :=
  overAction_comm A.point A.ν A.τ A.stabilizer.le _ A.comm g

theorem inertia_eq :
    (Subgroup.closure {g : L.2 | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (p : Spec (.of Ω) ⟶ part A.point), p ≫ (A.deck g).asIso.hom.left = p}).map L.2.subtype =
      L.1 :=
  (inertia A.point (underlyingAction A.τ) A.stabilizer).trans (congrArg Prod.fst A.pair)

variable {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
  [IsNoetherian (splitCameralCover X P π a).left]

theorem curve [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
    (ht : Set.range (t ≫ π.left) ⊆ rs) :
    CurveProperties A.projection.left (Hitchin.projection X (Over.mk s)) :=
  normalized_curve A.normal A.z A.marked ht

variable [Smooth X.hom]

theorem etale (rs : C.left.Opens) [Etale (π.left ∣_ rs)] :
    Etale (A.projection.left ∣_ regularOpen X rs a) := by
  let d := (splitCameralCover X P π a).hom
  let U := regularOpen X rs a
  have : Etale (d ∣_ U) := MarkedSplitCameralProof.split_etale X rs a π
  have : IsIso (A.ν ∣_ (d ⁻¹ᵁ U)) := split_normalization_regular rs A.normal
  change Etale (((inclusion A.point ≫ A.ν) ≫ d) ∣_ U)
  rw [morphismRestrict_comp, morphismRestrict_comp]
  infer_instance

private theorem regular_inj {R : Scheme.{u}} {b c : R ⟶ A.Z}
    (he : b ≫ A.ν = c ≫ A.ν)
    (hu : Set.range (b ≫ A.ν ≫ (splitCameralCover X P π a).hom) ⊆
      (regularOpen X rs a : Set _)) : b = c := by
  let V := (splitCameralCover X P π a).hom ⁻¹ᵁ regularOpen X rs a
  have : IsIso (A.ν ∣_ V) := split_normalization_regular rs A.normal
  have hs : Set.range (b ≫ A.ν) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hu ⟨y, rfl⟩
  let f := IsOpenImmersion.lift V.ι (b ≫ A.ν) hs
  have hf : f ≫ V.ι = b ≫ A.ν := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l, hl, hb⟩ := (isPullback_morphismRestrict A.ν V).exists_lift f b hf
  obtain ⟨j, hj, hc⟩ := (isPullback_morphismRestrict A.ν V).exists_lift f c (hf.trans he)
  have e := (cancel_mono (A.ν ∣_ V)).mp (hl.trans hj.symm)
  rw [← hb, ← hc, e]

omit [Smooth X.hom] [Etale P.hom] [AlgebraicGeometry.IsNoetherian (splitCameralCover X P π a).left] in
private theorem mem_stabilizer {Ω : Type u} [Field Ω]
    (b c : Spec (.of Ω) ⟶ part A.point) (g : SemidirectProduct W D φ)
    (hg : c ≫ inclusion A.point = (b ≫ inclusion A.point) ≫ (A.τ g).asIso.hom.left) :
    g ∈ L.2 := by
  rw [A.stabilizer]
  let y := IsLocalRing.closedPoint Ω
  have hb : ConnectedComponents.mk ((b ≫ inclusion A.point) y) = .mk A.point := (b y).property
  have hc : ConnectedComponents.mk ((c ≫ inclusion A.point) y) = .mk A.point := (c y).property
  change (underlyingAction A.τ g).asIso.hom A.point ∈ connectedComponent A.point
  rw [← ConnectedComponents.coe_eq_coe', ← componentMap_mk, ← hb]
  rw [hg] at hc
  exact hc.trans hb.symm

/-- Over a geometric point of the regular locus, the unique translator
on the split cover belongs to the stabilizer and acts on the chosen component. -/
theorem torsor (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b c : Spec (.of Ω) ⟶ part A.point)
    (he : b ≫ A.projection.left = c ≫ A.projection.left)
    (hu : Set.range (b ≫ A.projection.left) ⊆
      (regularOpen X rs a : Set (family X (Over.mk s)).left)) :
    ∃! g : L.2, c = b ≫ (A.deck g).asIso.hom.left := by
  let d := (splitCameralCover X P π a).hom
  change b ≫ A.toSplit ≫ d = c ≫ A.toSplit ≫ d at he
  change Set.range (b ≫ A.toSplit ≫ d) ⊆ _ at hu
  obtain ⟨g, hg, hg'⟩ := MarkedSplitCameralProof.split_torsor X rs a π F α hπ hα hF Ω
    (b ≫ A.toSplit) (c ≫ A.toSplit) (by simpa only [Category.assoc] using he)
    (by simpa only [Category.assoc] using hu)
  have hc : c ≫ inclusion A.point = (b ≫ inclusion A.point) ≫ (A.τ g).asIso.hom.left := by
    apply A.regular_inj (rs := rs)
    · simpa only [toSplit, Category.assoc, A.comm] using hg
    · rw [he] at hu
      simpa only [toSplit, Category.assoc] using hu
  let j : L.2 := ⟨g, A.mem_stabilizer b c g hc⟩
  refine ⟨j, ?_, ?_⟩
  · apply (cancel_mono (inclusion A.point)).mp
    rw [hc, Category.assoc b (A.deck j).asIso.hom.left]
    exact (Category.assoc _ _ _).trans
      (congrArg (b ≫ ·) (overAction_inclusion A.point A.ν A.τ A.stabilizer.le j).symm)
  · intro g' hg''
    apply Subtype.ext
    apply hg'
    simp only [hg'', Category.assoc, A.deck_comm]

end SplitComponent
end Langlands.Ngo.Hitchin
