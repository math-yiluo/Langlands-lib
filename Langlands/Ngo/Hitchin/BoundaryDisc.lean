import Langlands.Ngo.Hitchin.DiscReductionLabel
import Langlands.Ngo.Hitchin.DiscDominance
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.AlgebraicGeometry.SmoothDvrAffineOpenGeometry
import Langlands.GroupScheme.Loop.NeutralCosetsProof

/-! # A punctured disc at an exceptional point -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} {i : J ⟶ K} (D : Support (X := X) K) (v : D.bad)

/-- A coordinate disc centred at a specified exceptional point. -/
structure Disc where
  d : FormalDisc X (𝟙 (Spec (.of k)))
  centre : d.point (basePoint k) = v.val

def complement : X.left.Opens := ⟨{v.val}ᶜ, (D.closed v).isOpen_compl⟩

namespace Disc

variable {D v} (d : D.Disc v)

theorem nonempty [IsAlgClosed k] [LocallyOfFiniteType X.hom]
    [SmoothOfRelativeDimension 1 X.hom] : Nonempty (D.Disc v) := by
  let x := pointOfClosedPoint X.hom v.val (D.closed v)
  obtain ⟨δ, he⟩ := smoothCurveFormalDisc k X k (𝟙 _) x (pointOfClosedPoint_comp _ _ _)
  exact ⟨δ, by rw [he]; exact pointOfClosedPoint_apply _ _ _ _⟩

local notation "A" => CommAlgCat.of (CommRingCat.of k) k
local notation "O" => PowerSeries k
local instance residue : Algebra O k := PowerSeries.constantCoeff.toAlgebra

abbrev p : Spec (.of O) ⟶ X.left := d.d.toCurve

theorem special : (Spec.algebraMap O k ≫ d.p) (basePoint k) = v.val := d.centre

private theorem at_zero : Spec.algebraMap O k (basePoint k) = IsLocalRing.closedPoint O := by
  have hs : Function.Surjective (algebraMap O k) := fun x =>
    ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  have : IsLocalHom (algebraMap O k) := IsLocalHom.of_surjective _ hs
  exact IsLocalRing.comap_closedPoint (algebraMap O k)

theorem closed : d.p (IsLocalRing.closedPoint O) = v.val := by
  rw [← at_zero]
  exact d.special

variable [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]

theorem away : ∃ x, d.p x ≠ v.val := by
  let U := D.complement v
  have hU : (U : Set X.left).Nonempty := by
    by_contra! h
    have he (x : X.left) : x = v.val := by
      by_contra hn
      exact (show x ∉ (U : Set X.left) by rw [h]; exact Set.notMem_empty _) hn
    have : Subsingleton X.left := ⟨fun x y => (he x).trans (he y).symm⟩
    have : Nonempty X.left := ⟨v.val⟩
    have ht := topologicalKrullDim_zero_of_discreteTopology X.left
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom 1] at ht
    norm_num at ht
  let a : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let q := (family X a).hom
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 _) X.hom))
  have hv : ((q ⁻¹ᵁ U) : Set (family X a).left).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    obtain ⟨y, rfl⟩ := q.surjective x
    exact ⟨y, hx⟩
  have hσ : Spec.map (CommRingCat.ofHom (RingHom.id k)) ≫ 𝟙 (Spec (.of k)) = a.hom := by
    rw [Category.comp_id, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  have hd := d.d.extend_preimage_ne_bot (RingHom.id k) hσ (q ⁻¹ᵁ U) hv
  have e : d.d.extend (RingHom.id k) hσ ≫ q = d.p := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    have hm : PowerSeries.map (RingHom.id k) = RingHom.id O := by ext z n; rfl
    rw [pullback.lift_snd, hm, CommRingCat.ofHom_id, Spec.map_id,
      Category.id_comp]
  by_contra! h
  apply hd
  apply eq_bot_iff.mpr
  intro x hx
  change (d.d.extend (RingHom.id k) hσ ≫ q) x ≠ v.val at hx
  exact (hx ((congrArg (fun f : Spec (.of O) ⟶ X.left => f x) e).trans (h x))).elim

theorem support_preimage (x : Spec (.of O)) (hx : d.p x ∈ D.bad) :
    x = Spec.algebraMap O k (basePoint k) := by
  have hc := D.closed ⟨d.p x, hx⟩
  have h (y : Spec (.of O)) (hxy : x ⤳ y) : d.p y = d.p x :=
    (hxy.map d.p.continuous).mem_closed hc (Set.mem_singleton _)
  have e : d.p x = v.val :=
    (h _ (IsLocalRing.specializes_closedPoint x)).symm.trans d.closed
  rcases Langlands.AlgebraicGeometry.SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed
      O x with hgen | hclosed
  · obtain ⟨y, hy⟩ := d.away
    apply False.elim
    apply hy
    refine (h _ ?_).trans e
    rw [hgen]
    exact (PrimeSpectrum.le_iff_specializes (R := O) ⟨⊥, inferInstance⟩ y).mp bot_le
  · exact hclosed.trans at_zero.symm

/-- The punctured disc over the curve, in the point convention for loops. -/
abbrev overlap := (Over.map d.p).obj (puncturedSpec A)

abbrev toDisc : d.overlap ⟶ Over.mk d.p := Over.homMk (puncturedSpec A).hom rfl

theorem off_support (x : d.overlap.left) : d.overlap.hom x ∉ D.bad := by
  intro hx
  have he := (d.support_preimage ((puncturedSpec A).hom x) hx).trans at_zero
  have hm : PowerSeries.map (algebraMap k k) = RingHom.id O := by ext z n; rfl
  have hb : (puncturedSpec A).hom = Spec.algebraMap O (LaurentSeries k) := by
    change Spec.map (CommRingCat.ofHom
      ((algebraMap O (LaurentSeries k)).comp (PowerSeries.map (algebraMap k k)))) = _
    rw [hm, RingHom.comp_id]
  rw [hb] at he
  apply IsDiscreteValuationRing.not_a_field O
  refine (congrArg PrimeSpectrum.asIdeal he).symm.trans ?_
  let z : PrimeSpectrum (LaurentSeries k) := x
  change Ideal.comap (algebraMap O (LaurentSeries k)) z.asIdeal = ⊥
  rw [Ideal.eq_bot_of_prime z.asIdeal, ← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O (LaurentSeries k))]

/-- The other leg of the overlap, landing in the complement of the mark. -/
def toComplement : d.overlap ⟶ Over.mk (D.complement v).ι := by
  have hr : Set.range d.overlap.hom ⊆ Set.range (D.complement v).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact fun he => d.off_support x ((show d.overlap.hom x = v.val from he).symm ▸ v.property)
  exact Over.homMk (IsOpenImmersion.lift _ _ hr) (IsOpenImmersion.lift_fac _ _ _)

abbrev model (H : CommGroupScheme X.left) := (GroupScheme.baseChange d.p).obj H.toGrp

abbrev loops (H : CommGroupScheme X.left) :=
  (loop (k := CommRingCat.of k) (d.model H)).obj A

/-- Interpret a geometric loop of a pulled back group as a transition on
the overlap. -/
def loopPoint (H : CommGroupScheme X.left) : d.loops H ≃* (d.overlap ⟶ H.X) :=
  baseChangePointsEquiv d.p H.toGrp (puncturedSpec A)

omit [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] in
theorem loopPoint_section (a : rationalPoints (d.model K)) :
    d.loopPoint K (sectionLoop (d.model K) a) =
      d.toDisc ≫ baseChangeBasePointsEquiv d.p K.toGrp a := by
  apply Over.OverMorphism.ext
  change ((puncture A ≫ (discOverId (K := k)).hom ≫ a).left ≫ pullback.fst K.X.hom d.p) =
    (puncturedSpec A).hom ≫ (baseChangeBasePointsEquiv d.p K.toGrp a).left
  rw [Over.comp_left, Over.comp_left, baseChangeBasePointsEquiv_left]
  change ((puncture A).left ≫ 𝟙 _ ≫ a.left) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  exact congrArg (· ≫ a.left ≫ pullback.fst K.X.hom d.p)
    (show (puncture A).left = (puncturedSpec A).hom by
      have he := Over.w (puncture A ≫ (discOverId (K := k)).hom)
      change ((puncture A).left ≫ 𝟙 _) ≫ 𝟙 _ = _ at he
      simpa only [Category.comp_id] using he)

abbrev map (i : J ⟶ K) : d.model J ⟶ d.model K :=
  (GroupScheme.baseChange d.p).map (CommGroupScheme.groupHom i)

omit [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] in
theorem loopPoint_target (i : J ⟶ K) (x : d.loops J) :
    d.loopPoint K (targetLoop (d.map i) x) =
      d.loopPoint J x ≫ (CommGroupScheme.groupHom i).hom.hom :=
  Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj d.p) x
    (CommGroupScheme.groupHom i).hom.hom

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom] [Smooth K.X.hom] [IsAffineHom K.X.hom]

local instance smoothModel : Smooth (d.model K).X.hom :=
  inferInstanceAs (Smooth (pullback.snd K.X.hom d.p))

local instance affineModel : IsAffineHom (d.model K).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd K.X.hom d.p))

omit [IsAffineHom K.X.hom] in
theorem loops_bijective (h : NeutralInclusion i) :
    Function.Bijective (targetLoop (d.map i)) := by
  constructor
  · intro x y he
    have hj : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left :=
      h.neutral.isOpenImmersion
    have : Mono (CommGroupScheme.groupHom i).hom.hom := Over.mono_of_mono_left _
    apply (d.loopPoint J).injective
    apply (cancel_mono (CommGroupScheme.groupHom i).hom.hom).mp
    rw [← d.loopPoint_target, ← d.loopPoint_target, he]
  · intro y
    obtain ⟨g, hg, _⟩ := D.lift_off_support h d.off_support (d.loopPoint K y)
    obtain ⟨x, rfl⟩ := (d.loopPoint J).surjective g
    refine ⟨x, (d.loopPoint K).injective ?_⟩
    rw [d.loopPoint_target, hg]

omit [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
  [IsAlgClosed k] [LocallyOfFiniteType X.hom] in
theorem reduction_surjective :
    Function.Surjective (reductionComponent k (d.model K)) := by
  have : HenselianLocalRing O := by
    have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    constructor
    intro f hf x hx hu
    exact HenselianRing.is_henselian f hf x hx (hu.map _)
  have hs : Function.Surjective (algebraMap O k) := fun x =>
    ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  exact (rationalComponentProjection_surjective _).comp
    (baseChangeSectionHom_surjective_of_henselian (d.model K) hs)

variable [IrreducibleSpace X.left] [NoetherianSpace X.left]

/-- A neutral loop over the disc whose image is the restriction of a
section gives a global modification representing the boundary of the
component of its reduction. -/
theorem modification (h : NeutralInclusion i) (a : rationalPoints (d.model K))
    (x : d.loops J) (hx : targetLoop (d.map i) x = sectionLoop (d.model K) a) :
    ∃ P : FppfTorsor J.toGrp,
      FppfTorsor.IsModification d.toComplement d.toDisc (d.loopPoint J x) P ∧
      picardClass X J P = D.localBoundary h v
        (Additive.ofMul (D.reductionLabel v d.p d.special h (reductionComponent k (d.model K) a))) := by
  have hu (y : (Over.mk (D.complement v).ι).left) : (D.complement v).ι y ≠ v.val :=
    y.property
  obtain ⟨g, ⟨hg, P, hP, e⟩, _⟩ := D.exists_reduction_modification v d.p d.special h
    d.toComplement d.toDisc hu d.support_preimage a
  have hj : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := h.neutral.isOpenImmersion
  have he : d.loopPoint J x = g := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (CommGroupScheme.groupHom i).hom.hom.left).mp
    rw [← Over.comp_left, ← Over.comp_left, hg, ← d.loopPoint_target, hx, d.loopPoint_section]
  rw [he]
  exact ⟨P, hP, e⟩

/-- Every exceptional label comes from an integral section, and the loop
lifting this section on the puncture gives a representative of its boundary. -/
theorem realize (h : NeutralInclusion i) (c : D.C v) :
    ∃ (a : rationalPoints (d.model K)) (x : d.loops J) (P : FppfTorsor J.toGrp),
      D.reductionLabel v d.p d.special h (reductionComponent k (d.model K) a) = c ∧
      targetLoop (d.map i) x = sectionLoop (d.model K) a ∧
      FppfTorsor.IsModification d.toComplement d.toDisc (d.loopPoint J x) P ∧
      picardClass X J P = D.localBoundary h v (Additive.ofMul c) := by
  obtain ⟨a, rfl⟩ := ((D.reductionLabel v d.p d.special h).surjective.comp
    d.reduction_surjective) c
  obtain ⟨x, hx⟩ := (d.loops_bijective h).2 (sectionLoop (d.model K) a)
  obtain ⟨P, hP, he⟩ := d.modification h a x hx
  exact ⟨a, x, P, rfl, hx, hP, he⟩

end Disc
end Langlands.Ngo.Hitchin.NeutralKernel.Support
