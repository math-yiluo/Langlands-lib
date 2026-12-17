import Langlands.Ngo.Hitchin.CameralComparison
import Langlands.Ngo.Hitchin.CameralReducedProof
import Langlands.GroupScheme.GenericTorsorDescentProof
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import Langlands.AlgebraicGeometry.FiberwiseFlatness
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Etale
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.EtaleNeighborhoodOneStep
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality

/-! # Comparison of the two descriptions of cameral normalizations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin
namespace CameralComparison

section Geometry

variable {X Y Z S D : Scheme.{u}}

private theorem flat_to_curve {K : Type u} [Field K] (x : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 1 x] [IsIntegral X] [IsNormal Z]
    (g : Z ⟶ X) (hg : Set.MapsTo g (genericPoints Z) (genericPoints X)) : Flat g := by
  refine Flat.of_stalkMap g fun z => ?_
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  let η := genericPoints.ofComponent C
  have hη : η.val ⤳ z := (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have he : g η.val = genericPoint X :=
    ((GenericPointAvoidance.mem_genericPoints_iff.mp (hg η.property)) _ (genericPoint_specializes _)).symm
  have hinj : Function.Injective (g.stalkMap z) := by
    have hF : IsField (X.presheaf.stalk (g η.val)) := by
      rw [he]; exact Field.toIsField X.functionField
    have hj : Function.Injective (X.presheaf.stalkSpecializes (hη.map g.continuous) ≫
        g.stalkMap η.val) := by
      let := hF.toField
      exact (RingHom.injective (g.stalkMap η.val).hom).comp (Scheme.injective_stalkSpecializes _)
    rw [Scheme.Hom.stalkSpecializes_stalkMap g _ _ hη] at hj
    exact fun a b hab => hj (by rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hab])
  have := Scheme.valuationRing_stalk x (g z)
  let := (g.stalkMap z).hom.toAlgebra
  change Module.Flat (X.presheaf.stalk (g z)) (Z.presheaf.stalk z)
  have : FaithfulSMul (X.presheaf.stalk (g z)) (Z.presheaf.stalk z) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)

private theorem bc_square (x : X ⟶ S) (q : Y ⟶ X) (t : D ⟶ S) :
    IsPullback (normalizationBaseChange x q t) (pullback.fst (q ≫ x) t) (pullback.fst x t) q := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback x t).flip
  · rw [show normalizationBaseChange x q t ≫ pullback.snd x t = pullback.snd (q ≫ x) t by
      simp [normalizationBaseChange]]
    exact (IsPullback.of_hasPullback _ _).flip
  · simp [normalizationBaseChange]

private theorem restrict_square {a : D ⟶ Y} {b : Z ⟶ X} {q : Y ⟶ X} {f : D ⟶ Z}
    (h : IsPullback f a b q) (U : X.Opens) :
    ∃ e, IsPullback (f ∣_ b ⁻¹ᵁ U) e (b ∣_ U) (q ∣_ U) := by
  have sq := (isPullback_morphismRestrict f (b ⁻¹ᵁ U)).flip.paste_horiz h.flip
  rw [← morphismRestrict_ι] at sq
  exact ⟨_, (sq.of_right' (isPullback_morphismRestrict q U).flip).flip⟩

private theorem cover_fibers (x : X ⟶ S) (q : Y ⟶ X)
    [SmoothOfRelativeDimension 1 x] [GeometricallyIntegral x] [IsFinite q] [Flat q]
    [Surjective q] (U : X.Opens) [Etale (q ∣_ U)]
    (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X))) (s : S) :
    IsReduced ((q ≫ x).fiber s) ∧ topologicalKrullDim ((q ≫ x).fiber s) = 1 := by
  let g : (q ≫ x).fiber s ⟶ x.fiber s := normalizationBaseChange x q (S.fromSpecResidueField s)
  have h : IsPullback g ((q ≫ x).fiberι s) (x.fiberι s) q := bc_square x q _
  have : IsFinite g := MorphismProperty.of_isPullback h.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback h.flip inferInstance
  constructor
  · have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
    have : IsLocallyNoetherian (x.fiber s) := by
      unfold Scheme.Hom.fiber
      infer_instance
    let V := x.fiberι s ⁻¹ᵁ U
    obtain ⟨_, he⟩ := restrict_square h U
    have : Etale (g ∣_ V) := MorphismProperty.of_isPullback he.flip inferInstance
    have : IsDominant V.ι := by rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]; exact hd s
    have : IsSchemeTheoreticallyDominant V.ι := .of_isDominant _
    have hpb := isPullback_morphismRestrict g V
    have : IsSchemeTheoreticallyDominant (g ⁻¹ᵁ V).ι := .of_isPullback hpb
    have : QuasiCompact (g ⁻¹ᵁ V).ι := MorphismProperty.of_isPullback hpb inferInstance
    have : IsReduced (g ⁻¹ᵁ V).toScheme :=
      SmoothReducedBase.isReduced_of_smooth_of_isReduced (g ∣_ V)
    exact IsSchemeTheoreticallyDominant.isReduced (g ⁻¹ᵁ V).ι
  · have hi := (GeometricallyIntegral.iff_geometricallyIntegral_fiber x).mp (inferInstance : GeometricallyIntegral x)
    have he := topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension 1 x hi s
    rw [← show topologicalKrullDim (x.fiber s) = 1 by simpa using he]
    exact le_antisymm (topologicalKrullDim_le_of_isIntegralHom g)
      (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
        g g.continuous g.surjective (.inr (Flat.generalizingMap g)))

private theorem flat_projection (x : X ⟶ S) (q : Y ⟶ X) (ξ : Z ⟶ Y)
    [SmoothOfRelativeDimension 1 x] [GeometricallyIntegral x] [Flat q]
    (hy : IsReducedCurveFamily (q ≫ x)) (hξ : IsSimultaneousNormalization (q ≫ x) ξ) :
    Flat (ξ ≫ q) := by
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : Smooth (ξ ≫ q ≫ x) := hξ.2.2.2.1
  let f : Over.mk (ξ ≫ q ≫ x) ⟶ Over.mk x := Over.homMk (ξ ≫ q) (Category.assoc _ _ _)
  refine fiberwiseFlatness S _ _ f (inferInstanceAs (Flat (ξ ≫ q ≫ x)))
    (inferInstanceAs (LocallyOfFinitePresentation (ξ ≫ q ≫ x)))
    (inferInstanceAs (LocallyOfFiniteType x)) fun s => ?_
  let t : Spec (CommRingCat.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  let a := normalizationBaseChange (q ≫ x) ξ t
  let b := normalizationBaseChange x q t
  have hb : Flat b := MorphismProperty.of_isPullback (bc_square x q t).flip inferInstance
  have ha : IsBirational a := (simultaneousNormalizationFibers _ _ _ _ _ hy hξ).2.1 _ t |>.2.1
  have he : ((Over.pullback t).map f).left = a ≫ b := by
    apply pullback.hom_ext <;> simp [f, a, b, normalizationBaseChange]
  rw [he]
  have : IsNormal (pullback (ξ ≫ q ≫ x) t) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd (ξ ≫ q ≫ x) t))
  have : IsIntegral (pullback x t) := inferInstanceAs (IsIntegral (x.fiber s))
  exact flat_to_curve (pullback.snd x t) (a ≫ b) (fun _ hz => b.mem_genericPoints_of_flat (ha.bijOn.mapsTo hz))

open SchemeFiberGeometry in
private theorem dense_restrict (x : X ⟶ S) (U : X.Opens)
    (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X))) (V : S.Opens) (s : V.toScheme) :
    Dense ((x ∣_ V).fiberι s ⁻¹' ((x ⁻¹ᵁ V).ι ⁻¹' (U : Set X))) := by
  let h := (isPullback_morphismRestrict x V).flip
  have : IsIso (fiberBaseChangeMap h s) := (fiberBaseChangeSquare h s).isIso_fst_of_isIso
  have he : fiberBaseChangeMap h s ≫ x.fiberι (V.ι s) = (x ∣_ V).fiberι s ≫ (x ⁻¹ᵁ V).ι :=
    pullback.lift_fst _ _ _
  refine ((hd (V.ι s)).preimage (fiberBaseChangeMap h s).isOpenMap).mono ?_
  intro p hp
  change x.fiberι (V.ι s) (fiberBaseChangeMap h s p) ∈ U at hp
  rw [← Scheme.Hom.comp_apply, he] at hp
  exact hp

private theorem normalization_restrict (y : Y ⟶ S) (ξ : Z ⟶ Y)
    (h : IsSimultaneousNormalization y ξ) (V : S.Opens) :
    IsSimultaneousNormalization (y ∣_ V) (ξ ∣_ y ⁻¹ᵁ V) := by
  obtain ⟨hp, hb, hf, hs, U, hi, hd⟩ := h
  refine ⟨inferInstance, hb.morphismRestrict _, ?_, ?_, (y ⁻¹ᵁ V).ι ⁻¹ᵁ U, ?_, dense_restrict y U hd V⟩
  · rw [← morphismRestrict_comp]; exact IsZariskiLocalAtTarget.restrict hf V
  · rw [← morphismRestrict_comp]; exact MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip hs
  · obtain ⟨e, he⟩ := restrict_square (isPullback_morphismRestrict ξ (y ⁻¹ᵁ V)) U
    exact he.isIso_fst_of_isIso

set_option backward.isDefEq.respectTransparency.types false in
private theorem finite_flat_projection (x : X ⟶ S) (q : Y ⟶ X) (ξ : Z ⟶ Y)
    [SmoothOfRelativeDimension 1 x] [GeometricallyIntegral x] [IsFinite q] [Flat q]
    [Surjective q] (hp : StacksIsProjective x) (U : X.Opens) [Etale (q ∣_ U)]
    (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X)))
    (hξ : IsSimultaneousNormalization (q ≫ x) ξ) : IsFinite (ξ ≫ q) ∧ Flat (ξ ≫ q) := by
  have aux (V : S.Opens) (hV : IsAffineOpen V) : IsFinite ((ξ ≫ q) ∣_ x ⁻¹ᵁ V) ∧
      Flat ((ξ ≫ q) ∣_ x ⁻¹ᵁ V) := by
    have : IsAffine V := hV
    let p := x ∣_ V
    let r := q ∣_ x ⁻¹ᵁ V
    let f := ξ ∣_ (q ≫ x) ⁻¹ᵁ V
    have hr := isPullback_morphismRestrict q (x ⁻¹ᵁ V)
    have hx := isPullback_morphismRestrict x V
    have : SmoothOfRelativeDimension 1 p := MorphismProperty.of_isPullback hx.flip inferInstance
    have : GeometricallyIntegral p := MorphismProperty.of_isPullback hx.flip inferInstance
    have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
    have : IsFinite r := MorphismProperty.of_isPullback hr.flip inferInstance
    have : Flat r := MorphismProperty.of_isPullback hr.flip inferInstance
    have : Surjective r := MorphismProperty.of_isPullback hr.flip inferInstance
    obtain ⟨_, he⟩ := restrict_square hr U
    have : Etale (r ∣_ (x ⁻¹ᵁ V).ι ⁻¹ᵁ U) := MorphismProperty.of_isPullback he.flip inferInstance
    have hy : IsReducedCurveFamily (r ≫ p) :=
      ⟨(Stacks.FiniteMorphismProjective.isProjective_of_isFinite r).comp
        (.of_isPullback hx hp), inferInstance,
        cover_fibers p r ((x ⁻¹ᵁ V).ι ⁻¹ᵁ U) (dense_restrict x U hd V)⟩
    have hf : IsSimultaneousNormalization (r ≫ p) f := by
      have h := normalization_restrict _ _ hξ V
      rw [morphismRestrict_comp] at h
      exact h
    have hfin : IsFinite f := (simultaneousNormalizationFibers _ _ _ _ _ hy hf).1
    rw [morphismRestrict_comp]
    exact ⟨MorphismProperty.comp_mem (@IsFinite) f r hfin (by assumption), flat_projection p r f hy hf⟩
  constructor
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite)
    intro z
    obtain ⟨V, hV, hz, -⟩ := exists_isAffineOpen_mem_and_subset (show x z ∈ (⊤ : S.Opens) from trivial)
    exact ⟨x ⁻¹ᵁ V, hz, (aux V hV).1⟩
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Flat)
    intro z
    obtain ⟨V, hV, hz, -⟩ := exists_isAffineOpen_mem_and_subset (show x z ∈ (⊤ : S.Opens) from trivial)
    exact ⟨x ⁻¹ᵁ V, hz, (aux V hV).2⟩

private theorem dense_open (x : X ⟶ S) [GeometricallyIntegral x] (U : X.Opens)
    (h : Surjective (U.ι ≫ x)) (s : S) : Dense (x.fiberι s ⁻¹' (U : Set X)) := by
  obtain ⟨p, hp⟩ := (U.ι ≫ x).surjective s
  have hr : U.ι p ∈ Set.range (x.fiberι s) := by rw [x.range_fiberι]; exact hp
  obtain ⟨y, hy⟩ := hr
  exact (U.isOpen.preimage (x.fiberι s).continuous).dense ⟨y, by rw [Set.mem_preimage, hy]; exact p.2⟩

private theorem mem_open (x : X ⟶ S) [LocallyOfFiniteType x] (U : X.Opens)
    (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X))) (s : S)
    {p : x.fiber s} (hp : p ∈ genericPoints (x.fiber s)) : x.fiberι s p ∈ U := by
  have : IsLocallyNoetherian (x.fiber s) := by unfold Scheme.Hom.fiber; infer_instance
  exact scheme_genericPoints_mem_dense_open _ (U.isOpen.preimage (x.fiberι s).continuous) (hd s) hp

private theorem dense_preimage (x : X ⟶ S) [LocallyOfFiniteType x] (q : Y ⟶ X) [Flat q]
    (U : X.Opens) (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X))) (s : S) :
    Dense ((q ≫ x).fiberι s ⁻¹' ((q ⁻¹ᵁ U) : Set Y)) := by
  let g : (q ≫ x).fiber s ⟶ x.fiber s := normalizationBaseChange x q (S.fromSpecResidueField s)
  have h : IsPullback g ((q ≫ x).fiberι s) (x.fiberι s) q := bc_square x q _
  have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
  apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro p hp
  have hm := mem_open x U hd s (g.mem_genericPoints_of_flat hp)
  rw [← Scheme.Hom.comp_apply, h.w] at hm
  exact hm

private theorem shrink (x : X ⟶ S) [LocallyOfFiniteType x] [GeometricallyIntegral x]
    (q : Y ⟶ X) [IsFinite q] (U : X.Opens) (V : Y.Opens)
    (hu : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X)))
    (hv : ∀ s : S, Dense ((q ≫ x).fiberι s ⁻¹' (V : Set Y))) :
    ∃ O : X.Opens, Surjective (O.ι ≫ x) ∧ O ≤ U ∧ q ⁻¹ᵁ O ≤ V := by
  let O : X.Opens := ⟨(q '' (V : Set Y)ᶜ)ᶜ, (q.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U ⊓ O, ⟨fun s => ?_⟩, inf_le_left, ?_⟩
  · let η := genericPoint (x.fiber s)
    have hg : η ∈ genericPoints (x.fiber s) := by
      exact GenericPointAvoidance.mem_genericPoints_iff.mpr fun p h =>
        (h.antisymm (genericPoint_specializes p)).eq
    refine ⟨⟨x.fiberι s η, mem_open x U hu s hg, ?_⟩, (x.fiberHomeo s η).2⟩
    rintro ⟨y, hy, he⟩
    have hr : y ∈ Set.range ((q ≫ x).fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      change x (q y) = s
      rw [he]; exact (x.fiberHomeo s η).2
    obtain ⟨p, rfl⟩ := hr
    let g : (q ≫ x).fiber s ⟶ x.fiber s := normalizationBaseChange x q (S.fromSpecResidueField s)
    have h : IsPullback g ((q ≫ x).fiberι s) (x.fiberι s) q := bc_square x q _
    have : IsFinite g := MorphismProperty.of_isPullback h.flip inferInstance
    have hη : g p = η := (x.fiberι s).isEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, h.w]; exact he)
    exact hy (mem_open _ V hv s (GenericPointAvoidance.mem_genericPoints_of_isDiscrete_fibre
      g.continuous g.isDiscrete_preimage_singleton (hη.symm ▸ hg)))
  · intro y hy
    by_contra hn
    exact hy.2 ⟨y, hn, rfl⟩

end Geometry

section Torsors

variable {X : Scheme.{u}} {W : GroupScheme X} {P Q : Over X}
    {σ : SchemeAction W P} {τ : SchemeAction W Q} {f : P ⟶ Q} {U : X.Opens}

private theorem torsor_of_iso (hf : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ P),
    σ.act w z ≫ f = τ.act w (z ≫ f)) (ht : τ.IsTorsorOn U)
    (V : Q.left.Opens) [IsIso (f.left ∣_ V)] (hv : Q.hom ⁻¹ᵁ U ≤ V) : σ.IsTorsorOn U := by
  constructor
  · intro x hx
    obtain ⟨y, rfl⟩ := ht.1 hx
    obtain ⟨z, hz⟩ := (f.left ∣_ V).surjective ⟨y, hv hx⟩
    refine ⟨(f.left ⁻¹ᵁ V).ι z, ?_⟩
    rw [← Over.w f, ← Scheme.Hom.comp_apply, ← morphismRestrict_ι_assoc, Scheme.Hom.comp_apply, hz]
    rfl
  · intro R hR z z'
    have hi : Function.Injective (fun p : R ⟶ P => p ≫ f) := by
      intro a b hab
      have hr : Set.range (a.left ≫ f.left) ⊆ Set.range V.ι := by
        rw [V.range_ι]
        rintro _ ⟨p, rfl⟩
        apply hv
        change Q.hom ((a.left ≫ f.left) p) ∈ U
        rw [← Scheme.Hom.comp_apply, Category.assoc, Over.w, Over.w]
        exact hR (Set.mem_range_self _)
      let e := IsOpenImmersion.lift V.ι _ hr
      have he : e ≫ V.ι = a.left ≫ f.left := IsOpenImmersion.lift_fac ..
      have he' : e ≫ V.ι = b.left ≫ f.left := he.trans (congrArg (fun t => t.left) hab)
      let s := isPullback_morphismRestrict f.left V
      exact Over.OverMorphism.ext ((s.lift_snd _ _ he).symm.trans (by
        rw [show s.lift e a.left he = s.lift e b.left he' from
          (cancel_mono _).mp ((s.lift_fst _ _ he).trans (s.lift_fst _ _ he').symm)]
        exact s.lift_snd _ _ he'))
    obtain ⟨w, hw, huniq⟩ := ht.2 R hR (z ≫ f) (z' ≫ f)
    exact ⟨w, hi ((hf R w z).trans hw), fun v h => huniq v ((hf R v z).symm.trans (by rw [h]))⟩

private theorem unique_lift (hf : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ P),
    σ.act w z ≫ f = τ.act w (z ≫ f)) (hs : σ.IsTorsorOn U) (ht : τ.IsTorsorOn U)
    (R : Over X) (hR : Set.range R.hom ⊆ (U : Set X)) (a : R ⟶ P) (b : R ⟶ Q) :
    ∃! z : R ⟶ P, z ≫ f = b := by
  obtain ⟨w, hw, hu⟩ := ht.2 R hR (a ≫ f) b
  refine ⟨σ.act w a, (hf R w a).trans hw, ?_⟩
  intro z hz
  obtain ⟨v, rfl, -⟩ := hs.2 R hR a z
  rw [hu v ((hf R v a).symm.trans hz)]

private theorem iso_of_torsors [IsFinite P.hom] [Flat P.hom] [Surjective P.hom]
    (hf : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ P), σ.act w z ≫ f = τ.act w (z ≫ f))
    (hs : σ.IsTorsorOn U) (ht : τ.IsTorsorOn U) : IsIso (f.left ∣_ Q.hom ⁻¹ᵁ U) := by
  let V := Q.hom ⁻¹ᵁ U
  let g := pullback.snd P.hom (V.ι ≫ Q.hom)
  let A := Over.mk (g ≫ V.ι ≫ Q.hom)
  let a : A ⟶ P := Over.homMk (pullback.fst _ _) pullback.condition
  let b : A ⟶ Q := Over.homMk (g ≫ V.ι) (Category.assoc _ _ _)
  have hA : Set.range A.hom ⊆ (U : Set X) := by
    rintro _ ⟨p, rfl⟩
    exact (g p).2
  obtain ⟨c, hc, -⟩ := unique_lift hf hs ht A hA a b
  have h : IsPullback (𝟙 A.left) c.left (g ≫ V.ι) f.left := by
    refine .mk' (by rw [Category.id_comp]; exact congrArg (fun k => k.left) hc.symm)
      (fun _ _ _ e _ => (cancel_mono (𝟙 _)).mp e) ?_
    intro R i j hij
    let B := Over.mk (i ≫ A.hom)
    let k : B ⟶ A := Over.homMk i (by rfl)
    let d : B ⟶ P := Over.homMk j (by
      rw [← Over.w f, ← Category.assoc, ← hij, Category.assoc, Category.assoc]; rfl)
    have hB : Set.range B.hom ⊆ (U : Set X) := by
      rintro _ ⟨p, rfl⟩
      exact hA (Set.mem_range_self (i p))
    have e : k ≫ c = d := (unique_lift hf hs ht B hB (k ≫ a) (k ≫ b)).unique
      (by rw [Category.assoc, hc]) (Over.OverMorphism.ext hij.symm)
    exact ⟨i, Category.comp_id _, congrArg (fun t => t.left) e⟩
  have sq := h.of_bot' (isPullback_morphismRestrict f.left V)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq
    ⟨⟨inferInstanceAs (Surjective g), inferInstanceAs (Flat g)⟩, inferInstanceAs (QuasiCompact g)⟩
    (show IsIso (𝟙 A.left) from inferInstance)

private theorem torsor_mono {O : X.Opens} (h : σ.IsTorsorOn U) (ho : O ≤ U) :
    σ.IsTorsorOn O := ⟨fun _ hx => h.1 (ho hx), fun R hr => h.2 R (fun _ hx => ho (hr hx))⟩

private theorem normalization_of_torsors {S : Scheme.{u}} (x : X ⟶ S) [IsProper x]
    [IsFinite P.hom] [Flat P.hom] [Surjective P.hom] [IsFinite Q.hom] [Flat Q.hom]
    (hf : ∀ (R : Over X) (w : R ⟶ W.X) (z : R ⟶ P), σ.act w z ≫ f = τ.act w (z ≫ f))
    (hs : σ.IsTorsorOn U) (ht : τ.IsTorsorOn U)
    (hd : ∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X)))
    (hp : IsProper (P.hom ≫ x)) (hm : Smooth (P.hom ≫ x)) :
    IsSimultaneousNormalization (Q.hom ≫ x) f.left := by
  have : IsFinite (f.left ≫ Q.hom) := by rw [Over.w]; infer_instance
  have : IsFinite f.left := IsFinite.of_comp _ Q.hom
  have hi := iso_of_torsors hf hs ht
  refine ⟨inferInstance, ?_, by rwa [Over.w_assoc], by rwa [Over.w_assoc],
    Q.hom ⁻¹ᵁ U, hi, dense_preimage x Q.hom U hd⟩
  apply isBirational_of_isIso_morphismRestrict f.left _ hi
  · intro p h
    change Q.hom (f.left p) ∈ U
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact mem_of_generic_of_dense_fibers x U hd _ (P.hom.mem_genericPoints_of_flat h)
  · exact fun p h => mem_of_generic_of_dense_fibers x U hd _ (Q.hom.mem_genericPoints_of_flat h)

end Torsors

section Cameral

variable {B : Scheme.{u}} (X : Over B) {T C : Over X.left} (π : T ⟶ C)
    (rs : C.left.Opens) {W : GroupScheme X.left} (ρ : SchemeAction W T)
    {S : Over B} {Z : Over (family X S).left}
    (σ : SchemeAction ((baseChange (family X S).hom).obj W) Z)
    (γ : (Over.map (family X S).hom).obj Z ⟶ T) (hπ : ρ.IsInvariant π)

open SchemeAction.InvariantPullback

open scoped CategoryTheory.MonObj in
private theorem cameral_torsor [Surjective π.left]
    (ht : SimplyTransitiveOver X rs π ρ) (a : Parameter X C S) :
    (cameralAction X a ρ π hπ).IsTorsorOn (regularOpen X rs a) := by
  have : Surjective (cameralCover X π a).hom :=
    MorphismProperty.of_isPullback (cameral_isPullback X π a) inferInstance
  refine ⟨fun p _ => (cameralCover X π a).hom.surjective p, ?_⟩
  intro R hR z z'
  have eq (b : R ⟶ cameralCover X π a) : (project π a b).left ≫ π.left = R.hom ≫ a.left := by
    change (b.left ≫ cameralLift X π a) ≫ π.left = _
    rw [Category.assoc, (cameral_isPullback X π a).w, Over.w_assoc]
  have he : project π a z ≫ π = project π a z' ≫ π :=
    Over.OverMorphism.ext ((eq z).trans (eq z').symm)
  have hr : Set.range ((project π a z).left ≫ π.left) ⊆ (rs : Set C.left) := by
    rw [eq]
    rintro _ ⟨p, rfl⟩
    exact hR (Set.mem_range_self p)
  obtain ⟨w, hw, hu⟩ := ht _ _ _ he hr
  let e := baseChangePointsEquiv (family X S).hom W R
  refine ⟨e.symm w, project_injective π a ?_, ?_⟩
  · refine (ρ.invariantPullback_act π a hπ (e.symm w) z).trans ?_
    change ρ.act (e (e.symm w)) _ = _
    rw [e.apply_symm_apply]
    exact hw
  · intro v hv
    have heq := (ρ.invariantPullback_act π a hπ v z).symm.trans (congrArg (project π a) hv)
    exact e.injective ((hu _ heq).trans (e.apply_symm_apply w).symm)

private theorem equivariant_iff (a : Parameter X C S) (f : Z ⟶ cameralCover X π a)
    (hf : f.left ≫ cameralLift X π a = γ.left) :
    (∀ (R : Over (family X S).left) (w : R ⟶ ((baseChange (family X S).hom).obj W).X)
      (z : R ⟶ Z), σ.act w z ≫ f = (cameralAction X a ρ π hπ).act w (z ≫ f)) ↔
    ∀ (R : Over (family X S).left) (w : R ⟶ ((baseChange (family X S).hom).obj W).X)
      (z : R ⟶ Z), (Over.map (family X S).hom).map (σ.act w z) ≫ γ =
        ρ.act (baseChangePointsEquiv (family X S).hom W R w)
          ((Over.map (family X S).hom).map z ≫ γ) := by
  have eq {R : Over (family X S).left} (z : R ⟶ Z) :
      project π a (z ≫ f) = (Over.map (family X S).hom).map z ≫ γ := by
    apply Over.OverMorphism.ext
    change (z.left ≫ f.left) ≫ cameralLift X π a = z.left ≫ γ.left
    rw [Category.assoc, hf]
  refine forall_congr' fun R => forall_congr' fun w => forall_congr' fun z => ?_
  rw [← eq (σ.act w z), ← eq z]
  have h := ρ.invariantPullback_act π a hπ w (z ≫ f)
  exact ⟨fun e => (congrArg (project π a) e).trans h,
    fun e => project_injective π a (e.trans h.symm)⟩

private theorem characteristic (a : Parameter X C S) (f : Z ⟶ cameralCover X π a)
    (hf : f.left ≫ cameralLift X π a = γ.left) : Z.hom ≫ a.left = γ.left ≫ π.left := by
  rw [← hf, Category.assoc, (cameral_isPullback X π a).w, Over.w_assoc]

private theorem descend [IsSeparated C.hom] [Smooth X.hom] [GeometricallyIntegral (projection X S)]
    (descent : SchemeAction.GenericTorsorDescentStatement.{u})
    (h : IsAuxiliaryCameralCover X π rs ρ σ γ) (hπ : ρ.IsInvariant π) :
    Surjective Z.hom ∧ ∃ a : Parameter X C S, Z.hom ≫ a.left = γ.left ≫ π.left := by
  obtain ⟨_, _, hfin, hflat, ⟨U, hu, ht⟩, he, _⟩ := h
  let b := (family X S).hom
  let D := (Over.pullback b).obj C
  let d : Z ⟶ D := Over.homMk (pullback.lift (γ.left ≫ π.left) Z.hom
    (by rw [Category.assoc, Over.w]; exact Over.w γ)) (pullback.lift_snd ..)
  have hd : d.left ≫ pullback.fst C.hom b = γ.left ≫ π.left := pullback.lift_fst ..
  have hinv : σ.IsInvariant d := by
    intro R w z
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change ((σ.act w z).left ≫ d.left) ≫ pullback.fst C.hom b =
        (z.left ≫ d.left) ≫ pullback.fst C.hom b
      rw [Category.assoc, hd, Category.assoc, hd, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun t => t.left) ((congrArg (fun t => t ≫ π) (he R w z)).trans (hπ _ _ _))
    · exact (Over.w _).trans (Over.w _).symm
  have : IsSeparated D.hom := inferInstanceAs (IsSeparated (pullback.snd C.hom b))
  obtain ⟨hs, hex⟩ := descent _ _ (projection X S) _ _ σ U ht (dense_open _ _ hu)
  obtain ⟨a, ⟨ha, hz⟩, -⟩ := hex D d hinv
  refine ⟨hs, Over.homMk (a ≫ pullback.fst C.hom b) ?_, ?_⟩
  · change (a ≫ pullback.fst C.hom b) ≫ C.hom = b
    rw [Category.assoc, pullback.condition, ← Category.assoc, show a ≫ pullback.snd C.hom b = 𝟙 _ from ha,
      Category.id_comp]
  · change Z.hom ≫ a ≫ pullback.fst C.hom b = _
    rw [← Category.assoc, hz, hd]

private theorem regular_dense [Smooth X.hom] [GeometricallyIntegral (projection X S)]
    (a : Parameter X C S) (ha : genericallyRegular X rs a = ⊤) :
    ∀ s : S.left, Dense ((projection X S).fiberι s ⁻¹' (regularOpen X rs a : Set (family X S).left)) := by
  apply dense_open
  refine ⟨fun s => ?_⟩
  obtain ⟨p, hp, he⟩ := (mem_genericallyRegular X rs a s).mp (by rw [ha]; trivial)
  exact ⟨⟨p, hp⟩, he⟩

private theorem forward [Smooth X.hom] [SmoothOfRelativeDimension 1 (projection X S)]
    [GeometricallyIntegral (projection X S)] (hp : StacksIsProjective (projection X S))
    [IsFinite π.left] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
    (ht : SimplyTransitiveOver X rs π ρ) (p : CameralFactorization X π S Z)
    (h : IsNormalizingFactorization X π rs ρ σ γ hπ p) : IsAuxiliaryCameralCover X π rs ρ σ γ := by
  obtain ⟨a, f⟩ := p
  obtain ⟨ha, hf, hn, he⟩ := h
  have hd := regular_dense X rs a ha
  have hs : Surjective (cameralCover X π a).hom :=
    MorphismProperty.of_isPullback (cameral_isPullback X π a) inferInstance
  have : Etale ((cameralCover X π a).hom ∣_ regularOpen X rs a) :=
    CameralReducedProof.etale_restrict_pullbackSnd π.left a.left rs
  have hff := finite_flat_projection (projection X S) (cameralCover X π a).hom f.left hp
    (regularOpen X rs a) hd hn
  rw [Over.w] at hff
  obtain ⟨hfin, hflat⟩ := hff
  obtain ⟨_, _, hpr, hsm, V, hi, hv⟩ := hn
  change IsProper (f.left ≫ (cameralCover X π a).hom ≫ projection X S) at hpr
  change Smooth (f.left ≫ (cameralCover X π a).hom ≫ projection X S) at hsm
  rw [Over.w_assoc] at hpr hsm
  refine ⟨hpr, hsm, hfin, hflat, ?_, (equivariant_iff X π ρ σ γ hπ a f hf).mp he, ?_⟩
  · obtain ⟨O, ho, hu, hle⟩ := shrink (projection X S) (cameralCover X π a).hom
      (regularOpen X rs a) V hd hv
    exact ⟨O, ho, torsor_of_iso (f := f) he (torsor_mono (cameral_torsor X π rs ρ hπ ht a) hu) V hle⟩
  · rw [← characteristic X π γ a f hf]
    exact dense_preimage (projection X S) Z.hom (regularOpen X rs a) hd

private theorem inverse [Smooth X.hom] [GeometricallyIntegral (projection X S)]
    [IsProper (projection X S)] [IsSeparated C.hom]
    [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (ht : SimplyTransitiveOver X rs π ρ)
    (descent : SchemeAction.GenericTorsorDescentStatement.{u})
    (h : IsAuxiliaryCameralCover X π rs ρ σ γ) :
    ∃! p, IsNormalizingFactorization X π rs ρ σ γ hπ p := by
  obtain ⟨hs, a, ha⟩ := descend X π rs ρ σ γ descent h hπ
  obtain ⟨hp, hm, hfin, hflat, ⟨U, hu, hσ⟩, he, hd⟩ := h
  have hr : genericallyRegular X rs a = ⊤ := by
    refine top_unique fun s _ => (mem_genericallyRegular X rs a s).mpr ?_
    obtain ⟨z, hz⟩ := (Z.hom ≫ projection X S).surjective s
    have hz' : z ∈ Set.range ((Z.hom ≫ projection X S).fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      exact hz
    obtain ⟨q, -⟩ := hz'
    have : Nonempty ((Z.hom ≫ projection X S).fiber s) := ⟨q⟩
    obtain ⟨p, hreg⟩ := (hd s).nonempty
    rw [← ha] at hreg
    exact ⟨Z.hom ((Z.hom ≫ projection X S).fiberι s p), hreg,
      ((Z.hom ≫ projection X S).fiberHomeo s p).2⟩
  let f : Z ⟶ cameralCover X π a := Over.homMk (pullback.lift γ.left Z.hom ha.symm)
    (pullback.lift_snd ..)
  have hf : f.left ≫ cameralLift X π a = γ.left := pullback.lift_fst ..
  have heq := (equivariant_iff X π ρ σ γ hπ a f hf).mpr he
  refine ⟨⟨a, f⟩, ⟨hr, hf, ?_, heq⟩, ?_⟩
  · refine normalization_of_torsors (projection X S) (f := f) (U := U ⊓ regularOpen X rs a)
      heq (torsor_mono hσ inf_le_left)
      (torsor_mono (cameral_torsor X π rs ρ hπ ht a) inf_le_right) ?_ hp hm
    intro s
    exact (dense_open _ U hu s).inter_of_isOpen_left (regular_dense X rs a hr s)
      (U.isOpen.preimage ((projection X S).fiberι s).continuous)
  · rintro ⟨a', f'⟩ ⟨-, hf', -, -⟩
    have : Epi Z.hom := Flat.epi_of_flat_of_surjective _
    have hae : a' = a := Over.OverMorphism.ext ((cancel_epi Z.hom).mp
      ((characteristic X π γ a' f' hf').trans ha.symm))
    subst a'
    have hfe : f' = f := by
      apply Over.OverMorphism.ext
      apply (cameral_isPullback X π a).hom_ext
      · exact Eq.trans hf' hf.symm
      · exact (Over.w f').trans (Over.w f).symm
    rw [hfe]

private theorem naturality {S' : Over B} {Z' : Over (family X S').left} [Epi Z'.hom]
    (γ' : (Over.map (family X S').hom).obj Z' ⟶ T)
    (a : Parameter X C S) (a' : Parameter X C S')
    (f : Z ⟶ cameralCover X π a) (f' : Z' ⟶ cameralCover X π a')
    (hf : f.left ≫ cameralLift X π a = γ.left)
    (hf' : f'.left ≫ cameralLift X π a' = γ'.left)
    (b : family X S' ⟶ family X S) (v : Z'.left ⟶ Z.left)
    (hv : v ≫ γ.left = γ'.left) (hb : v ≫ Z.hom = Z'.hom ≫ b.left) :
    a' = b ≫ a ∧
    ∃! r : (cameralCover X π a').left ⟶ (cameralCover X π a).left,
      r ≫ cameralLift X π a = cameralLift X π a' ∧
      IsPullback r (cameralCover X π a').hom (cameralCover X π a).hom b.left ∧
      f'.left ≫ r = v ≫ f.left := by
  have ha : a'.left = b.left ≫ a.left := by
    apply (cancel_epi Z'.hom).mp
    rw [characteristic X π γ' a' f' hf', ← Category.assoc, ← hb, Category.assoc,
      characteristic X π γ a f hf, ← Category.assoc, hv]
  have h := cameral_isPullback X π a
  have h' := cameral_isPullback X π a'
  obtain ⟨r, hr, hr'⟩ := h.exists_lift (cameralLift X π a') ((cameralCover X π a').hom ≫ b.left)
    (by rw [h'.w, ha, Category.assoc])
  refine ⟨Over.OverMorphism.ext ha, r, ⟨hr, IsPullback.of_right ?_ hr' h, ?_⟩, ?_⟩
  · rw [hr, ← ha]
    exact h'
  · apply h.hom_ext
    · rw [Category.assoc, hr, hf', Category.assoc, hf, hv]
    · rw [Category.assoc, hr', Over.w_assoc, Category.assoc, Over.w, hb]
  · rintro t ⟨ht, hpb, -⟩
    exact h.hom_ext (ht.trans hr.symm) (hpb.w.trans hr'.symm)

end Cameral

private theorem comparison (descent : SchemeAction.GenericTorsorDescentStatement.{u}) :
    CameralComparisonStatement.{u} := by
  intro k _ X _ _ hp T C _ π _ _ _ rs _ W _ _ ρ hπ ht S Z σ γ
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have hi := geometricallyIntegral_of_smooth_geometricallyConnected X.hom
  have dim (R : Over (Spec (CommRingCat.of k))) : SmoothOfRelativeDimension 1 (projection X R) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback R.hom X.hom).flip inferInstance
  have integral (R : Over (Spec (CommRingCat.of k))) : GeometricallyIntegral (projection X R) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback R.hom X.hom).flip hi
  have proj (R : Over (Spec (CommRingCat.of k))) : StacksIsProjective (projection X R) :=
    StacksIsProjective.of_isPullback (IsPullback.of_hasPullback R.hom X.hom) hp
  have := dim S
  have := integral S
  have := (proj S).isProper
  refine ⟨inverse X π rs ρ σ γ hπ ht descent, ?_⟩
  intro p hn
  refine ⟨forward X π rs ρ σ γ hπ (proj S) ht p hn, ?_⟩
  intro S' f Z' σ' γ' p' hn' v hv b hb
  have := dim S'
  have := integral S'
  have haux := forward X π rs ρ σ' γ' hπ (proj S') ht p' hn'
  have : Surjective Z'.hom := (descend X π rs ρ σ' γ' descent haux hπ).1
  have : Flat Z'.hom := haux.2.2.2.1
  have : Epi Z'.hom := Flat.epi_of_flat_of_surjective _
  exact naturality X π γ γ' p.1 p'.1 p.2 p'.2 hn.2.1 hn'.2.1 b v hv hb

end CameralComparison

/-- The two descriptions of simultaneous cameral normalization agree on
test schemes, compatibly with maps preserving the toral projection. -/
theorem cameralComparison : CameralComparisonStatement.{u} :=
  CameralComparison.comparison SchemeAction.genericTorsorDescent

end Langlands.Ngo.Hitchin
