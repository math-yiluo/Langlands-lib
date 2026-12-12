import Langlands.GroupScheme.Cartier.FiniteCartierDualExactnessStatement
import Langlands.GroupScheme.FiniteNormalSubgroupQuotient
import Langlands.GroupScheme.FppfKernelFactorization
import Langlands.AlgebraicGeometry.Morphisms.LocallyOfFinitePresentationSourceDescent
import Langlands.AbelianScheme.TorsionFiniteEtale

/-! # Finite group quotients and affine fppf exactness -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Cartier.FiniteDual
open Langlands.CommGroupScheme
variable {R : CommRingCat.{u}} {G H J : CommGroupScheme (Spec R)}

private theorem mono_of_affine_injective {X Y : Over (Spec R)} (i : X ⟶ Y)
    (hi : ∀ A : CommAlgCat.{u} R, Function.Injective (fun x : affineTest A ⟶ X => x ≫ i)) :
    Mono i := by
  constructor
  intro T x y h
  apply Over.OverMorphism.ext
  apply T.left.affineCover.hom_ext
  intro k
  let U := Over.mk (T.left.affineCover.f k ≫ T.hom)
  let j : U ⟶ T := Over.homMk (T.left.affineCover.f k)
  have : IsAffine U.left := inferInstanceAs (IsAffine (T.left.affineCover.X k))
  obtain ⟨C, _, _, ⟨e⟩⟩ := exists_iso_algSpec U
  have he : j ≫ x = j ≫ y := by
    apply (cancel_epi e.inv).mp
    apply hi (CommAlgCat.of R C)
    simp only [Category.assoc, h]
  exact congrArg (fun a => a.left) he

variable [IsFinite G.X.hom] [IsFinite H.X.hom] [IsFinite J.X.hom]

private theorem finite_left (q : H ⟶ J) : IsFinite q.toMul.hom.hom.left := by
  have : IsFinite (q.toMul.hom.hom.left ≫ J.X.hom) := by rw [Over.w]; infer_instance
  exact IsFinite.of_comp _ J.X.hom

private theorem kernel_of_affine (i : G ⟶ H) (q : H ⟶ J)
    (hk : ∀ (A : CommAlgCat.{u} R) (x : affineTest A ⟶ H.X),
      x ≫ q.toMul.hom.hom = 1 ↔ ∃ y : affineTest A ⟶ G.X, y ≫ i.toMul.hom.hom = x) :
    SubgroupFunctor.range (kernelι q.toMul) = SubgroupFunctor.range i.toMul := by
  have ha (T : Over (Spec R)) [IsAffine T.left] (x : T ⟶ H.X) :
      x ≫ q.toMul.hom.hom = 1 ↔ ∃ y : T ⟶ G.X, y ≫ i.toMul.hom.hom = x := by
    obtain ⟨C, _, _, ⟨e⟩⟩ := exists_iso_algSpec T
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hk (CommAlgCat.of R C) (e.inv ≫ x)).mp (by
        rw [Category.assoc, hx, MonObj.comp_one])
      exact ⟨e.hom ≫ y, by rw [Category.assoc, hy, Iso.hom_inv_id_assoc]⟩
    · rintro ⟨y, rfl⟩
      apply (cancel_epi e.inv).mp
      rw [MonObj.comp_one, ← Category.assoc]
      exact (hk (CommAlgCat.of R C) _).mpr ⟨e.inv ≫ y, Category.assoc ..⟩
  have : IsAffine G.X.left := isAffine_of_isFinite G.toGrp
  have : IsAffine H.X.left := isAffine_of_isFinite H.toGrp
  have : IsClosedImmersion (kernelι q.toMul).hom.hom.left := kernelι_isClosedImmersion _
  have : IsAffine (kernel q.toMul).X.left := isAffine_of_isAffineHom (kernelι q.toMul).hom.hom.left
  ext T x
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨y, hy⟩ := (ha _ (kernelι q.toMul).hom.hom).mp
      ((mem_range_kernelι_iff q.toMul _).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩))
    exact SubgroupFunctor.mem_range.mpr ⟨z ≫ y, by rw [Category.assoc, hy]⟩
  · intro hx
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [mem_range_kernelι_iff, Category.assoc, (ha _ i.toMul.hom.hom).mpr ⟨𝟙 _, Category.id_comp _⟩,
      MonObj.comp_one]

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [LocallyOfFinitePresentation H.X.hom]

/-- A finite map with the prescribed finite locally free kernel is an fppf quotient
if it is schematically dominant on the affine target. -/
theorem quotient_of_injective_appTop (i : G ⟶ H) (q : H ⟶ J) [Mono i.toMul.hom.hom]
    (hk : SubgroupFunctor.range (kernelι q.toMul) = SubgroupFunctor.range i.toMul)
    (hd : Function.Injective q.toMul.hom.hom.left.appTop) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul := by
  have hn : (SubgroupFunctor.range i.toMul).IsNormal := by
    intro T g x _ hx
    rwa [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨Q, p, hQ, hpfin, hp⟩ := exists_affine_quotient_of_finite_flat_normal_subgroup i.toMul hn
  have := hp.1
  have := hp.2.1
  have := hp.2.2.1
  rw [← hk] at hp
  obtain ⟨v, hv, he⟩ := FppfKernelFactorization.exists_mono_factor q.toMul p hp
  have hw : p.hom.hom.left ≫ v.hom.hom.left = q.toMul.hom.hom.left :=
    congrArg (fun f => f.hom.hom.left) he
  have : IsFinite (p.hom.hom.left ≫ v.hom.hom.left) := hw.symm ▸ finite_left q
  have : LocallyOfFinitePresentation (p.hom.hom.left ≫ v.hom.hom.left) := by
    rw [hw]
    have : LocallyOfFinitePresentation (q.toMul.hom.hom.left ≫ J.X.hom) := by
      rw [Over.w]; infer_instance
    exact Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp _ J.X.hom
  have : LocallyOfFinitePresentation v.hom.hom.left :=
    Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_surjective_flat_comp p.hom.hom.left _
  have : UniversallyClosed v.hom.hom.left := UniversallyClosed.of_comp_surjective p.hom.hom.left _
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : IsAffine J.X.left := isAffine_of_isFinite J.toGrp
  have : IsProper v.hom.hom.left := (isProper_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsClosedImmersion v.hom.hom.left :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  have : IsIso v.hom.hom.left := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    intro a b hab
    apply hd
    rw [← hw, Scheme.Hom.comp_appTop]
    exact congrArg (fun c => p.hom.hom.left.appTop c) hab
  refine ⟨?_, ?_, ?_, hk⟩ <;> rw [← hw] <;> infer_instance

omit [IsFinite G.X.hom] [IsFinite H.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [LocallyOfFinitePresentation H.X.hom] in
private theorem injective_appTop_of_lifts (i : G ⟶ H) (q : H ⟶ J)
    (h : AffineFppfShortExact i q) : Function.Injective q.toMul.hom.hom.left.appTop := by
  have : IsAffine J.X.left := isAffine_of_isFinite J.toGrp
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_iso_algSpec J.X
  obtain ⟨B, φ, hφ, _, x, hx⟩ := h.2.2 (CommAlgCat.of R A) e.inv
  let p := (algSpec R).map φ.op
  have hf : Flat p.left ∧ Surjective p.left :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.hom.toRingHom)).mpr hφ
  have := hf.1
  have := hf.2
  have : IsAffine (affineTest B).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have hd := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (p.left ≫ e.inv.left)).mp
    ⟨inferInstance, inferInstance⟩
  intro a b hab
  apply hd.injective
  have hw : p.left ≫ e.inv.left = x.left ≫ q.toMul.hom.hom.left := congrArg (fun k => k.left) hx.symm
  rw [hw, Scheme.Hom.comp_appTop]
  exact congrArg (fun c => x.left.appTop c) hab

/-- The affine fppf conditions give a monomorphism and a represented fppf
quotient with that full kernel. -/
theorem quotient_of_affineExact (i : G ⟶ H) (q : H ⟶ J) (h : AffineFppfShortExact i q) :
    Mono i.toMul.hom.hom ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul := by
  have hi := mono_of_affine_injective i.toMul.hom.hom h.1
  exact ⟨hi, quotient_of_injective_appTop i q (kernel_of_affine i q h.2.1)
    (injective_appTop_of_lifts i q h)⟩

omit [IsFinite G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [LocallyOfFinitePresentation H.X.hom] in
/-- Pulling back a finite fppf quotient to each affine point supplies an
algebra extension and a lift over it. -/
theorem affineExact_of_quotient (i : G ⟶ H) (q : H ⟶ J) [Mono i.toMul.hom.hom]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i.toMul) q.toMul) :
    AffineFppfShortExact i q := by
  refine ⟨fun _ _ _ h => (cancel_mono i.toMul.hom.hom).mp h, ?_, ?_⟩
  · intro A x
    rw [← mem_range_kernelι_iff, hq.2.2.2]
    exact SubgroupFunctor.mem_range
  intro A y
  let r := q.toMul.hom.hom
  let Y := pullback r y
  let f : Y ⟶ affineTest A := pullback.snd r y
  let g : Y ⟶ H.X := pullback.fst r y
  have hf : g ≫ r = f ≫ y := pullback.condition
  have hpb := (IsPullback.of_hasPullback r y).map (Over.forget (Spec R))
  have : IsFinite f.left := MorphismProperty.of_isPullback hpb (finite_left q)
  have : Flat f.left := MorphismProperty.of_isPullback hpb hq.1
  have : Surjective f.left := MorphismProperty.of_isPullback hpb hq.2.1
  have : LocallyOfFinitePresentation f.left := MorphismProperty.of_isPullback hpb hq.2.2.1
  have : IsAffine (affineTest A).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  have : IsAffine Y.left := isAffine_of_isAffineHom f.left
  obtain ⟨C, _, _, ⟨e⟩⟩ := exists_iso_algSpec Y
  let φ : A ⟶ CommAlgCat.of R C := ((algSpec.fullyFaithful (R := R)).preimage (e.inv ≫ f)).unop
  have hφ : (algSpec R).map φ.op = e.inv ≫ f := (algSpec.fullyFaithful (R := R)).map_preimage _
  have hφ' : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) = e.inv.left ≫ f.left :=
    congrArg (fun k => k.left) hφ
  refine ⟨CommAlgCat.of R C, φ,
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ.hom.toRingHom)).mp ⟨?_, ?_⟩,
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom φ.hom.toRingHom)).mp ?_,
    e.inv ≫ g, ?_⟩
  · rw [hφ']; infer_instance
  · rw [hφ']; infer_instance
  · rw [hφ']; infer_instance
  · change (e.inv ≫ g) ≫ r = _
    rw [hφ, Category.assoc, hf, Category.assoc]

end Langlands.GroupScheme.Cartier.FiniteDual
