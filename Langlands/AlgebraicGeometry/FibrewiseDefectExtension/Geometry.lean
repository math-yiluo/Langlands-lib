import Langlands.AlgebraicGeometry.NormalizationActionProof
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE
import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent

noncomputable section
universe u v
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
namespace Langlands.AlgebraicGeometry.DefectExtension

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K K' : Type u} [Field K] [Field K'] {X X' Z Z' : Scheme.{u}}

/-- Normality ascends from an algebraically closed ground field, by the finite purely
inseparable extension criterion. -/
lemma normal_extension [IsAlgClosed K] [IsNormal Z] (z : Z ⟶ Spec (.of K))
    (e : Spec (.of K') ⟶ Spec (.of K)) : IsNormal (pullback z e) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective e
  let : Algebra K K' := φ.hom.toAlgebra
  suffices h : ∀ (L : Type u) [Field L] [Algebra K L],
      IsNormal (pullback z (Spec.map (CommRingCat.ofHom (algebraMap K L)))) from h K'
  apply ((geometricallyNormal_tfae K Z z).out 2 4).mpr
  intro L _ _ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap K L)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L))
  exact isNormal_of_iso (asIso (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap K L)))))

private lemma normal_stalk {V : Scheme.{u}} [IsNormal V] (p : V ⟶ X) [Flat p] (v : V) :
    IsNormalRing (X.presheaf.stalk (p v)) := by
  algebraize [(p.stalkMap v).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (p v)) (V.presheaf.stalk v) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap p v) (p.toLRSHom.prop v)
  exact isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat
    ((isNormal_iff_stalk_isNormalRing V).mp inferInstance v)

/-- The image of a dense normal open under a flat open surjection is dense and normal. -/
lemma normal_open (p : X' ⟶ X) [Flat p] [Surjective p] [UniversallyOpen p]
    {ξ' : Z' ⟶ X'} (h' : IsCurveNormalization ξ') :
    ∃ W : X.Opens, Dense (W : Set X) ∧ IsNormal W.toScheme := by
  obtain ⟨_, hn, V, hd, _, hi⟩ := h'
  have : IsNormal V.toScheme := isNormal_of_iso (asIso (ξ' ∣_ V)).symm
  let W : X.Opens := ⟨p '' (V : Set X'), p.isOpenMap _ V.isOpen⟩
  refine ⟨W, p.surjective.denseRange.dense_image p.continuous hd, ?_⟩
  refine (isNormal_iff_stalk_isNormalRing W.toScheme).mpr fun x ↦ ?_
  apply IsNormalRing.congr (asIso (W.ι.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨v, hv, he⟩ := x.2
  change IsNormalRing (X.presheaf.stalk x.1)
  rw [← he]
  exact normal_stalk (V.ι ≫ p) ⟨v, hv⟩

/-- A dense normal open suffices for the normalization of a finite type scheme to be
an isomorphism over a dense open with dense preimage. -/
lemma exists_normalization [IsNoetherian X] (x : X ⟶ Spec (.of K)) [LocallyOfFiniteType x]
    (W : X.Opens) (hd : Dense (W : Set X)) (hn : IsNormal W.toScheme) :
    ∃ (Z : Scheme.{u}) (ξ : Z ⟶ X), IsCurveNormalization ξ := by
  have hf : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite :=
    fun U _ ↦ NoetherianSpace.finite_irreducibleComponents (α := (U : Set X))
  refine ⟨_, X.stacksNormalization hf,
    Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field K x) hf,
    X.isNormal_normalizationScheme hf, W, hd, ?_, X.isIso_normalization_restrict_of_isNormal hf W hn⟩
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := X.normalizationScheme hf))).mono
  exact fun _ hz ↦ genericPoints_mem_dense_open W.isOpen hd (X.normalization_mem_genericPoints hf hz)

/-- Base change in a pair of cartesian squares preserves finite normalizations. -/
lemma ascends [IsAlgClosed K] {x : X ⟶ Spec (.of K)} {x' : X' ⟶ Spec (.of K')}
    {e : Spec (.of K') ⟶ Spec (.of K)} {p : X' ⟶ X} (hp : IsPullback p x' x e)
    {ξ : Z ⟶ X} (hξ : IsCurveNormalization ξ) {q : Z' ⟶ Z} {ξ' : Z' ⟶ X'}
    (hq : IsPullback q ξ' ξ p) : IsCurveNormalization ξ' := by
  obtain ⟨hf, hn, W, hd, hd', hi⟩ := hξ
  have h := hq.paste_vert hp
  have : UniversallyOpen p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : UniversallyOpen q := MorphismProperty.of_isPullback hq.flip inferInstance
  have : IsNormal (pullback (ξ ≫ x) e) := normal_extension _ _
  refine ⟨MorphismProperty.of_isPullback hq hf, isNormal_of_iso h.isoPullback,
    p ⁻¹ᵁ W, hd.preimage p.isOpenMap, ?_, ?_⟩
  · change Dense ((ξ' ≫ p) ⁻¹' (W : Set X))
    rw [← hq.w]
    exact hd'.preimage q.isOpenMap
  · have he : NormalizedBaseChange.baseChangeMap h hp = ξ' :=
      hp.hom_ext ((NormalizedBaseChange.baseChangeMap_comp_fst h hp).trans hq.w)
        (NormalizedBaseChange.baseChangeMap_comp_snd h hp)
    rw [← he]
    exact NormalizedBaseChange.isIso_baseChangeMap_morphismRestrict h hp W

section Action
variable [IsNoetherian X] {ξ : Z ⟶ X} {G : Type v} [Group G]

/-- Lift without a reducedness hypothesis on the target. -/
lemma lift_action (h : IsCurveNormalization ξ) (ρ : G →* Aut X) :
    ∃ σ : G →* Aut Z, ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom := by
  have : IsNormal Z := h.2.1
  have lift (g : G) := h.existsUnique_lift (ξ ≫ (ρ g).asIso.hom) (fun η ↦
    (ρ g).asIso.hom.isOpenEmbedding.mem_genericPoints (h.isBirational.bijOn.mapsTo η.2))
  choose s hs using fun g ↦ (lift g).exists
  have hone : s 1 = 𝟙 Z := (lift 1).unique (hs 1) (by simp)
  have hmul (g k : G) : s (g * k) = s k ≫ s g := by
    apply (lift (g * k)).unique (hs _)
    rw [map_mul]
    change (s k ≫ s g) ≫ ξ = ξ ≫ (ρ k).asIso.hom ≫ (ρ g).asIso.hom
    rw [Category.assoc, hs, ← Category.assoc, hs, Category.assoc]
  let S : G → Aut Z := fun g ↦ Aut.of
    ⟨s g, s g⁻¹, by rw [← hmul, inv_mul_cancel, hone], by rw [← hmul, mul_inv_cancel, hone]⟩
  refine ⟨⟨⟨S, ?_⟩, ?_⟩, hs⟩
  · exact Aut.ext (Iso.ext hone)
  · exact fun g k ↦ Aut.ext (Iso.ext (hmul g k))

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Any normalization upstairs is the base change of the one downstairs. -/
lemma comparison [IsAlgClosed K] [IsNoetherian X'] {x : X ⟶ Spec (.of K)}
    {x' : X' ⟶ Spec (.of K')} {e : Spec (.of K') ⟶ Spec (.of K)}
    {p : X' ⟶ X} (hp : IsPullback p x' x e) (h : IsCurveNormalization ξ)
    {ξ' : Z' ⟶ X'} (h' : IsCurveNormalization ξ') : ∃ q : Z' ⟶ Z, IsPullback q ξ' ξ p := by
  have hp' := IsPullback.of_hasPullback ξ p
  obtain ⟨i, hi, _⟩ := h'.existsUnique_iso (ascends hp h hp')
  refine ⟨i.hom ≫ pullback.fst ξ p, hp'.of_iso i.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) ?_ (by simp) (by simp)⟩
  simp [← hi]

/-- The two composites of a lift with a comparison are lifts of the same map. -/
lemma equivariant [IsNoetherian X'] {p : X' ⟶ X} [Flat p]
    (h : IsCurveNormalization ξ) {ξ' : Z' ⟶ X'} (h' : IsCurveNormalization ξ')
    {q : Z' ⟶ Z} (hq : IsPullback q ξ' ξ p)
    {a : Aut X} {b : Aut Z} {a' : Aut X'} {b' : Aut Z'}
    (ha : a'.asIso.hom ≫ p = p ≫ a.asIso.hom)
    (hb : b.asIso.hom ≫ ξ = ξ ≫ a.asIso.hom)
    (hb' : b'.asIso.hom ≫ ξ' = ξ' ≫ a'.asIso.hom) :
    b'.asIso.hom ≫ q = q ≫ b.asIso.hom := by
  have : IsNormal Z' := h'.2.1
  apply (h.existsUnique_lift (ξ' ≫ p ≫ a.asIso.hom) (fun η ↦
    a.asIso.hom.isOpenEmbedding.mem_genericPoints
      (p.mem_genericPoints_of_flat (h'.isBirational.bijOn.mapsTo η.2)))).unique
  · rw [Category.assoc, hq.w, ← Category.assoc, hb', Category.assoc, ha]
  · rw [Category.assoc, hb, ← Category.assoc, hq.w, Category.assoc]

end Action
end Langlands.AlgebraicGeometry.DefectExtension
