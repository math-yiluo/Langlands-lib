import Langlands.AlgebraicGeometry.NormalizationKernel.Geometry
import Langlands.AlgebraicGeometry.NormalizationKernel.Coordinates
import Langlands.AlgebraicGeometry.NormalizationKernel.Surjectivity
import Langlands.AlgebraicGeometry.NormalizationKernel.Universal

/-! # Framed lines and conductor cosets on affine tests -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.NormalizationKernel.Geometry
open Picard

variable {k C D : Type u} [Field k] {Y Z : Scheme.{u}} {y : Y ⟶ Spec (.of k)} {ξ : Z ⟶ Y}
  [CommRing C] [CommRing D] [Algebra k C] [Algebra k D] (G : Geometry y ξ C D)

abbrev embedding := inclusion G.f G.g

lemma patch [IsFinite ξ] (T : Over (Spec (.of k))) [IsAffine T.left] :
    Patch (normalizationBaseChange y ξ T.hom) (testOpen y T G.V)
      (extend ((algΓ (.of k)).obj T).unop G.embedding).toRingHom (G.β T) := by
  have : IsFinite (normalizationBaseChange y ξ T.hom) :=
    MorphismProperty.of_isPullback (change_square y ξ T.hom) (inferInstance : IsFinite ξ)
  refine ⟨inferInstance, G.inj T, G.affine T, ?_, G.reduces T⟩
  intro x hx
  have h : pullback.fst y T.hom x ∈ G.U ⊔ G.V := by rw [G.cover]; trivial
  exact ⟨_, (show pullback.fst y T.hom x ∈ G.U ∨ pullback.fst y T.hom x ∈ G.V from h).resolve_right hx,
    G.iso T⟩

variable [IsAlgClosed k] [FiniteDimensional k (residue G.g)] [FiniteDimensional k (lower G.f G.g)]
  (σ : Slice G.embedding)

/-- The group point and the framed line have the same conductor class. -/
def Relates (T : Over (Spec (.of k))) [IsAffine T.left] (f : T ⟶ σ.group.X) (L : Family y ξ T) : Prop :=
  ∃ s w, NormalizationUnits.Matches L s ∧
    Displays (normalizationBaseChange y ξ T.hom) (G.β T) s w ∧ σ.points T f = coset G.embedding w

open NormalizationUnits

variable [IsFinite ξ]

lemma total (T : Over (Spec (.of k))) [IsAffine T.left] (L : Family y ξ T) :
    ∃ f, G.Relates σ T f L := by
  obtain ⟨s, hs⟩ := matches_exists L
  obtain ⟨w, hw⟩ := (G.patch T).displays_surjective s
  exact ⟨(σ.points T).symm (coset G.embedding w), s, w, hs, hw, (σ.points T).apply_symm_apply _⟩

lemma onto_points (T : Over (Spec (.of k))) [IsAffine T.left] (f : T ⟶ σ.group.X) :
    ∃ L, G.Relates σ T f L := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (σ.points T f)
  obtain ⟨s, hs⟩ := (G.patch T).exists_display w
  obtain ⟨L, hl⟩ := (G.patch T).from_line s
  exact ⟨L, s, w, hl, hs, hw.symm⟩

lemma exact_points (T : Over (Spec (.of k))) [IsAffine T.left] {f g : T ⟶ σ.group.X}
    {L M : Family y ξ T} (hf : G.Relates σ T f L) (hg : G.Relates σ T g M) :
    f = g ↔ Nonempty (L ≅ M) := by
  obtain ⟨s, v, hl, hv, hf⟩ := hf
  obtain ⟨t, w, hm, hw, hg⟩ := hg
  have he : f = g ↔ s = t := by
    rw [← (σ.points T).injective.eq_iff, hf, hg, coset_eq, (G.patch T).eq_iff hv hw]
    rfl
  rw [he]
  constructor
  · rintro rfl; exact matches_iso (G.inj T) hl hm
  · rintro ⟨e⟩; exact iso_sections hl hm e

omit [IsFinite ξ] in
lemma natural_points (T P : Over (Spec (.of k))) [IsAffine T.left] [IsAffine P.left]
    (p : T ⟶ P) {f : P ⟶ σ.group.X} {L : Family y ξ P} (hf : G.Relates σ P f L) :
    G.Relates σ T (p ≫ f) (value y ξ L p) := by
  obtain ⟨s, w, hl, hw, hf⟩ := hf
  obtain ⟨t, ht⟩ := matches_exists (value y ξ L p)
  have l : testOpen y T G.V ≤ change y p ⁻¹ᵁ testOpen y P G.V := by
    unfold testOpen
    rw [← Scheme.Hom.comp_preimage (change y p)]
    simp [change]
  have h := pull_displays (value_square y ξ p)
    (coeff (residue G.g) ((algΓ (.of k)).map p).unop.hom).toRingHom l
    (change_upperOpen y ξ p G.V).le (G.natural p) (G.inj P) hl ht hw
  refine ⟨t, _, ht, h, ?_⟩
  rw [σ.points_natural, hf, cosetMap_coset]

omit [IsFinite ξ] in
lemma mul_points (T : Over (Spec (.of k))) [IsAffine T.left] {f g : T ⟶ σ.group.X}
    {L M : Family y ξ T} (hf : G.Relates σ T f L) (hg : G.Relates σ T g M) :
    G.Relates σ T (f * g) (tensor L M) := by
  obtain ⟨s, v, hl, hv, hf⟩ := hf
  obtain ⟨t, w, hm, hw, hg⟩ := hg
  obtain ⟨r, hr⟩ := matches_exists (tensor L M)
  rw [matches_mul hl hm hr] at hr
  exact ⟨_, _, hr, hv.add hw, by rw [map_mul, hf, hg, map_mul]⟩

def comparison : AffineComparison y ξ σ.group where
  inj := G.inj
  relates := G.Relates σ
  total := G.total σ
  onto := G.onto_points σ
  exact := G.exact_points σ
  natural := G.natural_points σ
  mul := G.mul_points σ

end Langlands.AlgebraicGeometry.NormalizationKernel.Geometry
