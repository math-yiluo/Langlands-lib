import Langlands.MathlibBase
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality

/-!
# Lengths of one-point closed subschemes of smooth curves

At the point of a one-point closed subscheme of a smooth curve, the kernel of the stalk
map is a power of the maximal ideal. The exponent is the module length of the subscheme's
local ring.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- A closed immersion from a one-point scheme has closed image equal to that point. -/
theorem isClosed_singleton_image_of_unique {B S : Scheme.{u}} (i : B ⟶ S)
    [IsClosedImmersion i] (b : B) (hb : ∀ b' : B, b' = b) : IsClosed {i b} := by
  have : Nonempty B := ⟨b⟩
  have hrange : Set.range i = {i b} := by
    rw [Set.range_eq_singleton]
    exact fun b' ↦ congrArg i (hb b')
  rw [← hrange]
  exact i.isClosedEmbedding.isClosed_range

/-- The kernel of the stalk map of a one-point closed subscheme of a smooth curve is the
power of the maximal ideal whose exponent is its local length. -/
theorem exists_stalkMap_ker_eq_maximalIdeal_pow_of_unique {k : Type u} [Field k]
    {B S : Scheme.{u}} (a : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 a]
    (i : B ⟶ S) [IsClosedImmersion i] (b : B) (hb : ∀ b' : B, b' = b) :
    ∃ n : ℕ, 0 < n ∧ RingHom.ker (i.stalkMap b).hom =
        IsLocalRing.maximalIdeal (S.presheaf.stalk (i b)) ^ n ∧
      Module.length (B.presheaf.stalk b) (B.presheaf.stalk b) = n := by
  let R := S.presheaf.stalk (i b)
  let A := B.presheaf.stalk b
  let f : R →+* A := (i.stalkMap b).hom
  have hf : Function.Surjective f := i.stalkMap_surjective b
  have hx := isClosed_singleton_image_of_unique i b hb
  obtain ⟨hDom, hDVR⟩ := isDiscreteValuationRing_stalk_of_isClosed a hx
  have : IsDomain R := hDom
  have : IsDiscreteValuationRing R := hDVR
  have hker : RingHom.ker f ≠ ⊥ := by
    intro h
    have hinj := (RingHom.injective_iff_ker_eq_bot f).2 h
    have he := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective f ⟨hinj, hf⟩)
    have hdimR : ringKrullDim R = 1 := ringKrullDim_stalk_eq_one_of_isClosed a hx
    have hmax : IsMax b := fun b' _ ↦ le_of_eq (hb b')
    have hdimA : ringKrullDim A = 0 := (ringKrullDim_stalk_eq_coheight b).trans (by
      rw [Order.IsMax.coheight_eq_zero hmax, WithBot.coe_zero])
    rw [hdimR, hdimA] at he
    exact one_ne_zero he
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hgen : Submodule.IsPrincipal.generator (RingHom.ker f) ≠ 0 := by
    intro h
    apply hker
    rw [← Ideal.span_singleton_generator (RingHom.ker f), h, Ideal.span_singleton_zero]
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hgen hπ
  have hpow : RingHom.ker f = IsLocalRing.maximalIdeal R ^ n := by
    rw [← Ideal.span_singleton_generator (RingHom.ker f), hv,
      Ideal.span_singleton_mul_left_unit v.isUnit,
      hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlength : Module.length A A = n := by
    rw [Module.length_eq_coheight]
    change Order.coheight (⊥ : Ideal A) = n
    rw [← Ideal.coheight_comap_of_surjective f hf (⊥ : Ideal A), ← RingHom.ker_eq_comap_bot,
      hpow, IsDiscreteValuationRing.coheight_pow_maximalIdeal]
  refine ⟨n, Nat.pos_of_ne_zero ?_, hpow, hlength⟩
  intro hn
  have htop : RingHom.ker f = ⊤ := by simp [hpow, hn]
  exact RingHom.ker_ne_top f htop

end AlgebraicGeometry.Scheme

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] {S X D : Over (Spec (.of k))}
  {p : X ⟶ S} {σ τ : S ⟶ X} {i₁ i₂ : D ⟶ S}

/-- The two maps from the coincidence scheme of sections to their common base coincide. -/
theorem coincidence_projections_eq (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S)
    (sq : IsPullback i₁ i₂ σ τ) : i₁ = i₂ := by
  have h := congrArg (· ≫ p) sq.w
  simpa only [Category.assoc, hσ, hτ, Category.comp_id] using h

/-- The second coincidence projection is a closed immersion when the total space is
separated over the field. -/
theorem isClosedImmersion_coincidence_snd [IsSeparated X.hom] (hσ : σ ≫ p = 𝟙 S)
    (sq : IsPullback i₁ i₂ σ τ) : IsClosedImmersion i₂.left := by
  have : IsSeparated (p.left ≫ S.hom) := by
    rw [Over.w p]
    infer_instance
  have := IsSeparated.of_comp p.left S.hom
  have h : σ.left ≫ p.left = 𝟙 S.left := congrArg (Over.Hom.left) hσ
  have : IsClosedImmersion (σ.left ≫ p.left) := by
    rw [h]
    infer_instance
  have hσ' := IsClosedImmersion.of_comp σ.left p.left
  exact MorphismProperty.of_isPullback (sq.map (Over.forget _)) hσ'

/-- A locally finite type scheme over an algebraically closed field with one point has
a rational point whose image is its whole space. -/
theorem exists_surjective_rationalPoint_of_unique [IsAlgClosed k]
    (B : Over (Spec (.of k))) [LocallyOfFiniteType B.hom] (b : B.left)
    (hb : ∀ b' : B.left, b' = b) :
    ∃ r : Over.mk (𝟙 (Spec (.of k))) ⟶ B, Set.range r.left.base = Set.univ := by
  have hB : ({b} : Set B.left) = Set.univ :=
    Set.eq_univ_of_forall fun b' ↦ Set.mem_singleton_iff.mpr (hb b')
  have hclosed : IsClosed ({b} : Set B.left) := hB.symm ▸ isClosed_univ
  let r : Over.mk (𝟙 (Spec (.of k))) ⟶ B :=
    Over.homMk (pointOfClosedPoint B.hom b hclosed) (pointOfClosedPoint_comp B.hom b hclosed)
  let o : Spec (.of k) := IsLocalRing.closedPoint k
  exact ⟨r, Set.eq_univ_of_forall fun b' ↦ ⟨o,
    (pointOfClosedPoint_apply B.hom b hclosed o).trans (hb b').symm⟩⟩

end Langlands.Henniart.Laumon
