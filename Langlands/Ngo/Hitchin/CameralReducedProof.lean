import Langlands.Ngo.Hitchin.CameralReducedStatement
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Reducedness of a generically étale cameral cover

This module proves `Langlands.Ngo.Hitchin.CameralReducedStatement`, the generic étaleness and
reducedness part of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.5.1, p. 61.

Ngô observes that the direct image of the structure sheaf under a finite flat cover is torsion
free, so that reducedness over a dense open spreads to the whole cover. Here the same argument
is phrased with Mathlib's scheme-theoretically dominant morphisms: the inclusion of the dense
open into the reduced base is scheme-theoretically dominant and quasi-compact, both properties
survive the flat base change to the cameral cover, and a scheme receiving a quasi-compact
scheme-theoretically dominant morphism from a reduced scheme is reduced.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.CameralReducedProof

universe u

/-- Over the preimage `a⁻¹(rs)`, the base change of `π` along `a` is a base change of the
restriction of `π` to `rs` along the restriction of `a`. -/
theorem isPullback_restrict_pullbackSnd {T C Y : Scheme.{u}} (π : T ⟶ C) (a : Y ⟶ C)
    (rs : C.Opens) :
    ∃ k : (pullback.snd π a ⁻¹ᵁ (a ⁻¹ᵁ rs)).toScheme ⟶ (π ⁻¹ᵁ rs).toScheme,
      IsPullback (pullback.snd π a ∣_ (a ⁻¹ᵁ rs)) k (a ∣_ rs) (π ∣_ rs) := by
  set p := pullback.snd π a
  set U := a ⁻¹ᵁ rs
  have h1 := isPullback_morphismRestrict π rs
  have hw : (p ∣_ U ≫ a ∣_ rs) ≫ rs.ι = ((p ⁻¹ᵁ U).ι ≫ pullback.fst π a) ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, Category.assoc,
      pullback.condition]
  let k := h1.lift (p ∣_ U ≫ a ∣_ rs) ((p ⁻¹ᵁ U).ι ≫ pullback.fst π a) hw
  have outer : IsPullback ((p ⁻¹ᵁ U).ι ≫ pullback.fst π a) (p ∣_ U) π (U.ι ≫ a) :=
    (isPullback_morphismRestrict p U).flip.paste_horiz (IsPullback.of_hasPullback π a)
  refine ⟨k, (IsPullback.of_right ?_ (h1.lift_fst _ _ _) h1.flip).flip⟩
  rw [h1.lift_snd, morphismRestrict_ι]
  exact outer

/-- If `π` is étale over `rs`, its base change along `a` is étale over `a⁻¹(rs)`. -/
theorem etale_restrict_pullbackSnd {T C Y : Scheme.{u}} (π : T ⟶ C) (a : Y ⟶ C)
    (rs : C.Opens) [Etale (π ∣_ rs)] : Etale (pullback.snd π a ∣_ (a ⁻¹ᵁ rs)) := by
  obtain ⟨k, hk⟩ := isPullback_restrict_pullbackSnd π a rs
  exact MorphismProperty.of_isPullback hk.flip ‹_›

/-- Ngô, Lemma 4.5.1: over an integral locally noetherian family, a parameter meeting the
regular open gives a cameral cover étale over the dense regular open and reduced everywhere. -/
theorem cameralReduced : CameralReducedStatement.{u} := by
  intro B X _ S _ _ T C π _ _ rs _ a s hs
  have hne : (regularOpen X rs a : Set (family X S).left).Nonempty := by
    obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X rs a s).mp hs
    exact ⟨y, hy⟩
  have hdense : Dense (regularOpen X rs a : Set (family X S).left) :=
    (regularOpen X rs a).isOpen.dense hne
  have hetale : Etale ((cameralCover X π a).hom ∣_ regularOpen X rs a) :=
    etale_restrict_pullbackSnd π.left a.left rs
  refine ⟨hdense, hetale, ?_⟩
  have : IsDominant (regularOpen X rs a).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact hdense
  have : IsSchemeTheoreticallyDominant (regularOpen X rs a).ι := .of_isDominant _
  have hpb := isPullback_morphismRestrict (cameralCover X π a).hom (regularOpen X rs a)
  have : IsSchemeTheoreticallyDominant
      ((cameralCover X π a).hom ⁻¹ᵁ regularOpen X rs a).ι := .of_isPullback hpb
  have : QuasiCompact ((cameralCover X π a).hom ⁻¹ᵁ regularOpen X rs a).ι :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : IsReduced ((cameralCover X π a).hom ⁻¹ᵁ regularOpen X rs a).toScheme :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced
      ((cameralCover X π a).hom ∣_ regularOpen X rs a)
  exact IsSchemeTheoreticallyDominant.isReduced
    ((cameralCover X π a).hom ⁻¹ᵁ regularOpen X rs a).ι

end Langlands.Ngo.Hitchin.CameralReducedProof
