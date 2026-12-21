import Langlands.Endoscopy.Weighted.CoverProductExponent
import Langlands.Endoscopy.Weighted.CoverLieSplitting
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieBound
import Langlands.Geometry.FormalGroup.PDivisibleGroupEtaleLevels
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.GroupScheme.KernelPair
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Étaleness from an invertible kernel exponent -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.IntegralIsogeny

/-- After pullback along itself, an isogeny is the projection from the
product with its kernel. An invertible exponent makes the kernel unramified. -/
theorem etale {R : Type u} [CommRing R] {A G : GroupScheme (Spec (CommRingCat.of R))}
    [Smooth A.X.hom] [Smooth G.X.hom] {f : A ⟶ G} (hf : IsIsogeny f)
    {n : ℕ} (hn : IsUnit (n : R)) (h : Killed f n) : Etale f.hom.hom.left := by
  have : IsFinite f.hom.hom.left := hf.1
  have : Flat f.hom.hom.left := hf.2.1
  have : Surjective f.hom.hom.left := hf.2.2
  have : IsFinite (kernel f).X.hom := MorphismProperty.of_isPullback (kernel_isPullback_scheme f)
    hf.1
  have : FormallyUnramified (kernel f).X.hom := by
    apply formallyUnramified_of_invertible_exponent (kernel f) n hn
    intro B _ _ x
    apply (kernelPointsEquiv f _).injective
    apply Subtype.ext
    change (x ^ n) ≫ (kernelι f).hom.hom = (1 : _ ⟶ _) ≫ (kernelι f).hom.hom
    rw [MonObj.pow_comp, MonObj.one_comp]
    exact h _ _ (kernelPointsEquiv f _ x).property
  have : FormallyUnramified f.hom.hom.left := by
    have hp : FormallyUnramified (fst A.X (kernel f).X).left := by
      change FormallyUnramified (pullback.fst A.X.hom (kernel f).X.hom)
      exact MorphismProperty.pullback_fst _ _ ‹FormallyUnramified (kernel f).X.hom›
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @FormallyUnramified) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (KernelPair.isPullback_scheme f) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp
  have : LocallyOfFinitePresentation (f.hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have := Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp f.hom.hom.left G.X.hom
  exact Etale.of_formallyUnramified_of_flat _

end Langlands.GroupScheme.IntegralIsogeny

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme CharZeroLocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H Z : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {d : D ⟶ G} {π : H ⟶ D}
    {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
    {O : LocalFieldIntegralModel F Z}

/-- The dimension part of the group bound controls the semisimple source. -/
theorem cover_dimension_lt (hG : IsConnectedReductive G)
    (hc : IsSimplyConnectedDerivedCover d π) (hb : WaldspurgerGroupBound F G) :
    Lie.dimension H < residueChar F := by
  have := hG.smooth
  have hle : Lie.dimension H ≤ Lie.dimension G :=
    LinearMap.finrank_le_finrank_of_injective (CoverDifferential.properties hc).1
  obtain ⟨e, he, -, hd⟩ := IntegralExponential.dimension_bound hb
  have he' : Lie.dimension G ≤ Lie.dimension G * e := Nat.le_mul_of_pos_right _ he
  exact hle.trans_lt (he'.trans_lt (Nat.lt_of_succ_lt hd))

/-- Under the Waldspurger group bound the product map on the prescribed
integral models is étale. -/
theorem cover_product_etale (hc : IsSimplyConnectedDerivedCover d π)
    (hM : IsReductive M.group) (hN : IsReductive N.group) (hO : IsReductive O.group)
    (hb : WaldspurgerGroupBound F G) {z : Z ⟶ G} (hz : IsCentral z) (hzc : IsClosedSubgroup z)
    (h : IsCentralIsogeny (prodHom z (π ≫ d) (hz.commute_values _)))
    (iz : O.Hom M z) (ih : N.Hom M (π ≫ d)) (hiz : IsCentral iz.hom)
    (hf : IsIsogeny (prodHom iz.hom ih.hom (hiz.commute_values _))) :
    Etale (prodHom iz.hom ih.hom (hiz.commute_values _)).hom.hom.left := by
  have hG : IsConnectedReductive G :=
    (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  have hH := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have hp := residueChar_prime F
  obtain ⟨n, hn, he⟩ := IntegralIsogeny.generic_killed hH hz hzc h hp
    (cover_dimension_lt hG hc hb)
  have := (hO.tensor hN).smooth
  have := hM.smooth
  exact IntegralIsogeny.etale hf (isUnit_natCast_of_coprime_residueChar
    (hp.coprime_iff_not_dvd.mpr hn)) (IntegralIsogeny.integral_killed hz he iz ih hiz hf)

end Langlands.Endoscopy.Weighted.RationalLie
