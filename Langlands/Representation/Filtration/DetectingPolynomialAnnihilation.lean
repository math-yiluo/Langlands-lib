import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralPositivePartIdentification
import Langlands.Representation.Derivative.LevelCalculus
import Langlands.Representation.Filtration.ExactFamilyLengthProof
import Langlands.Representation.Smooth.FiniteExactEuler

/-! # Polynomial annihilation detected by an exact Jacquet quotient -/

noncomputable section

open CategoryTheory Polynomial

namespace Langlands.SmoothRep

open Derivative.LevelCalculus (map_injective_of_exact map_surjective_of_exact)
open FiniteExactEuler (toImage toImage_surjective)
open HarishChandraSchwartz (comp_aeval_of_comp_eq)

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
  (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
  (A : SmoothRep.{0, uG, uV} ℂ G)
  (hdet : ∀ D : SmoothRep.{0, uG, uV} ℂ G,
    D.IsIrreducible → IsSubquotient D A → Nontrivial (J.obj D))

include hJ hdet in
/-- An exact functor nonzero on every irreducible subquotient of `A` detects
whether a morphism out of `A` is zero. -/
theorem eq_zero_of_map_eq_zero_of_detecting
    {B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B) (hf : J.map f = 0) : f = 0 := by
  have hfac : toImage f ≫ imageι f = f := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    ext x
    rfl
  have hq := map_surjective_of_exact hJ (toImage f) (toImage_surjective f)
  have hi := map_injective_of_exact hJ (imageι f) (subtype_injective _ _)
  have hzero (y : J.obj (image f)) : y = 0 := by
    obtain ⟨x, rfl⟩ := hq y
    apply hi
    rw [map_zero]
    change hom (J.map (toImage f) ≫ J.map (imageι f)) x = 0
    rw [← J.map_comp, hfac, hf]
    rfl
  have himg : Subsingleton (J.obj (image f)) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  have hsub : Subsingleton (image f) := by
    by_contra hn
    let : Nontrivial (image f) := not_subsingleton_iff_nontrivial.mp hn
    have h := ExactFamilyLength.detects_subquotients A (ι := Unit) (H := fun _ => H)
      (fun _ => J) (fun _ => hJ) (fun D hD hDA => ⟨(), hdet D hD hDA⟩)
      (image f) (IsQuotient.isSubquotient ⟨toImage f, toImage_surjective f⟩)
    obtain ⟨_, hnt⟩ := h
    exact (not_subsingleton_iff_nontrivial.mpr hnt) himg
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  ext x
  have h := congrArg (hom (imageι f)) (hsub.elim (hom (toImage f) x) 0)
  rw [map_zero] at h
  exact (congrArg (fun g => hom g x) hfac).symm.trans h

include hJ hdet in
/-- An annihilating polynomial on a detecting exact quotient annihilates the corresponding
central operator on the source. The quotient map intertwines the tested operators and
commutes with endomorphisms of the source. -/
theorem aeval_eq_zero_of_detecting_quotient
    (z : Subgroup.center G) (T : Module.End ℂ (J.obj A)) (p : ℂ[X])
    (q : A →ₗ[ℂ] J.obj A) (hq : Function.Surjective q)
    (hqz : q.comp (A.representation z.val) = T.comp q)
    (hnat : ∀ (f : A ⟶ A) x, hom (J.map f) (q x) = q (hom f x))
    (hp : aeval T p = 0) :
    aeval (A.representation z.val) p = 0 := by
  let f : A ⟶ A := ofHom
    { toLinearMap := aeval (A.representation z.val) p
      isIntertwining' := fun g => by
        symm
        apply comp_aeval_of_comp_eq
        change A.representation g * A.representation z.val =
          A.representation z.val * A.representation g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property g] }
  have hf : J.map f = 0 := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    ext v
    obtain ⟨x, rfl⟩ := hq v
    change hom (J.map f) (q x) = 0
    rw [hnat]
    change (q.comp (aeval (A.representation z.val) p)) x = 0
    rw [comp_aeval_of_comp_eq q _ _ hqz, hp, LinearMap.zero_comp, LinearMap.zero_apply]
  exact congrArg (fun t : A ⟶ A => (hom t).toLinearMap)
    (eq_zero_of_map_eq_zero_of_detecting J hJ A hdet f hf)

end Langlands.SmoothRep
