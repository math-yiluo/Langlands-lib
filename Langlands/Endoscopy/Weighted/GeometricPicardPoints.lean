import Langlands.Ngo.Hitchin.PicardKernelMapsProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPoints

/-! # Unframed Picard groups evaluated at geometric points -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.Ngo.Hitchin
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.Weighted.GeometricPicard

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- On a geometric test every fppf covering sieve contains the identity. -/
theorem id_mem {B : Scheme.{u}} (s : Spec (.of Ω) ⟶ B) {U : Sieve (Over.mk s)}
    (hu : U ∈ Scheme.fppfTopology.over B (Over.mk s)) : U (𝟙 _) := by
  rw [GrothendieckTopology.mem_over_iff] at hu
  have : Precoverage.HasIsos Scheme.fppfPrecoverage.{u} :=
    ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  have : Precoverage.HasPullbacks Scheme.fppfPrecoverage.{u} :=
    inferInstanceAs (Precoverage.HasPullbacks
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨R, hR, hRJ⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).1 hu
  have hjs : R ∈ Scheme.jointlySurjectivePrecoverage (Spec (.of Ω)) := hR.1
  obtain ⟨Y, f, hf, hy⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hjs (IsLocalRing.closedPoint Ω)
  have hlfp : ∀ ⦃W : Scheme.{u}⦄ (g : W ⟶ Spec (.of Ω)), R g → LocallyOfFinitePresentation g := by
    obtain ⟨I, V, a, rfl⟩ := R.exists_eq_ofArrows
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hR
    rintro _ _ ⟨i⟩
    exact (hR.2 i).2
  have : LocallyOfFinitePresentation f := hlfp f hf
  obtain ⟨p,hp⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_mem_range
    f (Ω := Ω) (𝟙 _) hy
  let q : Over.mk (f ≫ s) ⟶ Over.mk s := Over.homMk f
  have hq : U q := (Sieve.overEquiv_iff U f).1 (hRJ _ f hf)
  let j : Over.mk s ⟶ Over.mk (f ≫ s) := Over.homMk p (by
    change p ≫ f ≫ s = s
    rw [← Category.assoc,hp,Category.id_comp])
  have hj : j ≫ q = 𝟙 _ := Over.OverMorphism.ext hp
  rw [← hj]
  exact U.downward_closed hq j

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J : CommGroupScheme X.left}
  (P : UnframedPicardRepresentation X J) (s : Spec (.of Ω) ⟶ Spec (.of k))

/-- At a geometric point sheafification preserves the presheaf of bundle classes. -/
theorem classify_bijective : Function.Bijective (P.classify.app (op (Over.mk s))) := by
  constructor
  · intro x y h
    let := P.locallyInjective
    have he := id_mem s (CategoryTheory.Presheaf.equalizerSieve_mem
      (Scheme.fppfTopology.over _) P.classify x y h)
    change (picardIsoClasses X J).map (𝟙 _).op x = (picardIsoClasses X J).map (𝟙 _).op y at he
    simpa using he
  · intro x
    let := P.locallySurjective
    obtain ⟨q,hq⟩ := id_mem s (P.locallySurjective.imageSieve_mem (U := Over.mk s) x)
    exact ⟨q, by simpa using hq⟩

/-- The equivalence sends a geometric bundle class to its unframed Picard point. -/
def pointEquiv : (picardIsoClasses X J).obj (op (Over.mk s)) ≃ (Over.mk s ⟶ P.group.X) :=
  (Equiv.ofBijective _ (classify_bijective P s)).trans Equiv.ulift

theorem point_surjective : Function.Surjective (P.point (T := Over.mk s)) := by
  intro y
  obtain ⟨x,rfl⟩ := (pointEquiv P s).surjective y
  obtain ⟨F,rfl⟩ := Quotient.exists_rep x
  let E := bunStackEquivalence X J.toGrp (Over.mk s)
  exact ⟨E.inverse.obj F, congrArg (pointEquiv P s) (Quotient.sound ⟨E.counitIso.app F⟩)⟩

theorem point_eq_iff (F G : Bun X J.toGrp (Over.mk s)) :
    P.point F = P.point G ↔ Nonempty (F ≅ G) := by
  constructor
  · intro h
    let E := bunStackEquivalence X J.toGrp (Over.mk s)
    have he : classOf (F := bunStack X J.toGrp) (E.functor.obj F) =
        classOf (F := bunStack X J.toGrp) (E.functor.obj G) := (pointEquiv P s).injective h
    obtain ⟨e⟩ := Quotient.exact he
    exact ⟨asIso (E.functor.preimage e.hom)⟩
  · rintro ⟨e⟩
    exact P.point_hom e.hom

open Langlands.GroupScheme.GaloisPoint

/-- The algebraic closure as a test scheme over the original field. -/
abbrev test (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (CommAlgCat.of k (AlgebraicClosure k)))

theorem geometric_surjective :
    Function.Surjective (P.point (T := test k) : _ → geometricPoints k P.group) :=
  point_surjective (Ω := AlgebraicClosure k) P (test k).hom

theorem geometric_eq_iff (F G : Bun X J.toGrp (test k)) :
    P.point F = P.point G ↔ Nonempty (F ≅ G) :=
  point_eq_iff (Ω := AlgebraicClosure k) P (test k).hom F G

variable [Finite k]

/-- The coefficient change inducing geometric Frobenius on points. -/
def frobenius (k : Type u) [Field k] [Finite k] : test k ⟶ test k :=
  (algSpec (.of k)).map
    (CommAlgCat.ofHom (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom).op

theorem point_frobenius (F : Bun X J.toGrp (test k)) :
    P.point ((Bun.restrict X J.toGrp (frobenius k)).obj F) =
      geometricFrobeniusOnPoints k P.group.toGrp (P.point F) :=
  P.point_restrict (frobenius k) F

end Langlands.Endoscopy.Weighted.GeometricPicard
