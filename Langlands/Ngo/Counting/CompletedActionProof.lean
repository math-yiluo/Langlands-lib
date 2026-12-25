import Langlands.Ngo.Counting.CompletedAction
import Langlands.Ngo.Counting.CompletedPointDescentProof
import Langlands.Ngo.Counting.CompletedTorusComparisonProof
import Langlands.Ngo.Counting.InertiaTransportProof
import Langlands.Ngo.LieOrbital

/-! # Comparison of transporters through the maximal unramified extension -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel Endoscopy.TwistedConjugacy

universe u

namespace CompletedAction

variable {F : Type u} [Field F] {G : GroupScheme (Spec (.of F))}
  {Z : Over (Spec (.of F))} (b : SchemeAction G Z)
  (x y : Over.mk (𝟙 (Spec (.of F))) ⟶ Z)

section Extension

variable {U K : Type u} [Field U] [Algebra F U] [Field K] [Algebra F K]
  (r : U →ₐ[F] K)

private theorem spec_epi : Epi ((algSpec (.of F)).map (CommAlgCat.ofHom r).op) := by
  let : Algebra U K := r.toAlgebra
  have := FieldPoints.effectiveEpi_specMap U K
  have : Epi ((algSpec (.of F)).map (CommAlgCat.ofHom r).op).left :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap U K))))
  exact Over.epi_of_epi_left _

private theorem act_iff (p : G.affinePoints (CommAlgCat.of F U)) :
    b.act (G.affinePointMap (CommAlgCat.ofHom r) p) (fixedSection K x).val =
        (fixedSection K y).val ↔
      b.act p (fixedSection U x).val = (fixedSection U y).val := by
  let d := (algSpec (.of F)).map (CommAlgCat.ofHom r).op
  have hd : d ≫ sectionProjection U F = sectionProjection K F := by
    apply Over.OverMorphism.ext
    exact Over.w d
  have : Epi d := spec_epi r
  change b.act (d ≫ p) (sectionProjection K F ≫ x) = sectionProjection K F ≫ y ↔
    b.act p (sectionProjection U F ≫ x) = sectionProjection U F ≫ y
  rw [← hd, Category.assoc, Category.assoc, ← b.naturality, cancel_epi]

private theorem coord_iff [IsSeparated Z.hom] {T : GroupScheme (Spec (.of F))}
    (t : T ≅ fibreGroup b x)
    (a : T.affinePoints (CommAlgCat.of F U)) (p : G.affinePoints (CommAlgCat.of F U)) :
    G.affinePointMap (CommAlgCat.ofHom r) p =
        (coefficientStabilizerEquiv K b x t (T.affinePointMap (CommAlgCat.ofHom r) a)).val ↔
      p = (coefficientStabilizerEquiv U b x t a).val := by
  have := spec_epi r
  rw [affinePointMap_apply, affinePointMap_apply, coefficientStabilizerEquiv_val,
    coefficientStabilizerEquiv_val, Category.assoc, Category.assoc, Category.assoc, cancel_epi]

end Extension

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 800000 in
private theorem action {i} (hi : IsCompletedPointMap F G i)
    (a : fixedGroup (separableInertia F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))) :
    b.act a.val (fixedSection (SeparableClosure F) x).val =
        (fixedSection (SeparableClosure F) y).val ↔
      b.act (baseChangeCoeffEquiv F (CompletedField F) G (i a))
        (fixedSection (CompletedField F) x).val = (fixedSection (CompletedField F) y).val := by
  obtain ⟨r, _, hr⟩ := hi
  obtain ⟨p, hp, hq⟩ := hr a
  rw [← hp, ← hq, act_iff, act_iff b x y r]

variable [IsSeparated Z.hom] {T : CommGroupScheme (Spec (.of F))}
  (t : T.toGrp ≅ fibreGroup b x)

set_option maxHeartbeats 1600000 in
private theorem coordinates {i j} (hi : IsCompletedPointMap F G i)
    (hj : IsCompletedPointMap F T.toGrp j)
    (a : fixedGroup (separableInertia F) (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))
    (p : fixedGroup (separableInertia F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))) :
    p.val = (coefficientStabilizerEquiv (SeparableClosure F) b x t a.val).val ↔
      baseChangeCoeffEquiv F (CompletedField F) G (i p) =
        (coefficientStabilizerEquiv (CompletedField F) b x t
          (baseChangeCoeffEquiv F (CompletedField F) T.toGrp (j a))).val := by
  obtain ⟨r, hr, hu⟩ := hi
  obtain ⟨s, hs, hv⟩ := hj
  have h : s = r := AlgHom.ext fun z => (hs z).trans (hr z).symm
  subst s
  obtain ⟨u, hu₁, hu₂⟩ := hu p
  obtain ⟨v, hv₁, hv₂⟩ := hv a
  rw [← hu₁, ← hu₂, ← hv₁, ← hv₂]
  exact (coord_iff b x (inertiaFixedField F).val t v u).trans (coord_iff b x r t v u).symm

open MulAction Endoscopy.LocalDuality

private theorem of_stabilizer {Γ B X A : Type*} [Group Γ] [TopologicalSpace Γ]
    (I : Subgroup Γ) [Group B] [MulDistribMulAction Γ B] [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] (x y : fixedPoints Γ X)
    (h : ∀ b : B, IsLocallyConstant (fun (σ : Γ) => σ • b))
    [CommGroup A] [MulDistribMulAction Γ A] (e : A ≃* isotropy B x)
    (he : ∀ (σ : Γ) a, (e (σ • a)).val = σ • (e a).val) (hv : TrivialOnInertia I A) :
    (∃ a : B, a • x.val = y.val) ↔ ∃ u : fixedGroup I B, u.val • x.val = y.val := by
  have hs : ∀ (σ : Γ) a, e.symm (σ • a) = σ • e.symm a := by
    intro σ a
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he, e.apply_symm_apply]
    rfl
  have hc (a d : isotropy B x) : Commute a d := by
    change a * d = d * a
    apply e.symm.injective
    rw [map_mul, map_mul, mul_comm]
  exact (inertiaTransport Γ I B X x h A e.symm hs hv
    B (fixedGroup Γ B) (fixedGroup I B).subtype (MulEquiv.refl _)
    (fun _ _ h => h) X Subtype.val (fun _ _ => Iff.rfl) (fun a d => hc a d)).1 y

set_option maxHeartbeats 1400000 in
include t in
private theorem inertia [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hv : TrivialOnInertia (separableInertia F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)))) :
    let K := SeparableClosure F
    let B := G.affinePoints (CommAlgCat.of F K)
    (∃ a : B, b.act a (fixedSection K x).val = (fixedSection K y).val) ↔
      ∃ u : fixedGroup (separableInertia F) B,
        b.act u.val (fixedSection K x).val = (fixedSection K y).val := by
  intro K B
  exact @of_stabilizer Gal(K/F) B (cover F K ⟶ Z) (affinePoints T.toGrp (CommAlgCat.of F K))
    _ _ (separableInertia F) _ _ (galoisOnSections K Z) (actionOnSections K b)
    (galoisOnSections_distrib K b) (fixedSection K x) (fixedSection K y)
    (GaloisPoint.conjugate_isLocallyConstant F K G) _ _ (coefficientStabilizerEquiv K b x t)
    (coefficientStabilizerEquiv_conjugate K b x t) hv

end CompletedAction

set_option maxHeartbeats 1500000 in
/-- The two embeddings of the unramified field detect the same transporter
and stabilizer equalities. Inertia descent then gives periodic transporters. -/
theorem completedAction : CompletedActionStatement.{u} := by
  intro F _ _ _ _ G _ _ Z _ b x y K I L B R e i hi
  have ha := CompletedAction.action b x y hi
  refine ⟨ha, ?_⟩
  intro T hT t A
  refine ⟨fun j hj => CompletedAction.coordinates b x t hi hj, ?_⟩
  intro Fr hFr τ σ
  obtain ⟨D⟩ := IntegralModel.BoundedTorusModel.nonempty T hT
  have := D.toRelativeComponentModelData.neutral_geometricallyConnected
  have hv := ((completedTorusComparison F Fr hFr).choose_spec T hT D.neutral D.neutral_smooth).1
  have hp := (((completedPointDescent F G).2 i hi).2.1 Fr hFr).2.1
  refine (CompletedAction.inertia b x y t hv).trans ?_
  constructor
  · rintro ⟨a, h⟩
    exact ⟨i a, (hp _).mpr ⟨a, rfl⟩, (ha a).mp h⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, rfl⟩ := (hp g).mp hg
    exact ⟨a, (ha a).mpr h⟩

end Langlands.Ngo.Counting
