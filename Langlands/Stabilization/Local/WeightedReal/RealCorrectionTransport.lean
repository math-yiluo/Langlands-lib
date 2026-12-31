import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral
import Langlands.TraceFormula.GeometricKernel.SemisimplePartTransport

/-! # Transport of real rank-one data under twisted Levi conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer
open Langlands.TraceFormula.GeometricKernel
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p q : rationalPoints M}

private theorem conjugateRepresented (C : SemisimpleModel τ p) (y : rationalPoints M)
    (h : (rationalTwist τ).conj y p = q) :
    (endomorphismFixedSubgroup (adjointAt τ q).hom).IsRepresentedBy (C.i ≫ (M.innerIso y).inv) := by
  let a := M.innerIso y
  have ha : (adjointAt τ q).hom ≫ a.hom = a.hom ≫ (adjointAt τ p).hom := by
    rw [← h]; exact adjointAt_conj τ y p
  have hr := C.represents.comp_iso a.symm
  have e : SubgroupFunctor.comap a.hom (endomorphismFixedSubgroup (adjointAt τ p).hom) =
      endomorphismFixedSubgroup (adjointAt τ q).hom := by
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
    have : IsIso a.hom.hom.hom := (Grp.forget _).map_isIso a.hom
    rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup,
      mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom, ← ha,
      Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
  rw [Iso.symm_inv, e] at hr
  exact hr

private theorem conjugatePoint {H : GroupScheme (Spec (CommRingCat.of ℝ))}
    (f : H ⟶ M) (u : rationalPoints H) (y : rationalPoints M) :
    rationalPoints.map (f ≫ (M.innerIso y).inv) u = y⁻¹ * rationalPoints.map f u * y := by
  rw [← innerIso_inv_hom, rationalPoints.map_apply, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, FiniteOrderStableTorusReduction.constantPoint_base,
    inv_inv]
  rfl

private theorem conjugateSquare (f : M ⟶ G) (y : rationalPoints M) :
    f ≫ (G.innerIso (rationalPoints.map f y)).inv = (M.innerIso y).inv ≫ f := by
  rw [← innerIso_inv_hom, ← innerIso_inv_hom, ← map_inv, innerIso_hom_comp]
  rfl

private theorem conjugateEmbedding (J : RealJordan D p) (y : rationalPoints M) :
    J.j ≫ identityComponentι J.ambient.Z ≫ J.ambient.i ≫
        (G.innerIso (rationalPoints.map D.j y)).inv =
      identityComponentι J.levi.Z ≫ (J.levi.i ≫ (M.innerIso y).inv) ≫ D.j := by
  rw [reassoc_of% J.commutes, conjugateSquare, Category.assoc]

private theorem conjugateFactor (J : RealJordan D p) (y : rationalPoints M) :
    rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i ≫ (M.innerIso y).inv) J.u =
      y⁻¹ * rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u * y := by
  rw [← Category.assoc, conjugatePoint]

private theorem conjugateProduct (x u s : rationalPoints M) :
    (rationalTwist τ).conj x (u * s) = (x⁻¹ * u * x) * (rationalTwist τ).conj x s := by
  change x⁻¹ * (u * s) * rationalPoints.map τ.hom x = _ * (x⁻¹ * s * rationalPoints.map τ.hom x)
  group

private theorem conjugateUnipotent (J : RealJordan D p) (y : rationalPoints M) :
    IsUnipotentSection (rationalPoints.map
        (identityComponentι J.levi.Z ≫ J.levi.i ≫ (M.innerIso y).inv) J.u) := by
  rw [conjugateFactor]
  exact IsUnipotentSection.conj J.unipotent y

private theorem conjugateJordan (J : RealJordan D p) (y : rationalPoints M)
    (h : (rationalTwist τ).conj y p = q) :
    q = rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i ≫ (M.innerIso y).inv)
      J.u * (rationalTwist τ).conj y J.s := by
  rw [conjugateFactor, ← h, ← conjugateProduct, ← J.jordan]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Replace the semisimple element and the two embeddings of its abstract
centralizers, retaining the internal inclusion and the unipotent point. -/
def RealCorrection.reembed (C : RealCorrection D p R a) (s : rationalPoints M)
    (l : TwistedSemisimple τ s) (g : TwistedSemisimple θ (D.point s))
    (f : C.J.levi.Z ⟶ M) (e : C.J.ambient.Z ⟶ G)
    (hl : (endomorphismFixedSubgroup (adjointAt τ s).hom).IsRepresentedBy f)
    (hg : (endomorphismFixedSubgroup (adjointAt θ (D.point s)).hom).IsRepresentedBy e)
    (hc : C.J.j ≫ identityComponentι C.J.ambient.Z ≫ e = identityComponentι C.J.levi.Z ≫ f ≫ D.j)
    (hu : IsUnipotentSection (rationalPoints.map (identityComponentι C.J.levi.Z ≫ f) C.J.u))
    (hj : q = rationalPoints.map (identityComponentι C.J.levi.Z ≫ f) C.J.u * s) :
    RealCorrection D q R a := by
  rcases C with ⟨⟨s₀, ⟨l₀, L, f₀, hl₀⟩, ⟨g₀, A, e₀, hg₀⟩,
    j, hc₀, u, hu₀, hj₀⟩, F, roots, nonzero, U, V, tests, B, b, coord, restrict⟩
  exact ⟨⟨s, ⟨l, L, f, hl⟩, ⟨g, A, e, hg⟩, j, hc, u, hu, hj⟩,
    F, roots, nonzero, U, V, tests, B, b, coord, restrict⟩

/-- Keep the complex rank-one calculations and both projections in the same
coordinates as the chosen representative. -/
def RealCorrection.conjugate (C : RealCorrection D p R a) (y : rationalPoints M)
    (h : (rationalTwist τ).conj y p = q) : RealCorrection D q R a := by
  exact C.reembed ((rationalTwist τ).conj y C.J.s)
    (TwistedSemisimple.twistedConj C.J.levi.semisimple y)
    (by rw [D.point_conj]; exact TwistedSemisimple.twistedConj C.J.ambient.semisimple _)
    (C.J.levi.i ≫ (M.innerIso y).inv) (C.J.ambient.i ≫ (G.innerIso (rationalPoints.map D.j y)).inv)
    (conjugateRepresented C.J.levi y rfl)
    (conjugateRepresented C.J.ambient _ (D.point_conj y C.J.s).symm)
    (conjugateEmbedding C.J y) (conjugateUnipotent C.J y)
    (conjugateJordan C.J y h)

/-- Use the data at `r p` to calculate at `p` via the specified conjugator.
All measures and heights at `p` are retained. -/
def RealJData.transportCorrections [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] (X : RealJData D R a) (r y : rationalPoints M → rationalPoints M)
    (h : ∀ p, (rationalTwist τ).conj (y p) (r p) = p) : RealJData D R a :=
  { X with correction := fun p => (X.correction (r p)).conjugate (y p) (h p) }

#check RealJData.transportCorrections

end Langlands.Stabilization.Local.WeightedReal
