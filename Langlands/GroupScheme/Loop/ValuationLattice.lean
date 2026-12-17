import Langlands.GroupScheme.Loop.ModelPoints
import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.GroupScheme.Loop.PicardFunctor
import Langlands.GroupScheme.Loop.MapGroup
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Valuation quotients on the local Picard group -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop
open FppfTorsor

section Law
variable {k : CommRingCat.{u}}
  (H : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
  [Smooth H.X.hom]

/-- The Picard law furnished by contracted products of torsors. -/
def picardLaw [IsAffineHom H.X.hom] [IsCommMonObj H.X] : PicardLaw H where
  group := Picard.commGroup twistedTorsorStatement H
  natural f x y := Picard.map_mul twistedTorsorStatement f x y
  loop_mul _ x y := (Picard.loop_mul_loop twistedTorsorStatement x y).symm

variable {H}

/-- The class of the framed trivial torsor as a homomorphism of groups. -/
def loopClassHom (L : PicardLaw H) (A : CommAlgCat.{u} k) :
    letI := L.group A
    (loop H).obj A →* Grassmannian H A := by
  letI := L.group A
  refine { toFun := fun x => Quotient.mk _ (ofLoop H x)
           map_one' := ?_
           map_mul' := L.loop_mul A }
  have h := L.loop_mul A 1 1
  rw [one_mul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

theorem loopClassHom_ker (L : PicardLaw H) (A : CommAlgCat.{u} k) :
    letI := L.group A
    (loopClassHom L A).ker = integral H A := by
  let := L.group A
  ext x
  rw [MonoidHom.mem_ker, ← map_one (loopClassHom L A), eq_comm]
  change Quotient.mk _ (ofLoop H (1 : (loop H).obj A)) = Quotient.mk _ (ofLoop H x) ↔ _
  rw [Quotient.eq]
  change (ofLoop H (1 : (loop H).obj A)).Rel (ofLoop H x) ↔ _
  rw [ofLoop_rel_iff, inv_one, one_mul]

theorem loopClassHom_surjective (L : PicardLaw H) (A : CommAlgCat.{u} k)
    (hc : Function.Surjective (ofCoset H A)) :
    letI := L.group A
    Function.Surjective (loopClassHom L A) := by
  intro y
  obtain ⟨c, rfl⟩ := hc y
  induction c using Quotient.inductionOn with
  | _ g => exact ⟨g, rfl⟩

end Law

variable {K : Type u} [Field K]

theorem isLoopMap_mapGroupOfTwists
    {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [Smooth J.X.hom] [Smooth H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
    (f : J ⟶ H) :
    IsLoopMap f (mapGroupOfTwists (k := CommRingCat.of K) twistedTorsorStatement f) :=
  fun _ g => extendClass_ofLoop (k := CommRingCat.of K) twistedTorsorStatement f g

private def commonQuotient {G D Λ : Type*} [Group G] [Group D] [Group Λ]
    (f : G →* D) (g : G →* Λ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : D ≃* Λ :=
  (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))

private theorem commonQuotient_apply {G D Λ : Type*} [Group G] [Group D] [Group Λ]
    (f : G →* D) (g : G →* Λ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) (x : G) :
    commonQuotient f g hf hg h (f x) = g x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hx : e (QuotientGroup.mk x) = f x := rfl
  unfold commonQuotient
  rw [MulEquiv.trans_apply, ← hx, show e.symm (e (QuotientGroup.mk x)) = _ from
    e.symm_apply_apply (QuotientGroup.mk x), MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

variable [IsAlgClosed K] {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
  (M : IntegralModel (PowerSeries K) (LaurentSeries K) T)
  [Smooth M.group.X.hom] [IsAffineHom M.group.X.hom]
  (L : PicardLaw (k := CommRingCat.of K) M.group)
  {Λ : Type*} [Group Λ] (v : rationalPoints T →* Λ)
  (hs : Function.Surjective v) (hv : v.ker = M.integralPoints)

/-- Identify geometric framed classes with any quotient of generic points
by the integral points, using its quotient map. -/
def valuationEquiv :
    letI := L.group (CommAlgCat.of K K)
    Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K) ≃* Λ := by
  letI := L.group (CommAlgCat.of K K)
  exact commonQuotient (loopClassHom L (CommAlgCat.of K K)) (loopValuation M v)
    (loopClassHom_surjective L (CommAlgCat.of K K) (fieldCosetComparison (k := CommRingCat.of K) M.group K
      (Or.inl inferInstance)).2) (loopValuation_surjective M v hs)
    ((loopClassHom_ker L (CommAlgCat.of K K)).trans (loopValuation_ker M v hv).symm)

theorem valuationEquiv_rational (x : rationalPoints T) :
    letI := L.group (CommAlgCat.of K K)
    valuationEquiv M L v hs hv
      (loopClassHom L (CommAlgCat.of K K) (rationalLoopEquiv M x)) = v x := by
  let := L.group (CommAlgCat.of K K)
  unfold valuationEquiv
  rw [commonQuotient_apply]
  exact congrArg v ((rationalLoopEquiv M).symm_apply_apply x)

/-- For a discrete geometric topology and discrete target the quotient
identification is a topological group isomorphism. -/
def valuationHomeomorph [TopologicalSpace Λ] [DiscreteTopology Λ]
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian M.group))
    (hd : @DiscreteTopology _ P.geometricTopology) :
    letI := L.group (CommAlgCat.of K K)
    letI : TopologicalSpace (Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K)) := P.geometricTopology
    Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K) ≃ₜ* Λ := by
  letI := L.group (CommAlgCat.of K K)
  letI : TopologicalSpace (Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K)) := P.geometricTopology
  letI : DiscreteTopology (Grassmannian (k := CommRingCat.of K) M.group (CommAlgCat.of K K)) := hd
  exact { valuationEquiv M L v hs hv with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

end Langlands.GroupScheme.Loop
