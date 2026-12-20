import Langlands.Ngo.Hitchin.BoundaryDisc
import Langlands.Ngo.Hitchin.CameralComponentDual
import Langlands.Ngo.Local.ComponentDualSequence

/-! # Integral loop classes and global inertia relations -/

noncomputable section
universe u w t z r
open CategoryTheory AlgebraicGeometry TopologicalSpace Multiplicative
open Representation SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Loop
open Langlands.GroupScheme.FppfTorsor Langlands.Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k : Type u} [Field k]
local notation "A" => CommAlgCat.of (CommRingCat.of k) k

section
open Local

variable (R : BasedDatum.{w,u,u}) {I : Type t} [Group I] (π : I →* R.datum.weylGroup)
  (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [Smooth G.X.hom] [IsAffineHom G.X.hom]

section
local instance residue : Algebra (PowerSeries k) k := PowerSeries.constantCoeff.toAlgebra

/-- The part of a local Picard sequence used to impose inertia relations.
The class of a loop extending to a section is the special fibre boundary
in local coinvariant coordinates. -/
def HasIntegralBoundary (val : (loop (k := CommRingCat.of k) G).obj A →*
    Multiplicative (cocharacterRep R π).Coinvariants) : Prop :=
  ∃ (B C : GrpCat.{u+1})
    (δ : RationalComponentQuotient ((GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) k)).obj G) →* B)
    (p : B →* C) (e : B ≃* Multiplicative (cocharacterRep R π).Coinvariants)
    (j : CentreTorsionEquiv R π k),
    Function.Surjective p ∧ Function.MulExact δ p ∧
      (∀ a, e (δ (reductionComponent k G a)) = val (sectionLoop G a)) ∧
      RealizesPicardDual.{w,u,t,u+1,u+1,z} R π j p e

end

/-- Extract the component sequence directly from the local geometric calculation. -/
theorem hasIntegralBoundary_of_sequence {L : Type r} [Field L] [IsAlgClosed k]
    [Algebra (LaurentSeries k) L] [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    (θ : I →* (L ≃ₐ[LaurentSeries k] L))
    {C : Type u} [CommRing C] [Algebra (PowerSeries k) C]
    (ρ : R.datum.weylGroup →* (C →ₐ[PowerSeries k] C))
    (y : LaurentSeries k ⊗[PowerSeries k] C →ₐ[LaurentSeries k] L)
    (ht : TwistedTorsorStatement.{u}) [IsCommMonObj G.X]
    {H : GroupScheme (Spec (.of (PowerSeries k)))} (d : G ⟶ H)
    (l : (loop (k := CommRingCat.of k) G).obj A →* FixedWeil.points ρ (characterAction R.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries k)) (LaurentSeries k)))
    (f : FixedWeil.points ρ (characterAction R.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries k)) (LaurentSeries k)) →*
        Multiplicative (cocharacterRep R π).Coinvariants)
    (hs : HasPicardDualSequence.{u,w,r,t,z} R θ π ρ y ht d l f) :
    HasIntegralBoundary.{u,w,t,z} R π G (f.comp l) := by
  obtain ⟨J, i, _, hJ, sJ, aJ, P, U, _, _, h⟩ := hs
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := U.geometricTopology
  obtain ⟨_, _, _, hx, hy, δ, p, hp, _, _, _, _, _, _, surj, hex, e, _, _, hsec,
    _, _, _, j, _, _, hdual⟩ := h
  exact ⟨GrpCat.of (ComponentGroup X), GrpCat.of (ComponentGroup Y),
    (componentProjection X).comp δ, componentMap p hp.continuous, e, j, surj, hex,
    hsec, hdual⟩

end

namespace NeutralKernel.Support

variable {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left} {i : J ⟶ K}
  {D : Support (X := X) K} {v : D.bad} (d : D.Disc v)
  {N : Type*} [AddCommGroup N] {I : Type t} [Group I]

/-- Compatibility of a neutral Picard calculation with a local class map.
A loop transition has the global class of any lift of its local class. -/
def Disc.ComputesLoopClasses [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (i : J ⟶ K) (ρ : Representation ℤ I N)
    (val : d.loops K →* Multiplicative ρ.Coinvariants)
    (q : N →+ picardComponents X J) : Prop :=
  ∀ (x : d.loops J) (P : FppfTorsor J.toGrp),
    IsModification d.toComplement d.toDisc (d.loopPoint J x) P →
      ∀ n, ofAdd (Coinvariants.mk ρ n) = val (targetLoop (d.map i) x) →
        q n = picardClass X J P

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [GeometricallyConnected X.hom] [IrreducibleSpace X.left] [NoetherianSpace X.left]
  [Smooth K.X.hom] [IsAffineHom K.X.hom]

attribute [local instance] Disc.smoothModel Disc.affineModel Disc.residue

/-- The class formula on the puncture identifies the two boundaries on all
lifts, without a separate choice of a neutral local model. -/
theorem Disc.boundary_eq (h : NeutralInclusion i) (ρ : Representation ℤ I N)
    (val : d.loops K →* Multiplicative ρ.Coinvariants)
    {B : Type*} [Group B]
    (δ : RationalComponentQuotient ((GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) k)).obj
      (d.model K)) →* B) (e : B ≃* Multiplicative ρ.Coinvariants)
    (hint : ∀ a, e (δ (reductionComponent k (d.model K) a)) = val (sectionLoop (d.model K) a)) :
    letI := h.affine
    letI := h.smooth
    ∀ q : N →+ picardComponents X J, d.ComputesLoopClasses i ρ val q →
    ∀ t n, ofAdd (Coinvariants.mk ρ n) = e (δ t) →
      q n = D.localBoundary h v (Additive.ofMul (D.reductionLabel v d.p d.special h t)) := by
  let := h.affine
  let := h.smooth
  intro q hq t n hn
  obtain ⟨a, x, P, ha, hx, hm, hc⟩ := d.realize h (D.reductionLabel v d.p d.special h t)
  have ht := (D.reductionLabel v d.p d.special h).injective ha
  refine (hq x P hm n ?_).trans hc
  rw [hx, ← hint, ht, hn]

/-- The full dual condition follows from the local geometric sequences and
the neutral class formula for modifications on the exceptional discs. -/
theorem dualImage_of_loops (D : Support (X := X) K) (h : NeutralInclusion i)
    (R : BasedDatum.{w,u,u}) {Θ : Type*} [Group Θ]
    (α : Θ →* R.datum.Aut) (Q : Subgroup (R.datum.weylGroup ⋊[weylAction α] Θ) ×
      Subgroup (R.datum.weylGroup ⋊[weylAction α] Θ))
    {B : Type*} (v : B → D.bad) (hv : Function.Surjective v) (d : ∀ b, D.Disc (v b))
    {I : B → Type t} [∀ b, Group (I b)] (π : ∀ b, I b →* R.datum.weylGroup)
    (inertia : Q.1 = ⨆ b, (inl.comp (π b)).range)
    (val : ∀ b, (d b).loops K →* Multiplicative (cocharacterRep R (π b)).Coinvariants)
    (hs : ∀ b, HasIntegralBoundary.{u,w,t,z} R (π b) ((d b).model K) (val b))
    (F : Type z) [Field F] [IsAlgClosed F] :
    letI := h.affine
    letI := h.smooth
    ∀ E : picardComponents X J ≃+ Coinvariants ((cameralRepresentation α).comp Q.2.subtype),
    (∀ b, (d b).ComputesLoopClasses i (cocharacterRep R (π b)) (val b) (cocharacterProjection E)) →
    let q := (h.componentMap X).comp (cocharacterProjection E)
    Function.Surjective q ∧
      {κ : Multiplicative R.Y →* Fˣ | ∃ ψ : Multiplicative (picardComponents X K) →* Fˣ,
        ψ.comp q.toMultiplicative = κ} =
        componentDualPoints (cameralRepresentation α) (cameralReflectionSubgroup α) Q := by
  let := h.affine
  let := h.smooth
  intro E hE
  unfold HasIntegralBoundary at hs
  choose H G δ p e j hs using hs
  refine D.cameralDualImage h R α Q v hv π inertia
    (fun b => D.reductionLabel (v b) (d b).p (d b).special h)
    (fun b => (D.reductionLabel (v b) (d b).p (d b).special h).surjective)
    δ p (fun b => (hs b).1) (fun b => (hs b).2.1) e j (fun b => (hs b).2.2.2) F E ?_
  intro b
  exact (d b).boundary_eq h _ (val b) (δ b) (e b) (hs b).2.2.1 _ (hE b)

end NeutralKernel.Support
end Langlands.Ngo.Hitchin
