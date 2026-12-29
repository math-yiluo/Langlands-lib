import Langlands.Endoscopy.Weighted.FullDegreeHits
import Langlands.Endoscopy.Weighted.FullPicardDegree
import Langlands.Endoscopy.Weighted.PicardChamberCounts

/-! # Picard chamber counts from measured orbits and geometric truncations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting Langlands.Ngo.Nonstandard
open Langlands.Ngo.Hitchin GMFamily Nonstandard ToralMonodromy CentralProjection RootInduction
open scoped Classical CategoryTheory.MonObj
universe u w x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 22000

namespace PicardFibre
variable {k : Type u} [Field k] [Finite k] {Base : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ Base}
    {X : Over Base} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C (Over.mk s)} {x₀ : Over.mk s ⟶ X}
    (R : RigidifiedRepresentation X J a x₀)
    [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x₀).X.hom] [IsAffineHom J.X.hom]
    {D : BasedDatum} {Δ : Type*} [Group Δ] {m : Δ →* D.datum.Aut}
    (f : ComponentCoordinates (J := J) (a := a) m)
    {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W] [Module ℚ W]
    {Z : CenterPresentation I D.Y W} (E : Z.EllipticRelations)
    (he : centerRelations D m ∅ = E.equations) (N : I)
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Submodule ℝ V} {Φ : Finset V} {B : HeightBlock.{w,x,y} U} {A : B.ChamberCells Φ}
    {d : ℂ} (T : A.TwistedOrbits d) (P : parabolics Φ U) (L : Submodule ℝ V)
    {Γ : AddSubgroup ↥(U ⊓ Lᗮ)} (ρ : Z.saturatedImage N ≃+ Γ)
    (M : Type*) [MulAction (geometricPoints k R.group) M]
local notation "σ₀" => geometricFrobeniusOnPoints k R.group.toGrp
local notation "ι₀" => ComponentPower.points R.group (degreeOrder m)

/-- A full Picard presentation, with heights before the cut. The projected
height at the base parabolic is prescribed only at degrees in the row. -/
structure RowGluing where
  glue : T.P →* geometricPoints k R.group
  place : T.M → M
  presentation : ActionPresentation glue place
  τ : M ≃ M
  compatible : ∀ g z, τ (g • z) = (σ₀) g • τ z
  group_map : ∀ g, glue (T.σ g) = (σ₀) (glue g)
  point_map : ∀ z, place (T.τ z) = τ (place z)
  t : M → Module.Dual ℤ (fixedWeights m)
  fixed : ∀ z, t (τ z) = t z
  degree_shift : ∀ (g : geometricPoints k R.group) (z : M) (v : D.Y),
    project m v = f (picardCoordinate R g).toAdd → t (g • z) = t z + degree m (project m v)
  Y : M → parabolics Φ U → ↥(U ⊓ Lᗮ)
  base : ∀ z b, t z = RelativeDegree.toFull m E he N b → Y z P = (ρ b).val
  differences : ∀ (c : A.CellIndex) (g : geometricPoints k R.group),
    let z := g • place (T.orbits.rep c).back.point
    ∃ v ∈ A.region c.1 c.2, ∀ Q, Y z Q - Y z P = (U ⊓ Lᗮ).orthogonalProjectionOnto
      (B.H c.1 v Q.val - B.H c.1 v P.val).val

namespace RowGluing
variable {R f E he N T P L ρ M} (H : RowGluing R f E he N T P L ρ M)
  (Q : Finset V) (ξ : ↥(U ⊓ Lᗮ))

/-- Degrees lying in the row and satisfying the convex hull condition. -/
def locus : Set M := {z | H.t z ∈ (RelativeDegree.toFull m E he N).range ∧
  ξ ∈ convexHull ℝ (Set.range fun q : {q : parabolics Φ U // Q ⊆ q.val} => -H.Y z q.val)}

theorem hit_iff (hl : A.UnitCoeffLabels) (c : A.CellIndex) (g : geometricPoints k R.group) :
    let z := g • H.place (T.orbits.rep c).back.point
    z ∈ H.locus Q ξ ↔ (A.based P).FullHit L Q Γ ξ
      (fun b => RelativeDegree.toFull m E he N (ρ.symm b)) c (H.t z) := by
  intro z
  obtain ⟨v,hv,hd⟩ := H.differences c g
  constructor
  · rintro ⟨⟨b,hb⟩,hc⟩
    refine ⟨ρ b, (congrArg (RelativeDegree.toFull m E he N) (ρ.symm_apply_apply b)).trans hb, ?_⟩
    exact (A.based_hit_iff L Q Γ ξ hl P c (ρ b) v hv (H.Y z) (H.base z b hb.symm) hd).mpr hc
  · rintro ⟨b,hb,hc⟩
    have hp := H.base z (ρ.symm b) hb.symm
    rw [ρ.apply_symm_apply] at hp
    exact ⟨⟨_,hb⟩,(A.based_hit_iff L Q Γ ξ hl P c b v hv (H.Y z) hp hd).mp hc⟩

variable {S : Over (Spec (.of k))} (α : SchemeAction (degreePicard R m).toGrp S)

/-- A geometric identification of the truncated fibre, respecting the
Frobenius and the action of the degree kernel. -/
def Realizes : Prop :=
  letI := geometricAction k (degreePicard R m) α
  ∃ j : RingPoint k S (AlgebraicClosure k) → M, Function.Injective j ∧
    (∀ g z, j (g • z) = (ι₀) g • j z) ∧
    (∀ z, j (pointFrobenius k S z) = H.τ (j z)) ∧ Set.range j = H.locus Q ξ

/-- The component coordinate of the glued twist, signed for the hit convention. -/
def index : B.C → LinearMap.ker (degree m) :=
  T.classIndex H.glue ((componentEquiv R f).toMonoidHom.comp (componentProjection k R.group))
    (fun b : LinearMap.ker (degree m) => Multiplicative.ofAdd b.val)

variable [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [QuasiCompact (degreePicard R m).X.hom]

theorem labelling (hl : A.UnitCoeffLabels) (hgen : StableGenerators (x := x₀) f)
    (b : ℂ) (r : ℕ) (hn : (neutralOrder k (degreePicard R m) k : ℂ) = b * (Nat.card k : ℂ)^r * d)
    (hα : H.Realizes Q ξ α) : Nonempty (TwistAverage.HitLabelling k (degreePicard R m)
      (twistIndex R f hgen) α (A.based P) L Q Γ H.index ξ b (Nat.card k) r) := by
  let := geometricAction k (degreePicard R m) α
  obtain ⟨j,hj,ha,hfr,hcut⟩ := hα
  have hr := RelativeDegree.fullRestriction m R.group (componentEquiv R f) j H.t hj ha H.degree_shift
  let κ := (componentEquiv R f).toMonoidHom.comp (componentProjection k R.group)
  have hk : ∀ g, κ ((σ₀) g) = κ g := by
    intro g
    exact congrArg (componentEquiv R f) (projection_fixed R f hgen g)
  let u₀ := fun b : LinearMap.ker (degree m) => Multiplicative.ofAdd b.val
  have hu : Function.Injective u₀ := Multiplicative.ofAdd.injective.comp Subtype.val_injective
  refine ⟨(T.based P).fullHits L Q Γ ξ (fun a => RelativeDegree.toFull m E he N (ρ.symm a))
    ((RelativeDegree.toFull_injective m E he N).comp ρ.symm.injective)
    H.compatible H.glue H.place H.presentation H.group_map H.point_map κ hk u₀ hu k
    (degreePicard R m) (twistIndex R f hgen) α (ι₀) _ j H.t hr hfr ?_ H.fixed ?_ b _ r hn ?_⟩
  · exact ComponentPower.points_conjugate R.group (degreeOrder m)
      (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  · intro g
    rfl
  · intro c g
    rw [hcut]
    exact H.hit_iff Q ξ hl c g

end RowGluing
end PicardFibre

namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ M}
  {T : LeviRootRow (h.fixedSpaces e) ⊤} {B : LeviBlock.{w,x,y} T}
  {A : B.Cells} (hl : A.UnitCoeffLabels) (P : parabolics T.R ((h.fixedSpaces e).flat ⊥))
  (Λ : Submodule ℤ ↥((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat ⊤)ᗮ))
  (b : ℂ) (r : ℕ) (F : ℂ → Prop)
  (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (j : PadicAlgCl ℓ ≃+* ℂ)
  {Base : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ Base}
  {X : Over Base} {C : Over X.left} {J : CommGroupScheme C.left}
  {a : Parameter X C (Over.mk s)} {x₀ : Over.mk s ⟶ X}
  (R : RigidifiedRepresentation X J a x₀)
  [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x₀).X.hom] [IsAffineHom J.X.hom]
  {D₀ : BasedDatum.{_,_,x}} {Δ : Type*} [Group Δ] {m : Δ →* D₀.datum.Aut}
  (f : PicardFibre.ComponentCoordinates (J := J) (a := a) m)
  (hgen : PicardFibre.StableGenerators (x := x₀) f)
  {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W] [Module ℚ W]
  {Z : CenterPresentation I D₀.Y W} (E : Z.EllipticRelations)
  (he : centerRelations D₀ m ∅ = E.equations) (N : I) (ρ : Z.saturatedImage N ≃+ Λ.toAddSubgroup)
  {d : ℂ} (O : A.TwistedOrbits d) {Y : Type*} [MulAction (geometricPoints k R.group) Y]
  (H : PicardFibre.RowGluing R f E he N O P ((h.fixedSpaces e).flat ⊤) ρ Y)

include hl hgen in
/-- A single full presentation works for every general parameter. Only the
scheme realizing the cut and the comparison of its stable trace vary. -/
theorem based_of_orbits (hΛ : HasLatticeBasis Λ)
    (hn : (neutralOrder k (PicardFibre.degreePicard R m) k : ℂ) = b * (Nat.card k : ℂ)^r * d)
    (hc : letI := PicardFibre.quasiCompact R f
          ∀ v₀, InGeneralPosition e T ⊤ v₀ →
            ∃ (S : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
              (_ : IsSeparated S.hom) (α : SchemeAction (PicardFibre.degreePicard R m).toGrp S),
              H.Realizes ∅ (((h.fixedSpaces e).relative ⊤).orthogonalProjectionOnto v₀) α ∧
              F (j (stableTrace ℓ k (PicardFibre.degreePicard R m) α))) :
    BasedCounts.{u,u} A ⊤ Λ (b * E.order) (Nat.card k) r
      ((latticeAnnihilator (latticeSaturation (Z.relations ⊥))).relIndex
        (latticeAnnihilator E.equations)) F := by
  have := PicardFibre.quasiCompact R f
  rw [E.component_index, ← card_degree_kernel m E he]
  refine based_of_masses P Λ H.index b r F k ℓ j (PicardFibre.degreePicard R m)
    (PicardFibre.twistIndex R f hgen) hΛ ?_
  intro v₀ hv
  obtain ⟨S,hS,hq,hs,α,ha,hF⟩ := hc v₀ hv
  exact ⟨S,hS,hq,hs,α,H.labelling ∅ _ α hl hgen b r hn ha,hF⟩

end InvariantCut
end Langlands.Endoscopy.Weighted
