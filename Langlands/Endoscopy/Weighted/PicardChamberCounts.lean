import Langlands.Endoscopy.Weighted.GlobalTwistFibres
import Langlands.Endoscopy.Weighted.PicardDegreeTwists

/-! # Chamber counts for a degree-zero Picard quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.Ngo.Nonstandard Langlands.Ngo.Hitchin
open GMFamily Nonstandard ToralMonodromy CentralProjection RootInduction
open scoped Classical
universe v u w x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 16000

namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ M}
  {T : LeviRootRow (h.fixedSpaces e) ⊤} {B : LeviBlock.{w,x,y} T}
  {A : B.Cells} (H : A.UnitCoeffLabels) (P : parabolics T.R ((h.fixedSpaces e).flat ⊥))
  (Λ : Submodule ℤ ↥((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat ⊤)ᗮ))
  {S : Type x} [AddCommGroup S] (i : B.block.C → S)
  (c : ℂ) (vol : ℝ) (r : ℕ) (F : ℂ → Prop)
  (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (j : PadicAlgCl ℓ ≃+* ℂ)
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  (idx : TwistAverage.Classes k G ≃* Multiplicative S)

/-- At each general position give a scheme action with the indicated quotient,
residual mass and property of its stable trace. -/
def QuotientCounts : Prop :=
  ∀ v₀, InGeneralPosition e T ⊤ v₀ →
    ∃ (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
      (_ : IsSeparated Z.hom) (a : SchemeAction G.toGrp Z)
      (W : Type y) (_ : Category.{v} W) (hw : GroupoidCardinality.IsFinite W),
      TwistAverage.Decomposes k G idx a
        (TwistAverage.tags H P ((h.fixedSpaces e).flat ⊤) ∅ Λ.toAddSubgroup i
          (((h.fixedSpaces e).relative ⊤).orthogonalProjectionOnto v₀)) W ∧
      (neutralOrder k G k : ℂ) * stableCard hw =
        c * (vol : ℂ) * (Nat.card k : ℂ) ^ r * H.factor ∧
      F (j (stableTrace ℓ k G a))

variable {H P Λ i c vol r F k ℓ j G idx}

theorem QuotientCounts.based (hc : QuotientCounts.{v} H P Λ i c vol r F k ℓ j G idx)
    (hΛ : HasLatticeBasis Λ) :
    BasedCounts.{y,v} A ⊤ Λ (c * Nat.card S * vol) (Nat.card k) r (Nat.card S) F := by
  have hQ : ∅ ∈ faces T.R ((h.fixedSpaces e).flat ⊥) :=
    mem_faces_iff.mpr ⟨0, Submodule.zero_mem _, by ext u; simp [posSet]⟩
  have he : faceSpace T.R ((h.fixedSpaces e).flat ⊥) ∅ = (h.fixedSpaces e).flat ⊤ := by
    rw [faceSpace_eq_centralSpace T.root T.levi hQ, leviRoots_empty, T.center]
  have := TwistAverage.finite_classes k G
  have : Finite S := Finite.of_surjective _ (Multiplicative.toAdd.surjective.comp
    (show Function.Surjective idx from idx.surjective))
  let := Fintype.ofFinite S
  let disc : DiscreteTopology Λ.toAddSubgroup := hΛ.discrete
  refine ⟨P, ∅, hQ, he, S, inferInstance, inferInstance, i, 1, rfl, ?_⟩
  intro v₀ hη
  obtain ⟨Z, hZ, hq, hs, a, W, hw, hf, hd, hn, ht⟩ := hc v₀ hη
  obtain ⟨Y, hY⟩ := TwistAverage.points_of_decomposition k G idx a ℓ j H P
    ((h.fixedSpaces e).flat ⊤) ∅ Λ.toAddSubgroup i _
    (c * Nat.card S * vol) (Nat.card k) r hf (by rw [mul_assoc, hn]; ring) hd
  exact ⟨Y, hY.symm ▸ ht⟩

section Picard
variable {Base : Scheme.{u}} {s : Spec (CommRingCat.of k) ⟶ Base}
    {X : Over Base} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C (Over.mk s)} {x₀ : Over.mk s ⟶ X}
    (R : RigidifiedRepresentation X J a x₀)
    [Smooth J.X.hom] [GeometricallyConnected (markedGroup X J a x₀).X.hom] [IsAffineHom J.X.hom]
    {D₀ : BasedDatum.{_,_,x}} {Δ : Type*} [Group Δ] {m : Δ →* D₀.datum.Aut}
    (f : PicardFibre.ComponentCoordinates (J := J) (a := a) m)
    (hgen : PicardFibre.StableGenerators (x := x₀) f)
    {I U : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup U]
    {Z : CenterPresentation I D₀.Y U} (E : Z.EllipticRelations)
    (i₀ : B.block.C → LinearMap.ker (degree m))

/-- The scalar multiplying the volume and the required twist order both use
the same elliptic relation index. -/
theorem based_of_picard (heq : centerRelations D₀ m ∅ = E.equations)
    (hΛ : HasLatticeBasis Λ)
    (hc : letI := PicardFibre.quasiCompact R f
          QuotientCounts.{v} H P Λ i₀ c vol r F k ℓ j (PicardFibre.degreePicard R m)
            (PicardFibre.twistIndex R f hgen)) :
    BasedCounts.{y,v} A ⊤ Λ (c * E.order * vol) (Nat.card k) r
      ((latticeAnnihilator (latticeSaturation (Z.relations ⊥))).relIndex
        (latticeAnnihilator E.equations)) F := by
  have := PicardFibre.quasiCompact R f
  rw [E.component_index, ← card_degree_kernel m E heq]
  exact hc.based hΛ

end Picard
end InvariantCut
end Langlands.Endoscopy.Weighted
