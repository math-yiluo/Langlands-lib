import Langlands.Endoscopy.Weighted.WeightedPointFibres

/-! # Chamber points from individual masses in the twisted quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open Langlands.GroupoidCardinality GMFamily
open scoped CategoryTheory.MonObj Classical
universe u w x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 15000

namespace TwistAverage
variable {S : Type*} [AddCommGroup S] [Fintype S]
  (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] (idx : Classes k G ≃* Multiplicative S)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  (a : SchemeAction G.toGrp X)

/-- Objects of the twisted quotient with one value of an invariant label.
The neutral order is included, but the number of twist classes is left outside. -/
def labelledMass {I : Type*} (p : Weight (SchemeTwists k G a) I) (z : I) : ℂ :=
  (neutralOrder k G k : ℂ) *
    weightedCard (schemeAverage.{u,0} k G X a).2.choose_spec.choose (indicator p z)

variable {T : S → Type*} [∀ l, Fintype (T l)] (w : Weight (SchemeTwists k G a) (Σ l, T l))

/-- Restriction of the geometric point groupoid to the labels at a fixed twist. -/
def labelledPoints (l : S) : PointFibres.{u,u} (T l) :=
  PointFibres.slice (schemeAverage.{u,0} k G X a).2.choose_spec.choose w
    (Nat.card S * neutralOrder k G k) l

omit [AddCommGroup S] [Fintype S] [∀ l, Fintype (T l)] in
theorem labelledPoints_mass (l : S) (p : T l) :
    (labelledPoints k G a w l).mass p = (Nat.card S : ℂ) * labelledMass k G a w ⟨l,p⟩ := by
  rw [labelledPoints, PointFibres.slice_mass, Nat.cast_mul, mul_assoc]
  rfl

theorem labelledPoints_counts (hw : PointFibres.first w = indexWeight k G idx a)
    (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G)) :
    FixedCounts (fun l => (labelledPoints k G a w l).card) k G a
      (idx.toMonoidHom.comp (classMap k G)) s := by
  let := geometricAction k G a
  intro b
  have hb : Langlands.GroupTheory.twistClass (geometricFrobeniusOnPoints k G.toGrp) (s b) =
      classMap k G b := congrArg (classMap k G) (hs b)
  rw [fixed_card k G idx a, hb]
  simp only [labelledPoints, PointFibres.slice_card, hw, Nat.cast_mul, classMass,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [IsSeparated X.hom] (j : PadicAlgCl ℓ ≃+* ℂ)
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,x,y} V} (A : B.ChamberCells R)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(V ⊓ Lᗮ)) [DiscreteTopology Γ]
  (i : B.C → S) (ξ : ↥(V ⊓ Lᗮ))

/-- The twist and the hit of each object, with the mass of each hit fixed by its cell. -/
structure HitLabelling (b : ℂ) (q r : ℕ) where
  label : Weight (SchemeTwists k G a) (Σ l, A.Index L Q Γ i ξ l)
  twist : PointFibres.first label = indexWeight k G idx a
  mass : ∀ l (p : A.Index L Q Γ i ξ l),
    labelledMass k G a label ⟨l,p⟩ = b * (q : ℂ) ^ r * A.mass p.1.val p.2.1

theorem points_of_masses (b : ℂ) (q r : ℕ) (h : HitLabelling k G idx a A L Q Γ i ξ b q r) :
    ∃ Y : A.TwistedPoints.{u,u} L Q Γ i 1 (b * Nat.card S) q r ξ,
      Y.trace 1 = j (stableTrace ℓ k G a) := by
  let f := fun l => (labelledPoints k G a h.label l).card
  obtain ⟨s,hs⟩ := (pointComponents k G).1.hasRightInverse
  have hc := labelledPoints_counts k G idx a h.label h.twist s hs
  refine ⟨⟨coefficient f, labelledPoints k G a h.label, evaluate f, ?_⟩,
    stable f ℓ k G a j _ (idx.surjective.comp (classMap_surjective k G)) s hs hc⟩
  intro l p
  rw [labelledPoints_mass, h.mass, HeightBlock.ChamberCells.residual, AddChar.one_apply, one_mul]
  ring

end TwistAverage

namespace InvariantCut
open Nonstandard CentralProjection RootInduction

/-- It suffices to label the quotient separately for every general parameter,
with the desired property of its stable trace. -/
theorem based_of_masses {Δ : Type*} [Group Δ] {D : BasedDatum} {σ : Δ →* D.datum.Aut}
    {M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ M}
    {T : LeviRootRow (h.fixedSpaces e) ⊤} {B : LeviBlock.{w,x,y} T}
    {A : B.Cells} (P : parabolics T.R ((h.fixedSpaces e).flat ⊥))
    (Λ : Submodule ℤ ↥((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat ⊤)ᗮ))
    {S : Type x} [AddCommGroup S] (i : B.block.C → S)
    (b : ℂ) (r : ℕ) (F : ℂ → Prop)
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (j : PadicAlgCl ℓ ≃+* ℂ)
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (idx : TwistAverage.Classes k G ≃* Multiplicative S)
    (hΛ : HasLatticeBasis Λ)
    (hc : ∀ v₀, InGeneralPosition e T ⊤ v₀ →
      ∃ (Z : Over (Spec (.of k))) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
        (_ : IsSeparated Z.hom) (a : SchemeAction G.toGrp Z),
        Nonempty (TwistAverage.HitLabelling k G idx a (A.based P)
          ((h.fixedSpaces e).flat ⊤) ∅ Λ.toAddSubgroup i
            (((h.fixedSpaces e).relative ⊤).orthogonalProjectionOnto v₀) b (Nat.card k) r) ∧
        F (j (stableTrace ℓ k G a))) :
    BasedCounts.{u,u} A ⊤ Λ (b * Nat.card S) (Nat.card k) r (Nat.card S) F := by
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
  intro v₀ hv
  obtain ⟨Z, hZ, hq, hs, a, ⟨lab⟩, ht⟩ := hc v₀ hv
  obtain ⟨Y,hY⟩ := TwistAverage.points_of_masses k G idx a ℓ j _ _ _ _ _ _ _ _ _ lab
  exact ⟨Y, hY.symm ▸ ht⟩

end InvariantCut
end Langlands.Endoscopy.Weighted
