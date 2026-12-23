import Langlands.Ngo.Nonstandard.PointedSupport
import Langlands.Ngo.Support.ProperCeiling
import Langlands.Ngo.Support.SupportSplitting
import Langlands.Geometry.Perverse.SmoothPurityProof

/-! # Stable support on a pointed chart from a proper model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime]
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {U B Y : Scheme.{u}}

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

/-- The action data tested at generic points on a pointed chart. The lifts
need only give the prescribed actions on perverse degrees and ordinary top.
The lisse and free action conditions concern the corrected trivial projector. -/
def HasPointedAction (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (s d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (b : (geometricFiberOver X).left ⟶ B)
    (j : U ⟶ (geometricFiberOver X).left) : Prop :=
  let S := geometricFiberOver X
  let A := D.geometricTotal
  letI := Fintype.ofFinite D.Γ
  EquivariantReflection ℓ h A s d (D.geometricAction h) ∧
    ∃ (φ : D.Γ → End A) (τ : D.Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd A (φ g) = D.geometricAction h n g) ∧
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ g) = τ g) ∧
    let e := characterAverage ℓ S 1 φ
    ∀ (C : Db ℓ S.left) (r : Retract C A) (m : ℕ),
      End.of (r.r ≫ r.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
      ProEtale.IsLocallyFree (coeff ℓ S.left) ((ordinary ℓ S.left (2 * (d : ℤ))).obj C) ∧
      PointedFreeAction h C d p Δ b j

/-- A proper model with smooth source gives the ceiling and the required
splitting for the stable comparison. The geometric total can itself be a
retract of the geometric direct image. -/
theorem hasStableSupportGeometry_of_proper (D : PerverseAction.{u,v} ℓ X)
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u})
    {M : Over (Spec (.of k))} [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (dim : ℕ) [SmoothOfRelativeDimension dim M.hom]
    (f : M ⟶ X) [IsProper f.left] (r : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ)
    {s d : ℕ} (bound : ∀ x : X.left, topologicalKrullDim (f.left.fiber x) ≤ (d : ℕ∞))
    [IrreducibleSpace (geometricFiberOver X).left]
    (hdim : topologicalKrullDim (geometricFiberOver X).left = (s : ℕ∞))
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {V : B.Opens}
    {b : (geometricFiberOver X).left ⟶ B} [Flat b]
    {j : U ⟶ (geometricFiberOver X).left} [IsOpenImmersion j]
    (good : IsGoodOpen p Δ V) (maps : Set.range (j ≫ b).base ⊆ V)
    (loci : HasDeltaLoci B (fun x => deltaAtPoint Y Δ (p x)))
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0)
    (action : D.HasPointedAction h s d p Δ b j) :
    let F := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let A := (pull ℓ X.hom.geometricFiberProj).obj F
    FilteredPerverseCohomology ι X F → SplitPerverseDegrees ℓ h A →
    Nonempty (Retract D.geometricTotal A) → D.HasStableSupportGeometry j := by
  intro F A filtered degrees model
  obtain ⟨a⟩ := model
  let S := geometricFiberOver X
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hceil : OrdinaryCeiling ℓ A d :=
    (ceiling ℓ k M X f r d bound).2 S.left X.hom.geometricFiberProj
  have hsplit := (split k ℓ M X f r ι (smoothPurity k ℓ ι M dim).2.1 filtered).2.2
  let := Fintype.ofFinite D.Γ
  obtain ⟨refl, φ, τ, hφ, hτ, test⟩ := action
  refine ⟨h, s, d, pointedDefect p Δ b, φ, τ, hdim, goodDefectBound_of_pointed good maps,
    ?_, refl, hφ, hτ, ?_⟩
  · intro n hn
    exact IsZero.of_epi_eq_zero (a.map (ordinary ℓ S.left n)).r ((hceil n hn).eq_zero_of_src _)
  · intro e C q m he real
    obtain ⟨top, free⟩ := test C q m he real
    exact ⟨(hsplit C ⟨q.trans a⟩).2 degrees, top,
      free.supportGeometryMeeting loci geom hE Fact.out S.hom hdim⟩

end PerverseAction
end Langlands.Ngo.Nonstandard
