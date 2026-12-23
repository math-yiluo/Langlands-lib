import Langlands.Ngo.Nonstandard.PointedCapTransport
import Langlands.Ngo.Nonstandard.StableTopFiber

/-! # Stable support geometry from the pointed cap data -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {U B Y : Scheme.{u}}

section Chart

variable {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]

/-- Cap data on the total stalks at the generic points of the supports
meeting the open. The comparison on strict pairs only concerns the
corresponding blocks in common perverse coordinates. -/
def HasPointedCaps (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ x z δ, SupportParameters h C p Δ r j x z δ → (∀ i, IsGenericPoint (x i) i.val) →
    ∀ (F : allSupports h C → ℤ → Heart ℓ X) (s : ∀ t n, Retract (F t n) (P n)),
      (∀ t, IsSupportSummand h C t.val (F t) (s t)) →
      ∃ (V : meetingSupports h C j → Type (u+1))
        (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (PadicAlgCl ℓ) (V i))
        (_ : ∀ i, Module.Finite (PadicAlgCl ℓ) (V i)),
        let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
        let H := fun i => stalkTotal ℓ C (x i)
        ∃ (_ : ∀ i, Module (E i) (H i)),
          (∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (H i)) ∧
          (∀ i, Module.Free (E i) (H i)) ∧
          (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) ∧
          (∀ i, SupportCapLift ℓ C P F (x i) (V i)) ∧
          PointedCapTransport.{u,w,z} h C j x z F s V

/-- Obtain the parameters and partition from the geometry of supports and
semisimplicity before applying the filtration. -/
theorem HasPointedCaps.free {h : HasMiddleCut ℓ X 0} {C A : Db ℓ X} {d b : ℕ}
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X} [IsOpenImmersion j]
    (data : HasPointedCaps.{u,w,z} h C d p Δ r j)
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (geom : SupportGeometryStatement.{u}) {K : Type u} [Field K]
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X = (b : ℕ∞)) (degrees : SplitPerverseDegrees ℓ h A)
    (c : Retract C A) (van : VanishingSteps ℓ X h C)
    (loci : HasDeltaLoci B (fun y => deltaAtPoint Y Δ (p y))) : PointedFreeAction h C d p Δ r j := by
  obtain ⟨x, dim, δ, par, gen⟩ := exists_supportParameters (j := j) h C r loci geom hK hne a hdim
  obtain ⟨F, s, hs⟩ := exists_supportSummands (finiteLength K hK ℓ hne X a) degrees c
  let T := fun t : allSupports h C => F t.val
  let q := fun t : allSupports h C => s t.val
  obtain ⟨V, _, _, _, _, tower, free, rank, lifts, transport⟩ :=
    data x dim δ par gen T q (fun t => hs t.val)
  exact pointedFreeAction_of_transport cap filtration geom hK hne a hdim degrees c van loci
    par gen (F := T) (s := q) (fun t => hs t.val) d V rank lifts transport

end Chart

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Combine the component trace on the top with the cap filtration on
the corrected stable summands of a geometric retract of a proper model. -/
theorem hasStableSupportGeometry_of_caps (D : PerverseAction.{u,v} ℓ X)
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
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u}) :
    let F := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let A := (pull ℓ X.hom.geometricFiberProj).obj F
    FilteredPerverseCohomology ι X F → SplitPerverseDegrees ℓ h A →
    Nonempty (Retract D.geometricTotal A) →
    let S := geometricFiberOver X
    let H := D.geometricTotal
    let _ := Fintype.ofFinite D.Γ
    EquivariantReflection ℓ h H s d (D.geometricAction h) →
    ∀ (φ : D.Γ → End H) (τ : D.Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj H)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd H (φ g) = D.geometricAction h n g) →
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd H (φ g) = τ g) →
    ∀ tr, HasFiberOrbitTrace τ tr →
    let e := characterAverage ℓ S 1 φ
    (∀ (C : Db ℓ S.left) (q : Retract C H) (m : ℕ),
      End.of (q.r ≫ q.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 H C d (D.geometricAction h) τ →
      HasPointedCaps.{u,w,z} h C d p Δ b j) → D.HasStableSupportGeometry j := by
  intro F A filtered degrees model S H inst reflection φ τ hφ hτ tr trace e data
  refine D.hasStableSupportGeometry_of_proper ceiling split geom dim f r ι bound hdim
    good maps loci h ?_ filtered degrees model
  refine D.hasPointedAction_of_fibers h s d p Δ b j reflection φ τ hφ hτ tr trace ?_
  intro C q m he real
  obtain ⟨a⟩ := model
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hsplit := (split k ℓ M X f r ι (smoothPurity k ℓ ι M dim).2.1 filtered).2.2
  exact (data C q m he real).free cap filtration geom hE Fact.out S.hom hdim degrees (q.trans a)
    (hsplit C ⟨q.trans a⟩).1 loci

end PerverseAction
end Langlands.Ngo.Nonstandard
