import Langlands.Ngo.Nonstandard.StrictStratum
import Langlands.Ngo.Nonstandard.StableProductGeometry

/-! # Stable support from geometric fibres and simple column tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum TensorProduct ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {U B Y : Scheme.{u}}

section Ambient
variable {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
variable {H A C : Db ℓ X} {h : HasMiddleCut ℓ X 0}
    {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}

/-- Compute quotient coordinates from the geometric fibres and use the
local generic endomorphism criterion on strictly nested supports. -/
theorem HasWeightedGenericColumns.ambient {Γ : Type v} {K : Type u} [Field K]
    {c : H ⊗ A ⟶ A} {e : Retract C A}
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)}
    (data : HasWeightedGenericColumns h c e ω j) (inv : DeltaExtensionInvariant Y Δ)
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω)
    (fibers : ∀ i : meetingSupports h C j, ∀ x, IsGenericPoint x i.val → x ∈ Set.range j.base →
      HasGeometricCapFiber c ω d p Δ r x)
    (strict : StrictLocalCapStatement.{u})
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
    (degrees : SplitPerverseDegrees ℓ h A) (φ : Γ → End A)
    (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) :
    HasAmbientPointedCaps.{u,v,u,u} h φ e d p Δ r j := by
  intro x z δ par gen
  have atPt (i) := fibers i (x i) (gen i) (par i).1.2
  choose V add mod q hq prod using fun i => (atPt i).2.2
  have coord (i) := (atPt i).1.coordinates π hne inv hω (par i).2.2.1 (hq i)
  choose act hs using fun i => (prod i).equivariant (atPt i).2.1 φ symm
  let towerA := fun i => (hs i).1
  refine ⟨V, add, mod, fun i => (coord i).1, act, fun i => (hs i).1, fun i => (coord i).2.1,
    fun i => (hs i).2.1, fun i => (hs i).2.2.1, ?_⟩
  intro actions towers inc _ F s sums
  have models (i t : meetingSupports h C j) (hit : i < t) :=
    data i t hit (x i) (x t) (gen i) (gen t) (z t) (par t).2.1
      (F (ambientSupport t)) (s (ambientSupport t)) (sums (ambientSupport t))
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  have wt (a b) (sum : PerverseSum ℓ C P a b) (i t : meetingSupports h C j) (hit : i < t)
      (l : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x t) (-k))
      (hl : StalkRowCoordinates ℓ C P a b (x t) l) :
      HasWeightedAffineModel e (s (ambientSupport t)) l (z t) (q t) (derivedCap c (x t)) := by
    obtain ⟨W, _, _, w, hw, model⟩ := (models i t hit).2 a b sum l hl
    exact model.changeProjection hω hw (hq t)
  refine PointedCapTransport.of_germs hK hne π degrees e gen sums V q
    (fun i => derivedCap c (x i)) (fun i => (coord i).2.2.polarized hω)
    (fun i => derivedCap.germs c (x i)) (fun i => (hs i).2.2.2) inc wt ?_
  intro _ E R a b sum l hl rowActions rowTowers blocks lower i t hit
  exact (models i t hit).1.localCaps hω (coord i).2.2 (coord t).2.2 strict (hl i) (hl t)
    (hs i).2.2.2 (hs t).2.2.2 (inc i) (inc t)
    (blocks i (ambientSupport t)) (blocks t (ambientSupport t))
    (wt a b sum i t hit (l t) (hl t)).kills

end Ambient

section Pointed
variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left]
    {H A C : Db ℓ S.left} {c : H ⊗ A ⟶ A} {q : Retract C A}
    {h : HasMiddleCut ℓ S.left 0} {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y}
    {r : S.left ⟶ B} {j : U ⟶ S.left}

/-- Use the projector itself as the sole endomorphism in the local lifting
argument. No group law for the projector is used. -/
theorem HasWeightedGenericColumns.pointed
    {ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H)}
    (data : HasWeightedGenericColumns h c q ω j) (inv : DeltaExtensionInvariant Y Δ)
    (hω : IsAlternatingCoefficientPairing ℓ S.left _ ω)
    (fibers : ∀ i : meetingSupports h C j, ∀ x, IsGenericPoint x i.val → x ∈ Set.range j.base →
      HasGeometricCapFiber c ω d p Δ r x)
    (strict : StrictLocalCapStatement.{u})
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (split : SplitLengthStatement.{u+2,u+1}) (hK : IsFiniteOrGeometric K)
    (degrees : SplitPerverseDegrees ℓ h A) (comm : H ◁ (q.r ≫ q.i) ≫ c = c ≫ (q.r ≫ q.i)) :
    HasPointedCaps.{u,u,u} h C d p Δ r j := by
  let φ : Unit → End A := fun _ => End.of (q.r ≫ q.i)
  have amb := data.ambient inv hω fibers strict hK Fact.out S.hom degrees φ (fun _ => comm.symm)
  refine amb.pointed prod lift split hK degrees ?_
  intro x V add mod fin F R T act tower finite free commutes _
  exact freeInducedAction_of_projector prod q (commutes ())

end Pointed

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- One equivariant derived cap map on the geometric total, with product
and specialization comparisons for the corrected stable summands. -/
def HasStableGeometricCaps (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (b : (geometricFiberOver X).left ⟶ B)
    (j : U ⟶ (geometricFiberOver X).left) (φ : D.Γ → End D.geometricTotal)
    (τ : D.Γ →* End ((ordinary ℓ (geometricFiberOver X).left (2 * (d : ℤ))).obj
      D.geometricTotal)) : Prop :=
  let S := geometricFiberOver X
  let A := D.geometricTotal
  let _ := Fintype.ofFinite D.Γ
  let e := characterAverage ℓ S 1 φ
  ∃ (H : Db ℓ S.left) (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H)),
    IsAlternatingCoefficientPairing ℓ S.left _ ω ∧
    (∀ g, H ◁ (φ g).asHom ≫ c = c ≫ (φ g).asHom) ∧
    ∀ (C : Db ℓ S.left) (q : Retract C A) (m : ℕ),
      End.of (q.r ≫ q.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
      (∀ i : meetingSupports h C j, ∀ x, IsGenericPoint x i.val → x ∈ Set.range j.base →
        HasGeometricCapFiber c ω d p Δ b x) ∧ HasSimpleColumnTests S.hom h c q ω j

/-- Deduce the pointed stable support geometry from a proper model,
geometric cap fibres and boundary tests on simple retracts. -/
theorem hasStableSupportGeometry_of_geometricCaps (D : PerverseAction.{u,v} ℓ X)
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
    (inv : DeltaExtensionInvariant Y Δ) (strict : StrictLocalCapStatement.{u})
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0)
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (len : SplitLengthStatement.{u+2,u+1}) :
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
    ∀ tr, HasFiberOrbitTrace τ tr → D.HasStableGeometricCaps h d p Δ b j φ τ →
      D.HasStableSupportGeometry j := by
  intro F A filtered degrees model S H inst reflection φ τ hφ hτ tr trace data
  refine hasStableSupportGeometry_of_caps.{u,v,u,u} D ceiling split geom dim f r ι bound hdim
    good maps loci h cap filtration filtered degrees model reflection φ τ hφ hτ tr trace ?_
  intro C q m he real
  obtain ⟨a⟩ := model
  obtain ⟨T, c, ω, hω, symm, models⟩ := data
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨fibers, tests⟩ := models C q m he real
  have hsplit := (split k ℓ M X f r ι (smoothPurity k ℓ ι M dim).2.1 filtered).2.2
  have van := (hsplit C ⟨q.trans a⟩).1
  have deg := splitPerverseDegrees_retract degrees a
  have cols := tests.weighted hE Fact.out cap deg van
  exact cols.pointed inv hω fibers strict prod lift len hE deg
    (corrected_capEnd S c 1 φ symm q m he)

end PerverseAction
end Langlands.Ngo.Nonstandard
