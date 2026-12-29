import Langlands.Ngo.Nonstandard.ShiftedPointedCaps

/-! # Shifted local tests on the geometric total for stable support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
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

/-- Product and boundary tests at the points of the chosen open before
passing to a summand. -/
def HasAmbientCapFibers (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (j : U ⟶ X) : Prop :=
  ∀ x ∈ Set.range j.base,
    (∀ z : ℕ, topologicalKrullDim (closure ({x} : Set X)) = (z : ℕ∞) →
      HasShiftedCapChart h A x (-(z : ℤ))) ∧
    ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
      (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V),
      IsRadicalProjection ω x q ∧ HasCapProductModel c x q

/-- Every simple tested for a retract is also tested for the ambient complex. -/
theorem HasShiftedCapChart.retract {x : X} {k : ℤ}
    (chart : HasShiftedCapChart h A x k) (q : Retract C A) : HasShiftedCapChart h C x k := by
  obtain ⟨R, _, _, _, g, _, hx, hi, tests⟩ := chart
  refine ⟨R, inferInstance, inferInstance, inferInstance, g, inferInstance, hx, hi, ?_⟩
  intro T _ ht
  obtain ⟨n, ⟨e⟩⟩ := ht
  exact tests T ⟨n, ⟨e.trans (q.map (perverseCohomology ℓ X h n))⟩⟩

theorem HasAmbientCapFibers.shifted {c : H ⊗ A ⟶ A}
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)}
    (fibers : HasAmbientCapFibers h c ω j) (q : Retract C A)
    (ranks : ∀ x ∈ Set.range j.base, HasNeutralCapRanks ω d p Δ r x)
    (i : meetingSupports h C j) (x : X) (gen : IsGenericPoint x i.val) (hx : x ∈ Set.range j.base)
    (z : ℕ) (hz : topologicalKrullDim i.val = (z : ℕ∞)) :
    HasShiftedCapFiber h C c ω d p Δ r x z := by
  obtain ⟨chart, model⟩ := fibers x hx
  exact ⟨ranks x hx, (chart z (by rw [gen.def, hz])).retract q, model⟩

end Ambient

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Tests on strict pairs are taken on the corrected stable summands. The
single-point tests and polarization are taken on the total complex. -/
def HasStableColumnAction (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (d : ℕ)
    (j : U ⟶ (geometricFiberOver X).left) (φ : D.Γ → End D.geometricTotal)
    (τ : D.Γ →* End ((ordinary ℓ (geometricFiberOver X).left (2 * (d : ℤ))).obj
      D.geometricTotal)) {H : Db ℓ (geometricFiberOver X).left} (c : H ⊗ D.geometricTotal ⟶ D.geometricTotal)
    (ω : CondensedQbarPairing ℓ (geometricFiberOver X).left
      ((ordinary ℓ (geometricFiberOver X).left (-1)).obj H)) : Prop :=
  let S := geometricFiberOver X
  let A := D.geometricTotal
  let _ := Fintype.ofFinite D.Γ
  let e := characterAverage ℓ S 1 φ
  IsAlternatingCoefficientPairing ℓ S.left _ ω ∧ HasAmbientCapFibers h c ω j ∧
  (∀ g, H ◁ (φ g).asHom ≫ c = c ≫ (φ g).asHom) ∧
  ∀ (C : Db ℓ S.left) (q : Retract C A) (m : ℕ),
    End.of (q.r ≫ q.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
    CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
    HasSimpleColumnTests S.hom h c q ω j

/-- Stable support geometry from one derived action, with the degree shift
on the ambient simple retracts measured by the dimension of each point. -/
theorem hasStableSupportGeometry_of_shiftedCaps (D : PerverseAction.{u,v} ℓ X)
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
    (prod : StalkProductActionStatement.{u}) :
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
    ∀ {T : Db ℓ S.left} (c : T ⊗ H ⟶ H)
      (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj T)),
      D.HasStableColumnAction h d j φ τ c ω →
      (∀ x ∈ Set.range j.base, HasNeutralCapRanks ω d p Δ b x) →
      D.HasStableSupportGeometry j := by
  intro F A filtered degrees model S H inst reflection φ τ hφ hτ tr trace T c ω data ranks
  refine hasStableSupportGeometry_of_caps.{u,v,u,u} D ceiling split geom dim f r ι bound hdim
    good maps loci h cap filtration filtered degrees model reflection φ τ hφ hτ tr trace ?_
  intro C q m he real
  obtain ⟨hω, fibers, symm, models⟩ := data
  obtain ⟨a⟩ := model
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have tests := models C q m he real
  have hsplit := (split k ℓ M X f r ι (smoothPurity k ℓ ι M dim).2.1 filtered).2.2
  have van := (hsplit C ⟨q.trans a⟩).1
  have deg := splitPerverseDegrees_retract degrees a
  have cols := tests.weighted hE Fact.out cap deg van
  exact cols.shiftedPointed inv hω (fibers.shifted q ranks) strict prod hE Fact.out S.hom deg
    (corrected_capEnd S c 1 φ symm q m he)

end PerverseAction
end Langlands.Ngo.Nonstandard
