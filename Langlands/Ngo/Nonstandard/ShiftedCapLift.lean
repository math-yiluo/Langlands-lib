import Langlands.Ngo.Nonstandard.ShiftedBoundary
import Langlands.Ngo.Nonstandard.DerivedProjector
import Langlands.Ngo.Nonstandard.CapProductModel

/-! # Lifting cap operators on a retract with shifted local boundary tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum TensorProduct

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A H C : Db ℓ X} {x : X} {k : ℤ}
    {F : allSupports h C → ℤ → Heart ℓ X}
    {s : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C)}
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- A strict local model of the boundary test at a point. The common degree
of the pullbacks may depend on the point. -/
def HasShiftedCapChart (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (x : X) (k : ℤ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (g : Spec (.of R) ⟶ X)
    (_ : HasFiniteBiproducts (Heart ℓ (Spec (.of R)))),
    g (closedPoint R) = x ∧ (g.residueFieldMap (closedPoint R)).hom.IsIntegral ∧
    HasShiftedBoundary h C g k

/-- Lift a class for the action on the summand itself. The common degree and
orthogonality in `SupportCapLift` come from the same shifted boundary test. -/
theorem HasShiftedBoundary.support [TopologicalSpace.NoetherianSpace Y]
    [HasFiniteBiproducts (Heart ℓ Y)] {g : Y ⟶ X} {y : Y}
    (test : HasShiftedBoundary h C g k) (hx : g y = x) (hy : (g.residueFieldMap y).hom.IsIntegral)
    (lifts : derivedCap.HasCapLiftsAt ℓ Y y) (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (e : Retract C A)
    (hs : ∀ t, IsSupportSummand h C t.val (F t) (s t))
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)] (c : H ⊗ C ⟶ C)
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    SupportCapLift ℓ C (fun n => (perverseCohomology ℓ X h n).obj C) F x V := by
  subst x
  let θ := capSections.residueIso ℓ g y hy
  have ht := capSections.PullsGerms.tensors (capSections.residueIso_pullsGerms ℓ g y hy)
  intro v
  obtain ⟨u, hu⟩ := gen v
  obtain ⟨a, ha⟩ := (lifts ((pull ℓ g).obj H)).1.2 ((compareStalk ℓ g θ (-1)).hom.app H u)
  refine ⟨Y, inferInstance, g, y, rfl, θ, k, capGenerator ℓ (pullCapAction ℓ g c) a,
    test.degree len degrees e, ?_, fun t w htw n => test.orthogonal len degrees e hs t w htw n _⟩
  intro m z
  exact (hu _).symm.trans (derivedCap.local_of g θ c ht (derivedCap.preservesPairing g c)
    u a ha m z)

/-- Descend the exterior algebra action via the commuting projector, then
lift the restricted derived action on the strict local model. -/
theorem HasCapProductModel.shifted {c : H ⊗ A ⟶ A} [Module.Finite (PadicAlgCl ℓ) V]
    {q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
    (model : HasCapProductModel c x q) (chart : HasShiftedCapChart h C x k)
    (strict : StrictLocalCapStatement.{u}) (prod : StalkProductActionStatement.{u})
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) (he : H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i))
    (hs : ∀ t, IsSupportSummand h C t.val (F t) (s t)) :
    let R := ExteriorAlgebra (PadicAlgCl ℓ) V
    let T := stalkTotal ℓ C x
    ∃ (_ : Module R (stalkTotal ℓ A x)) (_ : Module R T),
      IsScalarTower (PadicAlgCl ℓ) R (stalkTotal ℓ A x) ∧ IsScalarTower (PadicAlgCl ℓ) R T ∧
      Module.Free R T ∧ (∀ (a : R) w, stalkTotalMap ℓ x e.i (a • w) = a • stalkTotalMap ℓ x e.i w) ∧
      (∀ v : V, ∃ u, q u = v ∧ ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) ∧
      SupportCapLift ℓ C (fun n => (perverseCohomology ℓ X h n).obj C) F x V := by
  intro R T
  obtain ⟨P, E, _, _, _, _, _, _, _, _, _, i, p, left, comm, lifts⟩ := model
  obtain ⟨act, tower, hi, -⟩ := exteriorAction_of_projector i p left comm
  have gen (v : V) : ∃ u, q u = v ∧ ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w := by
    obtain ⟨u, hu, eq⟩ := lifts v
    exact ⟨u, hu, fun w => left.injective ((eq w).trans (hi _ w).symm)⟩
  have data : IsCapProduct ℓ A x V :=
    ⟨P, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, i, p, left, comm, fun v => hi (ExteriorAlgebra.ι _ v)⟩
  have plain (v : V) : ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w := by
    obtain ⟨u, -, hu⟩ := gen v
    exact ⟨u, hu⟩
  obtain ⟨_, act', tower', free, inc, -⟩ := derivedCap.free c e he plain data prod
  refine ⟨act, act', tower, tower', free, inc, gen, ?_⟩
  obtain ⟨S, _, _, _, g, _, hx, hy, test⟩ := chart
  apply test.support hx hy (derivedCap.HasCapLiftsAt.strict strict ℓ S) len degrees e hs
    (derivedCap.restrict c e)
  intro v
  obtain ⟨u, hu⟩ := plain v
  exact ⟨u, derivedCap.restrict_smul c e he inc v u hu⟩

end Langlands.Ngo.Nonstandard
