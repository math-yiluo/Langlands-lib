import Langlands.Ngo.Nonstandard.ResidueRows
import Langlands.Ngo.Support.StalkProductAction

/-! # Cap products on common pro-étale germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

private lemma germ_restrict (x : X) (M : Modules ℓ X) {U V : X.ProEt} (f : U ⟶ V)
    (a : (residueProEtalePoint X x).fiber.obj U) :
    M.X.obj.map f.op ≫ condensedQbarGerm ℓ X x M U a =
      condensedQbarGerm ℓ X x M V ((residueProEtalePoint X x).fiber.map f a) := by
  obtain ⟨e, he⟩ := proEtaleGeometricEvaluation Ab.{u + 1} X
    (AlgebraicClosure (X.residueField x)) (geometricPoint X x)
  have h (W : X.ProEt) (c : (residueProEtalePoint X x).fiber.obj W) :
      condensedQbarGerm ℓ X x M W c = (residueProEtalePoint X x).toPresheafFiber W c M.X.obj ≫
        e.hom.app M.X ≫ (geometricFiberForgetIso ℓ X x).hom.app M := by
    symm
    rw [← Category.assoc]
    exact (congrArg (· ≫ (geometricFiberForgetIso ℓ X x).hom.app M)
      (he M.X W c.down)).trans (Category.assoc _ _ _)
  rw [h, h, ← Category.assoc, (residueProEtalePoint X x).toPresheafFiber_w]

variable [TopologicalSpace.NoetherianSpace X]

/-- Two fibre elements of possibly different modules can be evaluated at a single lift. -/
theorem exists_common_germs (x : X) (M N : Modules ℓ X)
    (v : (fiber ℓ X x).obj M) (w : (fiber ℓ X x).obj N) :
    ∃ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (p : M.X.obj.obj (op U)) (q : N.X.obj.obj (op U)),
      condensedQbarGerm ℓ X x M U a p = v ∧ condensedQbarGerm ℓ X x N U a q = w := by
  obtain ⟨U, a, p, rfl⟩ := (condensedQbarSpecialization ℓ X).1 x M v
  obtain ⟨V, b, q, rfl⟩ := (condensedQbarSpecialization ℓ X).1 x N w
  let F := (residueProEtalePoint X x).fiber
  obtain ⟨W, ⟨i, hi⟩, ⟨j, hj⟩, -⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk F U a) (Functor.elementsMk F V b)
  change F.map i W.val = a at hi
  change F.map j W.val = b at hj
  refine ⟨W.obj, W.val, M.X.obj.map i.op p, N.X.obj.map j.op q, ?_, ?_⟩
  · rw [← hi]
    exact ConcreteCategory.congr_hom (germ_restrict x M i W.val) p
  · rw [← hj]
    exact ConcreteCategory.congr_hom (germ_restrict x N j W.val) q

variable {x : X} {T : Modules ℓ X} {A C : Db ℓ X}
    {W : Type (u+1)} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A x)]
    {r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W}

/-- A cap with a class of the coefficient module is computed by a natural
biadditive pairing on sections before taking germs and passing to the quotient. -/
def HasCapOnGerms (x : X) (A : Db ℓ X) {T : Modules ℓ X} {W : Type (u+1)}
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A x)]
    (r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W) : Prop :=
  ∀ m : ℤ, let N := fun i => (ordinary ℓ X i).obj A
    ∃ b : T.X.obj ⊗ (N m).X.obj ⟶ (N (m - 1)).X.obj,
    ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (p : T.X.obj.obj (op U)) (q : (N m).X.obj.obj (op U)),
    ExteriorAlgebra.ι (PadicAlgCl ℓ) (r (condensedQbarGerm ℓ X x T U a p)) •
      DirectSum.of (stalkSpace ℓ A x) m (condensedQbarGerm ℓ X x (N m) U a q) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1)
        (condensedQbarGerm ℓ X x (N (m - 1)) U a (b.app (op U) (p ⊗ₜ[ℤ] q)))

lemma residueRepresentation_germ (x : X) (σ : ResidueGalois X x) (M : Modules ℓ X)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U) (p : M.X.obj.obj (op U)) :
    residueRepresentation x M σ (condensedQbarGerm ℓ X x M U a p) =
      condensedQbarGerm ℓ X x M U ((residueGaloisPointMap X x σ).hom.app U a) p :=
  (residueRepresentation_apply x M σ _).trans (residuePull_germ x σ M U a p)

private lemma total_germ (x : X) (σ : ResidueGalois X x) (A : Db ℓ X) (m : ℤ)
    (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
    (q : ((ordinary ℓ X m).obj A).X.obj.obj (op U)) :
    totalResidueRepresentation x A σ (DirectSum.of (stalkSpace ℓ A x) m
      (condensedQbarGerm ℓ X x ((ordinary ℓ X m).obj A) U a q)) =
    DirectSum.of (stalkSpace ℓ A x) m (condensedQbarGerm ℓ X x ((ordinary ℓ X m).obj A) U
      ((residueGaloisPointMap X x σ).hom.app U a) q) := by
  rw [totalResidueRepresentation, Representation.directSum_apply, DirectSum.lmap_of]
  exact congrArg (DirectSum.of (stalkSpace ℓ A x) m) (residueRepresentation_germ x σ _ U a q)

/-- The same section pairing computes the cap after moving the lift by Galois. -/
theorem HasCapOnGerms.equivariant (hc : HasCapOnGerms x A r) (hr : Function.Surjective r)
    (τ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) W)
    (desc : ∀ σ z, r (residueRepresentation x T σ z) = τ σ (r z))
    (σ : ResidueGalois X x) (w : W) (v : stalkTotal ℓ A x) :
    totalResidueRepresentation x A σ (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v) =
      ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w) • totalResidueRepresentation x A σ v := by
  induction v using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add]
  | of m v =>
    obtain ⟨t, rfl⟩ := hr w
    obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T ((ordinary ℓ X m).obj A) t v
    obtain ⟨b, hb⟩ := hc m
    rw [hb U a p q, total_germ, ← desc, residueRepresentation_germ, total_germ, hb]

/-- Naturality of the direct sum of the residue representations. -/
theorem totalResidueRepresentation_map (f : C ⟶ A) (σ : ResidueGalois X x)
    (v : stalkTotal ℓ C x) :
    stalkTotalMap ℓ x f (totalResidueRepresentation x C σ v) =
      totalResidueRepresentation x A σ (stalkTotalMap ℓ x f v) := by
  ext m
  exact residueRepresentation_map x ((ordinary ℓ X m).map f) σ (v m)

omit [TopologicalSpace.NoetherianSpace X] in
theorem stalkTotalMap_leftInverse (x : X) (c : Retract C A) :
    Function.LeftInverse (stalkTotalMap ℓ x c.r) (stalkTotalMap ℓ x c.i) := by
  intro v
  ext m
  change ((stalk ℓ X x m).map c.i ≫ (stalk ℓ X x m).map c.r) (v m) = v m
  rw [← Functor.map_comp, c.retract, (stalk ℓ X x m).map_id]
  rfl

/-- A compatible action on a retract, for example the stable direct image,
inherits equivariance from the ambient cap. Only the inclusion needs to
intertwine the two exterior actions. -/
theorem HasCapOnGerms.equivariant_retract
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C x)]
    (hc : HasCapOnGerms x A r) (hr : Function.Surjective r)
    (τ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) W)
    (desc : ∀ σ z, r (residueRepresentation x T σ z) = τ σ (r z))
    (c : Retract C A)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (v : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • v) = a • stalkTotalMap ℓ x c.i v)
    (σ : ResidueGalois X x) (w : W) (v : stalkTotal ℓ C x) :
    totalResidueRepresentation x C σ (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v) =
      ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w) • totalResidueRepresentation x C σ v := by
  apply (stalkTotalMap_leftInverse x c).injective
  rw [totalResidueRepresentation_map, inc, hc.equivariant hr τ desc, inc,
    totalResidueRepresentation_map]

end Langlands.Ngo.Nonstandard
