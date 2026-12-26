import Langlands.Ngo.Nonstandard.GermCaps
import Langlands.Ngo.Nonstandard.PolarizedResidue

/-! # Galois equivariance after projection to a diagonal support block -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {x : X} {T : Modules ℓ X} {A C : Db ℓ X}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}

/-- The degree minus one operators for the full coefficient fibre are
computed by pairings of sections. No quotient of this fibre occurs here. -/
def HasLinearCapsOnGerms {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (x : X)
    (A : Db ℓ X) {T : Modules ℓ X}
    (D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)) : Prop :=
  ∀ m : ℤ, let N := fun i => (ordinary ℓ X i).obj A
    ∃ b : T.X.obj ⊗ (N m).X.obj ⟶ (N (m - 1)).X.obj,
    ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U)
      (p : T.X.obj.obj (op U)) (q : (N m).X.obj.obj (op U)),
    D (condensedQbarGerm ℓ X x T U a p)
      (DirectSum.of (stalkSpace ℓ A x) m (condensedQbarGerm ℓ X x (N m) U a q)) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1)
        (condensedQbarGerm ℓ X x (N (m - 1)) U a (b.app (op U) (p ⊗ₜ[ℤ] q)))

theorem HasLinearCapsOnGerms.equivariant (hD : HasLinearCapsOnGerms x A D)
    (g : ResidueGalois X x) (t : (fiber ℓ X x).obj T) (v : stalkTotal ℓ A x) :
    totalResidueRepresentation x A g (D t v) =
      D (residueRepresentation x T g t) (totalResidueRepresentation x A g v) := by
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | of m v =>
    obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T ((ordinary ℓ X m).obj A) t v
    obtain ⟨b, hb⟩ := hD m
    have hg (i : ℤ) (z : ((ordinary ℓ X i).obj A).X.obj.obj (op U)) :
        totalResidueRepresentation x A g (DirectSum.of (stalkSpace ℓ A x) i
          (condensedQbarGerm ℓ X x ((ordinary ℓ X i).obj A) U a z)) =
        DirectSum.of (stalkSpace ℓ A x) i (condensedQbarGerm ℓ X x ((ordinary ℓ X i).obj A) U
          ((residueGaloisPointMap X x g).hom.app U a) z) := by
      rw [totalResidueRepresentation, Representation.directSum_apply, DirectSum.lmap_of]
      exact congrArg (DirectSum.of (stalkSpace ℓ A x) i) (residueRepresentation_germ x g _ U a z)
    rw [hb, hg, residueRepresentation_germ, hg, hb]

section Block

variable {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {a : ∀ n, (P n).obj⟦-n⟧ ⟶ C} {b : ∀ n, C ⟶ (P n).obj⟦-n⟧}

/-- Include the support row in the ambient total stalk. -/
def capRowIn (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)) (j : ℤ) :
    supportRow ℓ B x (-j) →ₗ[PadicAlgCl ℓ] stalkTotal ℓ A x :=
  let R := fun j : ℤ => supportRow ℓ P x (-j)
  (stalkTotalMap ℓ x c.i).comp (e.symm.toLinearMap.comp
    ((DirectSum.lof (PadicAlgCl ℓ) ℤ R j).comp (supportRowMap ℓ x (-j) fun n => (s n).i)))

/-- Project the ambient total stalk back to the same support row. -/
def capRowOut (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)) (j : ℤ) :
    stalkTotal ℓ A x →ₗ[PadicAlgCl ℓ] supportRow ℓ B x (-j) :=
  let R := fun j : ℤ => supportRow ℓ P x (-j)
  (supportRowMap ℓ x (-j) fun n => (s n).r).comp
    ((DirectSum.component (PadicAlgCl ℓ) ℤ R j).comp (e.toLinearMap.comp (stalkTotalMap ℓ x c.r)))

theorem capRowIn_map (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (coord : StalkRowCoordinates ℓ C P a b x e) (j : ℤ) (g : ResidueGalois X x)
    (v : supportRow ℓ B x (-j)) : capRowIn c s e j (rowResidueRepresentation x (-j) B g v) =
      totalResidueRepresentation x A g (capRowIn c s e j v) := by
  let R := fun j : ℤ => supportRow ℓ P x (-j)
  let i := supportRowMap ℓ x (-j) fun n => (s n).i
  change stalkTotalMap ℓ x c.i (e.symm (DirectSum.of R j (i _))) =
    totalResidueRepresentation x A g (stalkTotalMap ℓ x c.i (e.symm (DirectSum.of R j (i v))))
  rw [← totalResidueRepresentation_map, ← residue_row_inclusion coord]
  exact congrArg (fun z => stalkTotalMap ℓ x c.i (e.symm (DirectSum.of R j z)))
    (rowResidueRepresentation_map (-j) (fun n => (s n).i) g v).symm

theorem capRowOut_map (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (coord : StalkRowCoordinates ℓ C P a b x e) (j : ℤ) (g : ResidueGalois X x)
    (v : stalkTotal ℓ A x) : capRowOut c s e j (totalResidueRepresentation x A g v) =
      rowResidueRepresentation x (-j) B g (capRowOut c s e j v) := by
  let p := supportRowMap ℓ x (-j) fun n => (s n).r
  change p (e (stalkTotalMap ℓ x c.r (totalResidueRepresentation x A g v)) j) =
    rowResidueRepresentation x (-j) B g (p (e (stalkTotalMap ℓ x c.r v) j))
  rw [totalResidueRepresentation_map, residue_row_projection coord]
  exact (rowResidueRepresentation_map (-j) (fun n => (s n).r) g _).symm

variable {W : Type (u+1)} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W} {j : ℤ}

/-- Affine classes have zero diagonal component on one support row.
Their operators on the ambient cohomology may be nonzero. -/
def KillsAffineBlock (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)) (j : ℤ)
    (r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W)
    (D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)) : Prop :=
  ∀ t, r t = 0 → ∀ v, capRowOut c s e j (D t (capRowIn c s e j v)) = 0

omit [TopologicalSpace.NoetherianSpace X] in
theorem KillsAffineBlock.congr (hk : KillsAffineBlock c s e j r D)
    {t u : (fiber ℓ X x).obj T} (htu : r t = r u) (v : supportRow ℓ B x (-j)) :
    capRowOut c s e j (D t (capRowIn c s e j v)) =
      capRowOut c s e j (D u (capRowIn c s e j v)) := by
  have h := hk (t - u) (by rw [map_sub, htu, sub_self]) v
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h
  exact h

variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B x m)]

omit [TopologicalSpace.NoetherianSpace X] in
/-- One lift for each generator suffices. Projecting to the diagonal makes
the comparison independent of that lift. -/
theorem KillsAffineBlock.cap (hk : KillsAffineBlock c s e j r D)
    (lift : ∀ w, ∃ t, r t = w ∧ ∀ v, D t v = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (v : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • v) = a • stalkTotalMap ℓ x c.i v)
    (block : SupportCapBlock ℓ s x e W)
    (t : (fiber ℓ X x).obj T) (v : supportRow ℓ B x (-j)) :
    ExteriorAlgebra.ι (PadicAlgCl ℓ) (r t) • v =
      capRowOut c s e j (D t (capRowIn c s e j v)) := by
  obtain ⟨u, hu, hop⟩ := lift (r t)
  let R := fun j : ℤ => supportRow ℓ P x (-j)
  let z := e.symm (DirectSum.of R j (supportRowMap ℓ x (-j) (fun n => (s n).i) v))
  let p := supportRowMap ℓ x (-j) fun n => (s n).r
  let l := ExteriorAlgebra.ι (PadicAlgCl ℓ) (r t)
  rw [hk.congr hu.symm, hop]
  change l • v = p (e (stalkTotalMap ℓ x c.r (l • stalkTotalMap ℓ x c.i z)) j)
  rw [← inc, stalkTotalMap_leftInverse x c]
  exact block j l v

/-- Equivariance descends on the support row, even when no equivariant
section of the Tate quotient has been chosen. -/
theorem HasLinearCapsOnGerms.diagonal (hD : HasLinearCapsOnGerms x A D)
    (hr : IsPolarizedResidueQuotient x r) (hk : KillsAffineBlock c s e j r D)
    (lift : ∀ w, ∃ t, r t = w ∧ ∀ v, D t v = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (v : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • v) = a • stalkTotalMap ℓ x c.i v)
    (coord : StalkRowCoordinates ℓ C P a b x e) (block : SupportCapBlock ℓ s x e W)
    (g : ResidueGalois X x) (w : W) (v : supportRow ℓ B x (-j)) :
    rowResidueRepresentation x (-j) B g (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v) =
      ExteriorAlgebra.ι (PadicAlgCl ℓ) (hr.rep g w) • rowResidueRepresentation x (-j) B g v := by
  obtain ⟨t, rfl⟩ := hr.1 w
  rw [← hr.desc, hk.cap lift inc block, hk.cap lift inc block,
    ← capRowOut_map c s coord, hD.equivariant, capRowIn_map c s coord]

end Block

variable {y : X} {k : ℤ} {Z : Set X} {B : ℤ → Heart ℓ X} {h : HasMiddleCut ℓ X 0}
    {s : ∀ n, Retract (B n) ((perverseCohomology ℓ X h n).obj C)}
    {F : Type u} [Field F] {Γ : Type w} [Group Γ]
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]

/-- Apply the specialization criterion at the generic point of a support.
The full Tate comparison and vanishing on the diagonal suffice for the
Galois compatibility of the two abelian actions. -/
theorem IsSupportSummand.diagonal_specialization
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y (-k))]
    (hs : IsSupportSummand h C Z B s) (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A) (hy : IsGenericPoint y Z)
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}
    {op : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A y)}
    (hr : IsPolarizedResidueQuotient y r) (hop : HasLinearCapsOnGerms y A op)
    (lifts : ∀ w, ∃ t, r t = w ∧ ∀ v, op t v = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • v)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (v : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • v) = a • stalkTotalMap ℓ y c.i v)
    (φ : Γ →* ResidueGalois X y)
    {L M : Type*} [AddCommGroup L] [Module (PadicAlgCl ℓ) L]
    [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    {q : L →ₗ[PadicAlgCl ℓ] V} {i : M →ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T}
    {σ : L →ₗ[PadicAlgCl ℓ] M} {ρ : Γ → Module.End (PadicAlgCl ℓ) M}
    (tate : HasFixedSplitTateImage q (r.comp i) σ ρ)
    (hi : ∀ g z, i (ρ g z) = residueRepresentation y T (φ g) (i z))
    (β : V →ₗ[PadicAlgCl ℓ] L) (lift : q.comp β = LinearMap.id)
    (data : HasIntermediateCaps ℓ B x y (-k) ((rowResidueRepresentation y (-k) B).comp φ)
      (((r.comp i).comp σ).comp β)) :
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    ∀ {a : ∀ n, (P n).obj⟦-n⟧ ⟶ C} {b : ∀ n, C ⟶ (P n).obj⟦-n⟧}
      {e : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)},
      StalkRowCoordinates ℓ C P a b y e → SupportCapBlock ℓ s y e W →
      KillsAffineBlock c s e k r op → HasRowSpecialization.{u,u,w} ℓ B x y (-k) V W := by
  intro P a b e coord block hk
  exact HasRowSpecialization.of_intermediate_tate φ hr.rep
    (fun n => heartResidueRepresentation y (-k) (B n))
    (fun n => hs.semisimple_at_generic hF hne p degrees c y hy n (-k))
    (hop.diagonal hr hk lifts inc coord block) tate (hr.desc_comp φ i hi) β lift data

end Langlands.Ngo.Nonstandard
