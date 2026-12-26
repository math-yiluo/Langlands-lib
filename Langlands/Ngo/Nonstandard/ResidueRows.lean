import Langlands.Ngo.Nonstandard.StratumResidue
import Langlands.Ngo.Support.SupportCapRows

/-! # Galois equivariance of the perverse row decomposition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

section Rows

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {C : Db ℓ X} {B P : ℤ → Heart ℓ X} {x : X}

/-- The residue Galois action in the ordinary grading of a stalk. -/
def totalResidueRepresentation (x : X) (C : Db ℓ X) :
    Representation (PadicAlgCl ℓ) (ResidueGalois X x) (stalkTotal ℓ C x) :=
  Representation.directSum fun m => ordinaryResidueRepresentation x m C

/-- The residue Galois action on a single row of a perverse splitting. -/
def rowResidueRepresentation (x : X) (m : ℤ) (B : ℤ → Heart ℓ X) :
    Representation (PadicAlgCl ℓ) (ResidueGalois X x) (supportRow ℓ B x m) :=
  Representation.directSum fun n => heartResidueRepresentation x m (B n)

theorem rowResidueRepresentation_map (m : ℤ) (f : ∀ n, B n ⟶ P n) (σ : ResidueGalois X x)
    (v : supportRow ℓ B x m) :
    rowResidueRepresentation x m P σ (supportRowMap ℓ x m f v) =
      supportRowMap ℓ x m f (rowResidueRepresentation x m B σ v) := by
  ext n
  exact (heartResidueRepresentation_map x m (f n) σ (v n)).symm

private lemma inverse_shift_action (x : X) (σ : ResidueGalois X x) (K : Db ℓ X)
    (a m r : ℤ) (h : a + m = r) (z : stalkSpace ℓ K x r) :
    let e := ((stalkShiftIso ℓ X K x a m) ≪≫ eqToIso
      (congrArg (fun d => (stalk ℓ X x d).obj K) h)).toLinearEquiv
    e.symm (ordinaryResidueRepresentation x r K σ z) =
      ordinaryResidueRepresentation x m (K⟦a⟧) σ (e.symm z) := by
  subst r
  let i : (ordinary ℓ X m).obj (K⟦a⟧) ≅ (ordinary ℓ X (a + m)).obj K :=
    (DerivedCategory.homologyFunctor (Modules ℓ X) m).mapIso
      (((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso a).app K) ≪≫
      ((DerivedCategory.homologyFunctor (Modules ℓ X) 0).shiftIso a m (a + m) rfl).app K.obj
  dsimp only
  rw [eqToIso_refl, Iso.trans_refl]
  exact residueRepresentation_map x i.inv σ z

private lemma inverse_cell_action (x : X) (σ : ResidueGalois X x) (P : ℤ → Heart ℓ X)
    (j n m : ℤ) (h : n - j = m) (v : rowCell ℓ P x j n) :
    (cellShift ℓ P x j n m h).symm (heartResidueRepresentation x (-j) (P n) σ v) =
      ordinaryResidueRepresentation x m ((P n).obj⟦-n⟧) σ ((cellShift ℓ P x j n m h).symm v) :=
  inverse_shift_action x σ (P n).obj (-n) m (-j) (by omega) v

private lemma ordinary_action_map {K : Db ℓ X} (f : K ⟶ C) (x : X) (σ : ResidueGalois X x)
    (m : ℤ) (v : stalkSpace ℓ K x m) :
    (stalk ℓ X x m).map f (ordinaryResidueRepresentation x m K σ v) =
      ordinaryResidueRepresentation x m C σ ((stalk ℓ X x m).map f v) :=
  residueRepresentation_map x ((ordinary ℓ X m).map f) σ v

variable {a : ∀ n, (P n).obj⟦-n⟧ ⟶ C} {b : ∀ n, C ⟶ (P n).obj⟦-n⟧}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}

/-- Each row inclusion in the total stalk respects the residue action. -/
theorem residue_row_inclusion (coord : StalkRowCoordinates ℓ C P a b x e)
    (σ : ResidueGalois X x) (j : ℤ) (v : supportRow ℓ P x (-j)) :
    let D := fun j : ℤ => supportRow ℓ P x (-j)
    e.symm (DirectSum.of D j (rowResidueRepresentation x (-j) P σ v)) =
      totalResidueRepresentation x C σ (e.symm (DirectSum.of D j v)) := by
  dsimp only
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | of n v =>
    have c := (coord j n (n - j) rfl).1
    rw [rowResidueRepresentation, Representation.directSum_apply, DirectSum.lmap_of,
      c, c, totalResidueRepresentation, Representation.directSum_apply, DirectSum.lmap_of,
      inverse_cell_action, ordinary_action_map]

/-- The projection onto each row respects the residue action. -/
theorem residue_row_projection (coord : StalkRowCoordinates ℓ C P a b x e)
    (σ : ResidueGalois X x) (j : ℤ) (v : stalkTotal ℓ C x) :
    e (totalResidueRepresentation x C σ v) j = rowResidueRepresentation x (-j) P σ (e v j) := by
  let ρ := Representation.directSum fun i : ℤ => rowResidueRepresentation x (-i) P
  have h (z : ⨁ i : ℤ, supportRow ℓ P x (-i)) :
      e.symm (ρ σ z) = totalResidueRepresentation x C σ (e.symm z) := by
    induction z using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | of i u =>
      dsimp only [ρ]
      rw [Representation.directSum_apply, DirectSum.lmap_of]
      exact residue_row_inclusion coord σ i u
  have he := h (e v)
  rw [LinearEquiv.symm_apply_apply] at he
  rw [← he, LinearEquiv.apply_symm_apply]
  rfl

private lemma block_action {R S T : Type*}
    (i : R → S) (j : S → T) (p : T → S) (q : S → R) (r : R → R) (s : S → S) (t : T → T)
    (u v : R → R) (f g : T → T)
    (hi : ∀ z, s (i z) = i (r z)) (hj : ∀ z, j (s z) = t (j z))
    (hp : ∀ z, p (t z) = s (p z)) (hq : ∀ z, r (q z) = q (s z))
    (hu : ∀ z, u z = q (p (f (j (i z))))) (hv : ∀ z, v z = q (p (g (j (i z)))))
    (hc : ∀ z, t (f z) = g (t z)) (z : R) : r (u z) = v (r z) := by
  rw [hu, hv, hq, ← hp, hc, ← hj, hi]

variable {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {s : ∀ n, Retract (B n) (P n)}

/-- Equivariance for the total cap action passes to every support block. -/
theorem residue_cap_block (coord : StalkRowCoordinates ℓ C P a b x e)
    (block : SupportCapBlock ℓ s x e V) (τ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) V)
    (cap : ∀ σ w (z : stalkTotal ℓ C x), totalResidueRepresentation x C σ
      (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w) • totalResidueRepresentation x C σ z)
    (m : ℤ) (σ : ResidueGalois X x) (w : V) (z : supportRow ℓ B x m) :
    rowResidueRepresentation x m B σ (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z) =
      ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w) • rowResidueRepresentation x m B σ z := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, m = -j := ⟨-m, (neg_neg m).symm⟩
  let D := fun j : ℤ => supportRow ℓ P x (-j)
  let u := ExteriorAlgebra.ι (PadicAlgCl ℓ) w
  let v := ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w)
  exact block_action (supportRowMap ℓ x (-j) (fun n => (s n).i))
    (fun z => e.symm (DirectSum.of D j z)) (fun z => e z j)
    (supportRowMap ℓ x (-j) (fun n => (s n).r))
    (rowResidueRepresentation x (-j) B σ) (rowResidueRepresentation x (-j) P σ)
    (totalResidueRepresentation x C σ) (fun z => u • z) (fun z => v • z)
    (fun z => u • z) (fun z => v • z)
    (rowResidueRepresentation_map (-j) (fun n => (s n).i) σ)
    (residue_row_inclusion coord σ j) (residue_row_projection coord σ j)
    (rowResidueRepresentation_map (-j) (fun n => (s n).r) σ)
    (block j u) (block j v) (cap σ w) z

end Rows

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {Z : Set X} {B : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (B n) ((perverseCohomology ℓ X h n).obj C)}
    {F : Type u} [Field F] {x y : X} {k : ℤ} {Γ : Type w} [Group Γ]
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]

/-- Apply the strict local specialization criterion with the actual residue
representations of the support summand. Only the total cap action needs to be
checked for Galois equivariance. -/
theorem IsSupportSummand.residue_specialization
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    (hs : IsSupportSummand h C Z B s) (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A) (hy : IsGenericPoint y Z)
    (φ : Γ →* ResidueGalois X y) (τ : Representation (PadicAlgCl ℓ) (ResidueGalois X y) W)
    (cap : ∀ σ w (z : stalkTotal ℓ C y), totalResidueRepresentation y C σ
      (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ σ w) • totalResidueRepresentation y C σ z)
    {L M : Type*} [AddCommGroup L] [Module (PadicAlgCl ℓ) L]
    [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    {q : L →ₗ[PadicAlgCl ℓ] V} {r : M →ₗ[PadicAlgCl ℓ] W}
    {σ : L →ₗ[PadicAlgCl ℓ] M} {a : Γ → Module.End (PadicAlgCl ℓ) M}
    (tate : HasFixedSplitTateImage q r σ a) (desc : ∀ g z, r (a g z) = τ (φ g) (r z))
    (β : V →ₗ[PadicAlgCl ℓ] L) (lift : q.comp β = LinearMap.id)
    (data : HasIntermediateCaps ℓ B x y k ((rowResidueRepresentation y k B).comp φ)
      ((r.comp σ).comp β)) :
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    ∀ {i : ∀ n, (P n).obj⟦-n⟧ ⟶ C} {j : ∀ n, C ⟶ (P n).obj⟦-n⟧}
      {e : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ t : ℤ, supportRow ℓ P y (-t)},
      StalkRowCoordinates ℓ C P i j y e → SupportCapBlock ℓ s y e W →
      HasRowSpecialization.{u,u,w} ℓ B x y k V W := by
  intro P i j e coord block
  exact HasRowSpecialization.of_intermediate_tate φ τ
    (fun n => heartResidueRepresentation y k (B n))
    (fun n => hs.semisimple_at_generic hF hne p degrees c y hy n k)
    (residue_cap_block coord block τ cap k) tate desc β lift data

end Langlands.Ngo.Nonstandard
