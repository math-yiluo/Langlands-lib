import Langlands.Endoscopy.Weighted.DiagramReflectionLift

/-! # Reflections on the fixed lattice before endoscopic root matching -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry DiagramAmbientRegular CentralProjection
open Langlands.LinearAlgebra.RootDatumEllipticDescent

/-- The twist, its quotient and the connected centralizer torus. -/
structure DiagramFixedLattice (D M G : BasedDatum.{0,0,0}) where
  θ : D.datum.Aut
  based : θ.indexEquiv '' D.simple = D.simple
  n : ℕ
  π : D.Y →+ M.Y
  quotient : DiagramTorusQuotient D M θ n π
  g : G.Y →ₗ[ℤ] D.Y
  inj : Function.Injective g
  fixed : ∀ x, x ∈ LinearMap.range g ↔ diagramTwist (D := D) θ x = x

namespace DiagramFixedLattice

private def torus (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] :
    BasedDatum.{0,0,0} where
  I := Empty
  X := Module.Dual ℤ Y
  Y := Y
  datum := {
    toLinearMap := LinearMap.id
    isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ Function.bijective_id
    root := ⟨Empty.elim, fun i => i.elim⟩
    coroot := ⟨Empty.elim, fun i => i.elim⟩
    root_coroot_two := fun i => i.elim
    reflectionPerm := Empty.elim
    reflectionPerm_root := fun i => i.elim
    reflectionPerm_coroot := fun i => i.elim }
  reduced := by constructor; intro i; exact Empty.elim i
  base := {
    support := ∅
    linearIndepOn_root := by simp
    linearIndepOn_coroot := by simp
    root_mem_or_neg_mem := fun i => i.elim
    coroot_mem_or_neg_mem := fun i => i.elim }

private theorem trivial_coroot (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] :
    corootLattice (torus Y) = ⊥ := by
  change Submodule.span ℤ (Set.range (Empty.elim : Empty → Y)) = ⊥
  simp

variable {D M G : BasedDatum.{0,0,0}} (X : DiagramFixedLattice D M G)
local notation "Z₀" => torus (Fin 0 → ℤ)
local notation "E₀" => torus (corootLattice G)

/-- Restrict both endoscopic sides to the tori. Their derived lattices vanish. -/
private def maps : DiagramTorusMaps D (torus M.Y) E₀ Z₀ Z₀ where
  θ := X.θ
  n := X.n
  π := X.π
  quotient := ⟨X.quotient.positive, X.quotient.period, X.quotient.onto, X.quotient.kernel⟩
  f := (X.g.comp (corootLattice G).subtype).toAddMonoidHom
  fixed y := (X.fixed _).mp ⟨y.val, rfl⟩
  e₁ := 0
  e₂ := 0
  inj_f := X.inj.comp Subtype.val_injective
  inj₁ := fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℤ) _ _
  inj₂ := fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℤ) _ _

private def table : DiagramRootTable X.maps where
  matchRoot := Equiv.refl _
  based := Set.image_id _
  ambient := fun i => Empty.elim i
  row := fun i => Empty.elim i
  d := fun i => Empty.elim i
  positive := fun i => Empty.elim i
  divides := fun i => Empty.elim i
  even := fun i => Empty.elim i
  firstCoroot := fun i => Empty.elim i
  secondCoroot := fun i => Empty.elim i
  firstRoot := fun i => Empty.elim i
  secondRoot := fun i => Empty.elim i

private def ambient : DiagramAmbient X.table E₀ G where
  g := X.g
  inj_g := X.inj
  fixed := X.fixed
  e := (corootLattice G).subtype
  cover := Submodule.range_subtype _
  lift _ := rfl
  h := LinearEquiv.refl _ _
  firstCover := by rw [trivial_coroot]; exact LinearMap.range_zero
  secondCover := by rw [trivial_coroot]; exact LinearMap.range_zero
  firstIndex := Equiv.refl _
  secondIndex := Equiv.refl _
  barredIndex := fun i => Empty.elim i
  first := fun i => Empty.elim i
  barred := fun i => Empty.elim i
  second := fun i => Empty.elim i

theorem regular : ∃ y, ∀ i, D.datum.root' i (X.g y) ≠ 0 :=
  X.ambient.regular_fixed X.based

/-- Actions on the original datum inducing the centralizer reflections. -/
structure Reflections where
  w : G.I → D.datum.Aut
  lift : ∀ j y, (w j).coweightEquiv.symm (X.g y) = X.g (G.datum.coreflection j y)

variable {X} (R : X.Reflections)

include R in
/-- The Cartan pairing fixes the multiple of the orbit sum, independently
of any endoscopic group on the fixed side. -/
theorem Reflections.coroot (i : D.I) (j : G.I) (n c : ℕ) (hn : n ≠ 0)
    (hi : ¬ ∃ β, ∀ y, D.datum.root' i (X.g y) = 2 * D.datum.root' β (X.g y))
    (hr : ∀ y, G.datum.root' j y = n • D.datum.root' i (X.g y))
    (hp : (n * c) • diagramRootSum (D := D) X.θ (Function.minimalPeriod X.θ.indexEquiv i)
      i (D.datum.coroot i) = 2) :
    X.g (G.datum.coroot j) = c • diagramNorm (D := D) X.θ
      (Function.minimalPeriod X.θ.indexEquiv i) (D.datum.coroot i) := by
  let := Fintype.ofFinite D.I
  obtain ⟨χ, hχ⟩ := (existsUnique_norm X.maps i).exists
  let o : DiagramRootOrbit X.ambient := ⟨i, hi, χ, hχ, fun _ => X.ambient.double_period X.based⟩
  let r : Roots X.ambient := ⟨_, i, hi, rfl⟩
  have ho : diagramRestriction X.ambient i = r.val := rfl
  have hcol : diagramRootSum (D := D) X.maps.θ (Function.minimalPeriod X.maps.θ.indexEquiv i)
      i (D.datum.coroot i) = X.ambient.column i := by
    rw [← hχ, ← X.ambient.rootNorm_apply X.based ho hχ, X.ambient.rootNorm_val,
      X.ambient.lifts_eq ho, map_sum, LinearMap.sum_apply]
    rfl
  let L : DiagramReflectionLift X.ambient := ⟨R.w, R.lift⟩
  have e := L.coroot_formula X.based o j (n : ℤ) (Int.ofNat_ne_zero.mpr hn)
    (fun y => (hr y).trans (nsmul_eq_mul _ _))
  have hv : (c : ℤ) * (n * X.ambient.column i) = 2 := by
    rw [← hcol, ← mul_assoc, mul_comm (c : ℤ), ← Nat.cast_mul, ← nsmul_eq_mul]
    exact hp
  apply smul_right_injective D.Y (show (2 : ℤ) ≠ 0 by decide)
  calc
    _ = (c : ℤ) • ((n * X.ambient.column i : ℤ) • X.g (G.datum.coroot j)) := by
      rw [← mul_smul, hv]
    _ = (c : ℤ) • (2 : ℤ) • o.normCoroot := congrArg (fun x : D.Y => (c : ℤ) • x) e
    _ = _ := by rw [smul_comm, Nat.cast_smul_eq_nsmul]; rfl

end DiagramFixedLattice
end Langlands.Endoscopy.Weighted
