import Langlands.Endoscopy.Weighted.DiagramFixedLattice
import Langlands.Endoscopy.Weighted.DiagramNeutral

/-! # Signed centralizer and dual tests on the quotient characters -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramFixedLattice
open Nonstandard DiagramAmbientRegular CentralProjection
open scoped Classical

/-- The based datum of a torus with both lattices and their pairing specified. -/
def toralPairing {L Y : Type} [AddCommGroup L] [AddCommGroup Y]
    [Module.Free ℤ L] [Module.Free ℤ Y] [Module.Finite ℤ L] [Module.Finite ℤ Y]
    (p : L →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (hp : p.IsPerfPair) : BasedDatum.{0,0,0} where
  I := Empty
  X := L
  Y := Y
  datum := {
    toLinearMap := p
    isPerfPair_toLinearMap := hp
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

theorem toralPairing_coroot {L Y : Type} [AddCommGroup L] [AddCommGroup Y]
    [Module.Free ℤ L] [Module.Free ℤ Y] [Module.Finite ℤ L] [Module.Finite ℤ Y]
    (p : L →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (hp : p.IsPerfPair) : corootLattice (toralPairing p hp) = ⊥ := by
  change Submodule.span ℤ (Set.range (Empty.elim : Empty → Y)) = ⊥
  simp

def cocharacterTorus (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] :=
  toralPairing (LinearMap.id : Module.Dual ℤ Y →ₗ[ℤ] Module.Dual ℤ Y)
    (LinearMap.IsPerfPair.of_bijective _ Function.bijective_id)

def quotientTorus (M : BasedDatum.{0,0,0}) :=
  toralPairing M.datum.toLinearMap M.datum.isPerfPair_toLinearMap

variable {D M G : BasedDatum.{0,0,0}} (X : DiagramFixedLattice D M G)
local notation "Z₀" => cocharacterTorus (Fin 0 → ℤ)
local notation "E₀" => cocharacterTorus (corootLattice G)

/-- Restrict both endoscopic sides to the tori. Their derived lattices vanish. -/
def toralMaps : DiagramTorusMaps D (quotientTorus M) E₀ Z₀ Z₀ where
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

def toralTable : DiagramRootTable X.toralMaps where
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

def toral : DiagramAmbient X.toralTable E₀ G where
  g := X.g
  inj_g := X.inj
  fixed := X.fixed
  e := (corootLattice G).subtype
  cover := Submodule.range_subtype _
  lift _ := rfl
  h := LinearEquiv.refl _ _
  firstCover := by unfold quotientTorus; rw [toralPairing_coroot]; exact LinearMap.range_zero
  secondCover := by unfold cocharacterTorus; rw [toralPairing_coroot]; exact LinearMap.range_zero
  firstIndex := Equiv.refl _
  secondIndex := Equiv.refl _
  barredIndex := fun i => Empty.elim i
  first := fun i => Empty.elim i
  barred := fun i => Empty.elim i
  second := fun i => Empty.elim i

/-- A signed character test on the connected centralizer and a complete description
of first roots in terms of the twist and the dual element. -/
structure Tests {K : Type} [Field K] (ε : M.X →+ Additive Kˣ) (s : D.Y →+ Additive ℂˣ) : Prop where
  centralizer : HasDiagramCentralizerRoots X.toral ε
  first : Set.range M.datum.root = {χ | ∃ o : DiagramRootOrbit X.toral, o.First ε s χ}

/-- A restricted root of either allowed multiplicity lies on the specified
ray as soon as the first root has the corresponding pullback. -/
theorem onRay (i : M.I) (a : D.I) (j : G.I) (d : DiagramRootCase)
    (hr : ∀ x, M.datum.root' i (X.π x) =
      (d.secondRootFactor * d.normFactor) • diagramRootSum (D := D) X.θ
        (Function.minimalPeriod X.θ.indexEquiv a) a x)
    (hb : ∀ y, G.datum.root' j y = d.secondRootFactor • D.datum.root' a (X.g y)) :
    X.toral.OnRay (M.datum.root i) j := by
  have hp : 0 < Function.minimalPeriod X.θ.indexEquiv a :=
    Function.minimalPeriod_pos_of_mem_periodicPts (X.θ.indexEquiv.injective.mem_periodicPts a)
  have hd : 0 < d.normFactor := by cases d <;> decide
  refine ⟨↑(Function.minimalPeriod X.θ.indexEquiv a * d.normFactor),
    by exact_mod_cast Nat.mul_pos hp hd, fun y => ?_⟩
  change M.datum.root' i (X.π (X.g y)) = _
  have hf := (X.fixed _).mp (show X.g y ∈ LinearMap.range X.g from ⟨y, rfl⟩)
  rw [hr, hb, diagramRootSum]
  simp only [DiagramCentersProof.twist_pow_fixed hf, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, RootPairing.root']
  push_cast
  ring

namespace Tests
variable {X} {K : Type} [Field K] {ε : M.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}
  (U : X.Tests ε s) (R : X.Reflections)

def lift (R : X.Reflections) : DiagramReflectionLift X.toral := ⟨R.w, R.lift⟩

include U R in
theorem folding : DiagramFolding X.toral :=
  (lift R).folding X.based U.centralizer

include U R

/-- The subsystem cut out by the dual point consists precisely of the barred roots
on positive integral rays under the fixed-to-quotient map. -/
theorem neutral (j : G.I) : (s (X.g (G.datum.coroot j))).toMul = 1 ↔
    ∃ i, X.toral.OnRay (M.datum.root i) j := by
  have hn : ∀ α, ∃ ψ, IsDiagramNorm X.toralMaps α ψ :=
    fun α => (existsUnique_norm X.toralMaps α).exists
  constructor
  · intro h
    obtain ⟨o, χ, ho, hr⟩ := (U.folding R).neutral_ray U.centralizer hn
      (fun _ _ _ => X.toral.double_period X.based) (j := j) (s := s) h
    have hχ : χ ∈ Set.range M.datum.root := by rw [U.first]; exact ⟨o, ho⟩
    obtain ⟨i, hi⟩ := hχ
    exact ⟨i, hi.symm ▸ hr⟩
  · rintro ⟨i, hi⟩
    have h : M.datum.root i ∈ Set.range M.datum.root := ⟨_, rfl⟩
    rw [U.first] at h
    obtain ⟨o, ho⟩ := h
    obtain ⟨k, hk, hr⟩ := (U.folding R).first_ray U.centralizer hn ho
    rw [X.toral.ray_unique hi hr]
    exact hk

/-- Image test for any choice of representatives of the first root rays. -/
theorem image (b : M.I → G.I) (h : ∀ i, X.toral.OnRay (M.datum.root i) (b i)) :
    Set.range b = {j | (s (X.g (G.datum.coroot j))).toMul = 1} := by
  ext j
  rw [Set.mem_ofPred, U.neutral R]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, h i⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, X.toral.ray_unique (h i) hi⟩

end Tests
end Langlands.Endoscopy.Weighted.DiagramFixedLattice
