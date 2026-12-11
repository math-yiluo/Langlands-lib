import Langlands.Representation.Archimedean.GLPRVPresentation
import Langlands.Representation.Archimedean.BGChaseReps

/-!
# Representations of `𝔤𝔩_n(ℂ)` as modules over `U(𝔤𝔩_n(ℂ))`

A representation `σ : 𝔤𝔩_n(ℂ) → End(W)` makes `W` a module over `U(𝔤𝔩_n(ℂ))` through the
algebra map `U(σ)`; `RepMod σ` is `W` with this module structure. Conversely a module over
`U(𝔤𝔩_n(ℂ))` gives the representation `actLie X`, `Y ↦ (ι Y • ·)`. The involution
`θ(X)_{ij} = X_{n-1-i, n-1-j}` of `𝔤𝔩_n(ℂ)` (conjugation by the antidiagonal permutation
matrix) sends `E_pq` to `E_{n-1-p, n-1-q}`; twisting by `θ` exchanges highest and lowest
weight vectors.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open Langlands.Archimedean.VermaPBW Langlands.Algebra.UniversalEnveloping Kostant

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The module attached to a representation -/

section RepMod

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- `W` viewed as a module over `U(𝔤𝔩_n(ℂ))` through the representation `σ`. -/
@[nolint unusedArguments]
def RepMod (_σ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) : Type _ := W

variable (σ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

instance : AddCommGroup (RepMod σ) := inferInstanceAs (AddCommGroup W)

instance : Module ℂ (RepMod σ) := inferInstanceAs (Module ℂ W)

instance : Module (VermaGL.glU n) (RepMod σ) :=
  Module.compHom W
    ((UniversalEnvelopingAlgebra.lift ℂ σ : VermaGL.glU n →ₐ[ℂ] Module.End ℂ W) :
      VermaGL.glU n →+* Module.End ℂ W)

/-- The identification of `W` with `RepMod σ`. -/
def RepMod.of : W ≃ₗ[ℂ] RepMod σ := LinearEquiv.refl ℂ W

theorem RepMod.smul_of (u : VermaGL.glU n) (w : W) :
    u • RepMod.of σ w = RepMod.of σ (UniversalEnvelopingAlgebra.lift ℂ σ u w) := rfl

instance : IsScalarTower ℂ (VermaGL.glU n) (RepMod σ) where
  smul_assoc c u w := by
    obtain ⟨w, rfl⟩ := (RepMod.of σ).surjective w
    rw [RepMod.smul_of, RepMod.smul_of, map_smul, LinearMap.smul_apply, LinearEquiv.map_smul]

instance [FiniteDimensional ℂ W] : FiniteDimensional ℂ (RepMod σ) :=
  inferInstanceAs (FiniteDimensional ℂ W)

theorem RepMod.ι_smul_of (Y : Matrix (Fin n) (Fin n) ℂ) (w : W) :
    UniversalEnvelopingAlgebra.ι ℂ Y • RepMod.of σ w = RepMod.of σ (σ Y w) := by
  rw [RepMod.smul_of, UniversalEnvelopingAlgebra.lift_ι_apply]

theorem RepMod.eU_smul_of (p q : Fin n) (w : W) :
    eU p q • RepMod.of σ w = RepMod.of σ (σ (Matrix.single p q 1) w) :=
  RepMod.ι_smul_of σ _ w

end RepMod

/-! ## The representation attached to a module -/

section ActLie

variable (X : Type*) [AddCommGroup X] [Module (VermaGL.glU n) X] [Module ℂ X]
  [IsScalarTower ℂ (VermaGL.glU n) X]

/-- The representation `Y ↦ (ι Y • ·)` of `𝔤𝔩_n(ℂ)` on a module over `U(𝔤𝔩_n(ℂ))`. -/
def actLie : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X :=
  (Algebra.lsmul ℂ ℂ X : VermaGL.glU n →ₐ[ℂ] Module.End ℂ X).toLieHom.comp
    (UniversalEnvelopingAlgebra.ι ℂ)

theorem actLie_apply (Y : Matrix (Fin n) (Fin n) ℂ) (x : X) :
    actLie X Y x = UniversalEnvelopingAlgebra.ι ℂ Y • x := rfl

theorem lift_actLie_apply (u : VermaGL.glU n) (x : X) :
    UniversalEnvelopingAlgebra.lift ℂ (actLie X) u x = u • x := by
  have h : UniversalEnvelopingAlgebra.lift ℂ (actLie X) =
      (Algebra.lsmul ℂ ℂ X : VermaGL.glU n →ₐ[ℂ] Module.End ℂ X) :=
    (UniversalEnvelopingAlgebra.lift ℂ).apply_symm_apply _
  rw [h]
  rfl

end ActLie

/-! ## The involution `θ` -/

/-- The involution `θ(X)_{ij} = X_{n-1-i, n-1-j}` of `𝔤𝔩_n(ℂ)`. -/
def thetaLie : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).toLieEquiv.toLieHom

theorem thetaLie_apply (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    thetaLie X i j = X (Fin.rev i) (Fin.rev j) := by
  simp [thetaLie, Matrix.reindex_apply]

theorem thetaLie_thetaLie (X : Matrix (Fin n) (Fin n) ℂ) : thetaLie (thetaLie X) = X := by
  ext i j
  rw [thetaLie_apply, thetaLie_apply, Fin.rev_rev, Fin.rev_rev]

theorem thetaLie_single (p q : Fin n) :
    thetaLie (Matrix.single p q (1 : ℂ)) = Matrix.single (Fin.rev p) (Fin.rev q) 1 := by
  ext i j
  rw [thetaLie_apply, Matrix.single_apply, Matrix.single_apply]
  have h1 : (p = Fin.rev i) ↔ (Fin.rev p = i) := by
    constructor <;> rintro rfl <;> simp
  have h2 : (q = Fin.rev j) ↔ (Fin.rev q = j) := by
    constructor <;> rintro rfl <;> simp
  simp only [h1, h2]

end Langlands.Archimedean.GLPRV
