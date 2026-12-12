import Langlands.Algebra.TensorNorm
import Langlands.Cohomology.KernelCocycleQuotient
import Mathlib.FieldTheory.Galois.Basic

/-! # The norm resolution for a similitude torus -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

open Langlands.Cohomology.KernelCocycle
open Langlands.Algebra (tensorNormUnits tensorNormUnits_naturality)

universe u

variable {k K P : Type u} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P]

section Coefficients

variable (k K P) (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

/-- The fixed-algebra coordinates before imposing the similitude equation. -/
abbrev FixedAlgebra := K ⊗[k] R

/-- The centralizer-algebra coordinates before imposing the similitude equation. -/
abbrev CentralizerAlgebra := P ⊗[K] FixedAlgebra k K R

/-- The units of the centralizer algebra with a supplied scalar multiplier. -/
abbrev Ambient := (CentralizerAlgebra k K P R)ˣ × Rˣ

variable {k R S T}

/-- Change the coefficient algebra in the fixed-algebra coordinates. -/
abbrev fixedMap (f : R →ₐ[k] S) : FixedAlgebra k K R →ₐ[K] FixedAlgebra k K S :=
  Algebra.TensorProduct.lTensor (S := K) K f

/-- Change the coefficient algebra in the centralizer-algebra coordinates. -/
abbrev centralizerMap (f : R →ₐ[k] S) : CentralizerAlgebra k K P R →ₐ[P]
    CentralizerAlgebra k K P S :=
  Algebra.TensorProduct.lTensor (S := P) P (fixedMap K f)

variable {K P}

@[simp] theorem fixedMap_id : fixedMap K (AlgHom.id k R) = AlgHom.id K (FixedAlgebra k K R) := by
  exact Algebra.TensorProduct.map_id

@[simp] theorem fixedMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    fixedMap K (g.comp f) = (fixedMap K g).comp (fixedMap K f) :=
  Algebra.TensorProduct.map_id_comp g f

@[simp] theorem centralizerMap_id :
    centralizerMap K P (AlgHom.id k R) = AlgHom.id P (CentralizerAlgebra k K P R) := by
  change Algebra.TensorProduct.lTensor (S := P) P (fixedMap K (AlgHom.id k R)) = _
  rw [fixedMap_id]
  exact Algebra.TensorProduct.map_id

@[simp] theorem centralizerMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    centralizerMap K P (g.comp f) = (centralizerMap K P g).comp (centralizerMap K P f) := by
  change Algebra.TensorProduct.lTensor (S := P) P (fixedMap K (g.comp f)) = _
  rw [fixedMap_comp]
  exact Algebra.TensorProduct.map_id_comp _ _

/-- Scalar units in the fixed algebra. -/
def scalarUnits : Rˣ →* (FixedAlgebra k K R)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] FixedAlgebra k K R).toMonoidHom

variable (k K P R)

/-- The norm divided by the scalar multiplier. -/
def resolution [FiniteDimensional K P] : Ambient k K P R →* (FixedAlgebra k K R)ˣ :=
  (tensorNormUnits K P (FixedAlgebra k K R)).comp (MonoidHom.fst _ _) /
    (scalarUnits (K := K)).comp (MonoidHom.snd _ _)

@[simp] theorem resolution_apply [FiniteDimensional K P] (x : Ambient k K P R) :
    resolution k K P R x = tensorNormUnits K P (FixedAlgebra k K R) x.1 / scalarUnits x.2 :=
  rfl

variable [FiniteDimensional K P]

/-- The coefficient norm quotient attached to the norm resolution. -/
abbrev NormQuotient := (FixedAlgebra k K R)ˣ ⧸ (resolution k K P R).range

variable {k K P R}

/-- Coefficient change on both factors of the ambient units. -/
def ambientMap (f : R →ₐ[k] S) : Ambient k K P R →* Ambient k K P S :=
  (Units.map (centralizerMap K P f).toMonoidHom).prodMap (Units.map f.toMonoidHom)

/-- The norm resolution commutes with coefficient change. -/
theorem resolution_map (f : R →ₐ[k] S) (x : Ambient k K P R) :
    resolution k K P S (ambientMap f x) =
      Units.map (fixedMap K f).toMonoidHom (resolution k K P R x) := by
  rw [resolution_apply, resolution_apply, map_div]
  change tensorNormUnits K P (FixedAlgebra k K S)
        (Units.map (centralizerMap K P f).toMonoidHom x.1) / scalarUnits (Units.map f.toMonoidHom x.2) = _
  rw [tensorNormUnits_naturality]
  rfl

end Coefficients

section Galois

variable {F E : Type u} [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

@[instance_reducible]
private def unitAction {Γ A : Type*} [Group Γ] [CommGroup A] (act : Γ → A →* A)
    (h₁ : ∀ a, act 1 a = a) (hm : ∀ σ τ a, act (σ * τ) a = act σ (act τ a)) :
    MulDistribMulAction Γ A where
  smul σ a := act σ a
  one_smul := h₁
  mul_smul := hm
  smul_one σ := map_one (act σ)
  smul_mul σ := map_mul (act σ)

/-- The coefficient Galois action on the fixed-algebra units. -/
scoped instance fixedUnitsAction : MulDistribMulAction (E ≃ₐ[F] E) (FixedAlgebra k K E)ˣ :=
  unitAction (fun σ => Units.map (fixedMap K (σ.toAlgHom.restrictScalars k)).toMonoidHom)
    (fun x => by
      change Units.map (fixedMap K (AlgHom.id k E)).toMonoidHom x = x
      rw [fixedMap_id]
      rfl)
    (fun σ τ x => by
      change Units.map (fixedMap K ((σ.toAlgHom.restrictScalars k).comp
        (τ.toAlgHom.restrictScalars k))).toMonoidHom x = _
      rw [fixedMap_comp]
      rfl)

/-- The coefficient Galois action on the centralizer-algebra units. -/
scoped instance centralizerUnitsAction :
    MulDistribMulAction (E ≃ₐ[F] E) (CentralizerAlgebra k K P E)ˣ :=
  unitAction (Γ := E ≃ₐ[F] E) (A := (CentralizerAlgebra k K P E)ˣ)
    (fun σ => Units.map (centralizerMap K P (σ.toAlgHom.restrictScalars k)).toMonoidHom)
    (fun x => by
      change Units.map (centralizerMap K P (AlgHom.id k E)).toMonoidHom x = x
      rw [centralizerMap_id]
      rfl)
    (fun σ τ x => by
      change Units.map (centralizerMap K P ((σ.toAlgHom.restrictScalars k).comp
        (τ.toAlgHom.restrictScalars k))).toMonoidHom x = _
      rw [centralizerMap_comp]
      rfl)

variable [FiniteDimensional K P]

/-- Equivariance of the norm resolution for the coefficient Galois action. -/
theorem resolution_smul (σ : E ≃ₐ[F] E) (x : Ambient k K P E) :
    resolution k K P E (σ • x) = σ • resolution k K P E x :=
  resolution_map (σ.toAlgHom.restrictScalars k) x

/-- The coefficient map on the target of the resolution. -/
abbrev extendFixed : (FixedAlgebra k K F)ˣ →* (FixedAlgebra k K E)ˣ :=
  Units.map (fixedMap K (IsScalarTower.toAlgHom k F E)).toMonoidHom

/-- The crossed-cocycle cohomology of the kernel of the similitude norm resolution. -/
def TorusCohomology :=
  firstCohomology (Γ := E ≃ₐ[F] E) (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
    (resolution k K P E) (resolution_smul (k := k) (K := K) (P := P) (F := F) (E := E))

@[instance_reducible]
private def cohomologyGroup {Γ A B : Type u} [Group Γ] [CommGroup A] [CommGroup B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] (f : A →* B)
    (hf : ∀ (σ : Γ) (x : A), f (σ • x) = σ • f x) :
    CommGroup (firstCohomology f hf) :=
  QuotientGroup.Quotient.commGroup (coboundaries f hf).range

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
/-- The quotient group structure on the torus cohomology. -/
scoped instance torusCohomologyGroup :
    CommGroup (TorusCohomology (k := k) (K := K) (P := P) (F := F) (E := E)) := by
  let group := cohomologyGroup (Γ := E ≃ₐ[F] E) (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
    (resolution k K P E) (resolution_smul (k := k) (K := K) (P := P) (F := F) (E := E))
  exact group

end Galois

set_option maxHeartbeats 800000 in
/-- The determinant norm quotient identifies with the first cohomology of
the norm resolution over a finite Galois cover on which the norm is onto. -/
def SimilitudeTorusCohomology (k K P F E : Type u) [Field k] [Field K] [Field P] [Algebra k K]
    [Algebra K P] [Algebra k P] [IsScalarTower k K P] [FiniteDimensional k K] [FiniteDimensional K P]
    [Field F] [CharZero F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E] : Prop :=
  Function.Surjective (tensorNormUnits K P (FixedAlgebra k K E)) →
  ∃ e : NormQuotient k K P F ≃* TorusCohomology (k := k) (K := K) (P := P) (F := F) (E := E),
    ∀ (a : (FixedAlgebra k K F)ˣ) (x : Ambient k K P E)
      (_ : resolution k K P E x = extendFixed a),
      ∃ (h : x ∈ lifts (A := Ambient k K P E) (B := (FixedAlgebra k K E)ˣ)
          (E ≃ₐ[F] E) (resolution k K P E)),
        e (QuotientGroup.mk (s := (resolution k K P F).range) a) =
          QuotientGroup.mk (boundary (Γ := E ≃ₐ[F] E) (A := Ambient k K P E)
            (B := (FixedAlgebra k K E)ˣ) (resolution k K P E)
            (resolution_smul (k := k) (K := K) (P := P) (F := F) (E := E)) ⟨x, h⟩)

end Langlands.BaseChange.Unitary.SimilitudeTorus
