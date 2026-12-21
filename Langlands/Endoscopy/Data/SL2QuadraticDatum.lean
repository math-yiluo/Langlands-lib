import Langlands.Endoscopy.Data.SL2EllipticTorus
import Langlands.Weil.Local.ExtensionWeil
import Langlands.Weil.Local.SepClosedTopology
import Langlands.LocalFactor.DeligneHenniartVirtualReduction

/-! # The endoscopic datum of SL₂ from a quadratic field extension -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open Weil.Local.SepClosed

universe u v w t

variable {F : Type u} {E : Type v} {K : Type w} [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K] {W : Type t} [Group W] [TopologicalSpace W]
  (τ : E →ₐ[F] K) (q : W →ₜ* (K ≃ₐ[F] K))

/-- The subgroup of `W` acting trivially on the chosen copy of `E`. -/
def weilStabilizer : Subgroup W := τ.fieldRange.fixingSubgroup.comap q.toMonoidHom

theorem mem_weilStabilizer (x : W) :
    x ∈ weilStabilizer τ q ↔ (q x).toAlgHom.comp τ = τ := by
  rw [weilStabilizer, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact AlgHom.ext fun y => h (τ y) ⟨y, rfl⟩
  · rintro h _ ⟨y, rfl⟩
    exact DFunLike.congr_fun h y

/-- For a quadratic extension, any two embeddings have the same stabilizer. -/
theorem weilStabilizer_independent (h₂ : Module.finrank F E = 2) (υ : E →ₐ[F] K) :
    weilStabilizer τ q = weilStabilizer υ q := by
  let : Algebra.IsQuadraticExtension F τ.fieldRange :=
    { finrank_eq_two' := τ.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans h₂ }
  have e : υ.fieldRange = τ.fieldRange := by
    let g := υ.comp τ.equivFieldRange.symm.toAlgHom
    have hg : g.comp τ.equivFieldRange.toAlgHom = υ := by ext y; simp [g]
    rw [← hg, ← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top,
      ← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_of_normal]
  unfold weilStabilizer
  rw [e]

variable [FiniteDimensional F E]

theorem weilStabilizer_isOpen : IsOpen (weilStabilizer τ q : Set W) := by
  have : FiniteDimensional F τ.fieldRange := τ.equivFieldRange.toLinearEquiv.finiteDimensional
  exact τ.fieldRange.fixingSubgroup_isOpen.preimage q.continuous

section Galois

variable [IsGalois F K] (hq : DenseRange q)

include hq in
theorem weilStabilizer_index : (weilStabilizer τ q).index = Module.finrank F E := by
  have : FiniteDimensional F τ.fieldRange := τ.equivFieldRange.toLinearEquiv.finiteDimensional
  rw [weilStabilizer,
    LocalFactor.NonabelianSystem.DeligneHenniart.subgroup_index_comap_of_denseRange
      (φ := q.toMonoidHom) hq _ τ.fieldRange.fixingSubgroup_isOpen,
    ← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact τ.equivFieldRange.toLinearEquiv.finrank_eq.symm

variable [IsTopologicalGroup W] (h₂ : Module.finrank F E = 2)

/-- The matrix datum for the quadratic extension and a dense Weil projection. -/
def quadraticDatum : StandardEndoscopicDatum (lgroup W) :=
  datum (weilStabilizer τ q) ((weilStabilizer_index τ q hq).trans h₂)
    (weilStabilizer_isOpen τ q)

theorem quadraticDatum_independent (υ : E →ₐ[F] K) :
    quadraticDatum τ q hq h₂ = quadraticDatum υ q hq h₂ := by
  unfold quadraticDatum
  congr 1
  exact weilStabilizer_independent τ q h₂ υ

end Galois

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsSepClosure F K] [IsSepClosed K]

/-- Use the local Weil group of the specified separable closure. -/
def localQuadraticDatum (τ : E →ₐ[F] K) (h₂ : Module.finrank F E = 2) :
    StandardEndoscopicDatum (lgroup (localWeilGroup F K)) :=
  quadraticDatum τ (localProjection F K) (localProjection_denseRange F K) h₂

end Local

section Padic

open Weil.Local

variable {p : ℕ} [Fact p.Prime] (A : PadicField.{u} p) (B : PadicField.{v} p)
    (j : A.Carrier →ₐ[Padic p] B.Carrier)

/-- Over p-adic fields this is exactly the image of the extension Weil map. -/
theorem weilStabilizer_eq_extensionWeilMap_range :
    letI := extensionAlgebra A B j
    weilStabilizer (extensionFieldAlgHom A B j) (Weil.Local.localProjection A) =
      (extensionWeilMap A B j).toMonoidHom.range := by
  let := extensionAlgebra A B j
  rw [extensionWeilMap_range, extensionGaloisMap_range]
  rfl

/-- The p-adic datum with the image of the actual extension map as subgroup. -/
def padicQuadraticDatum (h₂ : extensionDegree A B j = 2) :
    StandardEndoscopicDatum (lgroup (Weil.Local.localWeilGroup A)) :=
  datum (extensionWeilMap A B j).toMonoidHom.range
    ((extensionWeilMap_range_index A B j).trans h₂) (extensionWeilMap_range_isOpen A B j)

theorem padicQuadraticDatum_eq (h₂ : extensionDegree A B j = 2) :
    letI : CharZero A.Carrier :=
      charZero_of_injective_algebraMap (algebraMap (Padic p) A.Carrier).injective
    letI := extensionAlgebra A B j
    letI := extensionAlgebra_finiteDimensional A B j
    padicQuadraticDatum A B j h₂ =
      quadraticDatum (extensionFieldAlgHom A B j) (Weil.Local.localProjection A)
        (Weil.Local.localProjection_denseRange A) h₂ := by
  let : CharZero A.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) A.Carrier).injective
  let := extensionAlgebra A B j
  let := extensionAlgebra_finiteDimensional A B j
  unfold padicQuadraticDatum quadraticDatum
  congr 1
  exact (weilStabilizer_eq_extensionWeilMap_range A B j).symm

end Padic

end Langlands.Endoscopy.Data.SL2EllipticTorus
