import Langlands.Global.UnitaryMatrixModel
import Langlands.LocalField.PadicTowerModuleTopology
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints

/-!
# Field localizations of the signed unitary scheme

Use a basis of the quadratic extension carried to a basis of a quadratic
field over the completion. This describes the nonsplit places.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj Kronecker Matrix

set_option autoImplicit false

namespace Langlands.Global.UnitaryMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.GroupScheme.GeneralLinear
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks
open _root_.Langlands.Shimura.KottwitzDual (signedAntidiagonal)

variable {K L F E : Type u} [Field K] [Field L] [Algebra K L] [Field F] [Field E] [Algebra F E]
  {β : Module.Basis (Fin 2) K L} {σ : L ≃ₐ[K] L}
  {B : Module.Basis (Fin 2) F E} {τ : E ≃ₐ[F] E}

/-- Compatibility of the base and extension embeddings, chosen bases and automorphisms. -/
structure IsFieldPresentation (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L)
    (B : Module.Basis (Fin 2) F E) (τ : E ≃ₐ[F] E) (φ : K →+* F) (j : L →+* E) : Prop where
  commutes : ∀ x, j (algebraMap K L x) = algebraMap F E (φ x)
  basis : ∀ i, j (β i) = B i
  conjugation : ∀ x, j (σ x) = τ (j x)

namespace IsFieldPresentation

variable {φ : K →+* F} {j : L →+* E} (h : IsFieldPresentation β σ B τ φ j)

include h

theorem repr (x : L) (i : Fin 2) : B.repr (j x) i = φ (β.repr x i) := by
  have he : j x = ∑ k, φ (β.repr x k) • B k := by
    conv_lhs => rw [← β.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, h.commutes, h.basis]
  rw [he]
  exact congrFun (B.repr_sum_self (fun k => φ (β.repr x k))) i

theorem leftMul (x : L) :
    (Algebra.leftMulMatrix β x).map φ = Algebra.leftMulMatrix B (j x) := by
  ext r s
  simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, ← h.repr,
    map_mul, h.basis]

theorem trace (x : L) : φ (Algebra.trace K L x) = Algebra.trace F E (j x) := by
  rw [Algebra.trace_eq_matrix_trace β, Algebra.trace_eq_matrix_trace B, ← h.leftMul]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceGram_map : (traceGram β σ).map φ = traceGram B τ := by
  ext r s
  simp only [Matrix.map_apply, traceGram, Matrix.of_apply, h.trace,
    map_mul, h.conjugation, h.basis]

theorem gram_map (d : ℕ) : (gram β σ d).map φ = gram B τ d := by
  ext ⟨i, k⟩ ⟨l, r⟩
  have he := congrFun (congrFun h.traceGram_map k) r
  simp only [Matrix.map_apply] at he
  simp [gram, Matrix.kroneckerMap_apply, signedAntidiagonal, apply_ite φ, he]

theorem basisScalars_map (d : ℕ) (k : Fin 2) :
    (basisScalars β d k).map φ = basisScalars B d k := by
  have hx := h.leftMul (β k)
  rw [h.basis] at hx
  rw [basisScalars, basisScalars, realize_scalar, realize_scalar, ← hx]
  ext ⟨i, s⟩ ⟨l, r⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite φ]

end IsFieldPresentation

section Topology

variable [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] (B τ) (d : ℕ)

omit [IsTopologicalRing E] in
theorem continuous_realize : Continuous (realize B d) := by
  let _ : IsModuleTopology F (Matrix (Fin d) (Fin d) E) := by
    change IsModuleTopology F (Fin d → Fin d → E)
    infer_instance
  let _ : IsModuleTopology F (Matrix (Coord d) (Coord d) F) := by
    change IsModuleTopology F (Coord d → Coord d → F)
    infer_instance
  exact IsModuleTopology.continuous_of_linearMap (realize B d).toLinearMap

theorem continuous_unrealize : Continuous (unrealize B d) := by
  let _ := IsModuleTopology.toContinuousSMul F E
  have ha : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  refine continuous_matrix fun i l => ?_
  simp only [unrealize, Matrix.of_apply]
  refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun r _ => ?_
  exact (ha.comp (continuous_const.mul (continuous_id.matrix_elem (i, k) (l, r)))).mul
    continuous_const

variable [Algebra.IsSeparable F E]

omit [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] in
theorem symm_val (x : matrixGroup B τ d) :
    ((matrixEquiv B τ d).symm x).val.val = unrealize B d x.val.val := by
  obtain ⟨g, rfl⟩ := (matrixEquiv B τ d).surjective x
  rw [MulEquiv.symm_apply_apply]
  exact (unrealize_realize (β := B) g.val.val).symm

/-- Homeomorphism of the signed unitary group and the group of base-field matrices. -/
def matrixHomeomorph : QuasiSplitUnitary.groupOf τ d ≃ₜ* matrixGroup B τ d where
  toMulEquiv := matrixEquiv B τ d
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.2
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_realize B d).comp (Units.continuous_val.comp continuous_subtype_val)
    · exact (continuous_realize B d).comp (Units.continuous_coe_inv.comp continuous_subtype_val)
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.2
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun x : matrixGroup B τ d => ((matrixEquiv B τ d).symm x).val.val
      simp only [symm_val]
      exact (continuous_unrealize B d).comp (Units.continuous_val.comp continuous_subtype_val)
    · change Continuous fun x : matrixGroup B τ d => (((matrixEquiv B τ d).symm x)⁻¹).val.val
      simp only [← map_inv, symm_val]
      exact (continuous_unrealize B d).comp (Units.continuous_coe_inv.comp continuous_subtype_val)

end Topology

section Places

variable [NumberField K] [TopologicalSpace F] [IsTopologicalRing F]
  (i : Place K) (eF : F ≃+* placeCompletion K i)
  (he : Continuous eF) (he' : Continuous eF.symm) {j : L →+* E}

/-- The embedding of the number field in the selected copy of its completion. -/
def baseMap : K →+* F := eF.symm.toRingHom.comp (algebraMap K (placeCompletion K i))

variable (h : IsFieldPresentation β σ B τ (baseMap i eF) j) {d : ℕ}

def placeGL : GL (Coord d) F ≃ₜ* GL (Coord d) (placeCompletion K i) where
  toFun := Matrix.GeneralLinearGroup.map eF.toRingHom
  invFun := Matrix.GeneralLinearGroup.map eF.symm.toRingHom
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' := map_mul _
  continuous_toFun := Continuous.generalLinearGroup_map (f := eF.toRingHom) he
  continuous_invFun := Continuous.generalLinearGroup_map (f := eF.symm.toRingHom) he'

include h in
omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem map_mem_subgroup_iff (g : GL (Coord d) F) :
    Matrix.GeneralLinearGroup.map eF.toRingHom g ∈
      HermitianIsometry.subgroup (R := CommRingCat.of K)
        (gram β σ d) (basisScalars β d) (placeCompletion K i) ↔
    g ∈ matrixGroup B τ d := by
  rw [HermitianIsometry.map_mem_subgroup_iff (baseMap i eF) eF
    (fun x => eF.apply_symm_apply _) g, h.gram_map, mem_matrixGroup_iff]
  simp only [h.basisScalars_map]

variable [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
  [Algebra.IsSeparable F E]

/-- Localization at a place where the quadratic algebra remains a field. -/
def pointsHomeomorph :
    QuasiSplitUnitary.groupOf τ d ≃ₜ* PlaceGroupPoints K (groupScheme β σ d) i :=
  (matrixHomeomorph B τ d).trans
    ((QuotientIntegration.subgroupContinuousMulEquiv (placeGL i eF he he') _ _
      (map_mem_subgroup_iff i eF h)).trans
      (HermitianIsometry.affinePointsHomeomorph (R := CommRingCat.of K)
        (gram β σ d) (basisScalars β d) (placeCompletion K i)).symm)

theorem affinePointsEquiv_pointsHomeomorph (g : QuasiSplitUnitary.groupOf τ d) :
    (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of K)
        (gram β σ d) (basisScalars β d) (placeCompletion K i)
        (pointsHomeomorph i eF he he' h g)).val =
      Matrix.GeneralLinearGroup.map eF.toRingHom (realizeGL B d g.val) := by
  have hx := (HermitianIsometry.affinePointsHomeomorph (R := CommRingCat.of K)
    (gram β σ d) (basisScalars β d) (placeCompletion K i)).apply_symm_apply
      (QuotientIntegration.subgroupContinuousMulEquiv (placeGL i eF he he') _ _
        (map_mem_subgroup_iff i eF h) (matrixHomeomorph B τ d g))
  exact congrArg Subtype.val hx

variable {b : SplitBC.Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)

theorem pointsHomeomorph_mem_parabolic_iff (g : QuasiSplitUnitary.groupOf τ (SplitBC.size b n)) :
    pointsHomeomorph i eF he he' h g ∈
      ((standardParabolic β σ b n c).affinePointsTarget
        (standardParabolicHom β σ b n c) (placeCompletion K i)).range ↔
      g.val ∈ (shape (SplitBC.cutLabel b c)).parabolic E := by
  rw [HermitianIsometry.mem_range_parabolicHom_iff, affinePointsEquiv_pointsHomeomorph,
    ← glRingEquiv_eq_map eF, glRingEquiv_mem_blockParabolicSubgroup_iff]
  exact realizeGL_mem_parabolic_iff B b n c g.val

theorem pointsHomeomorph_mem_levi_iff (g : QuasiSplitUnitary.groupOf τ (SplitBC.size b n)) :
    pointsHomeomorph i eF he he' h g ∈
      ((standardLevi β σ b n c).affinePointsTarget
        (standardLeviHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K i)).range ↔
      g.val ∈ (shape (SplitBC.cutLabel b c)).leviSubgroup E := by
  rw [HermitianIsometry.mem_range_levi_iff, affinePointsEquiv_pointsHomeomorph,
    ← glRingEquiv_eq_map eF, glRingEquiv_mem_blockLeviSubgroup_iff]
  exact realizeGL_mem_levi_iff B b n c g.val

theorem pointsHomeomorph_mem_unipotent_iff (g : QuasiSplitUnitary.groupOf τ (SplitBC.size b n)) :
    pointsHomeomorph i eF he he' h g ∈
      ((standardUnipotent β σ b n c).affinePointsTarget
        (standardUnipotentHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K i)).range ↔
      g.val ∈ (shape (SplitBC.cutLabel b c)).unipotentSubgroup E := by
  rw [HermitianIsometry.mem_range_unipotent_iff, affinePointsEquiv_pointsHomeomorph,
    ← glRingEquiv_eq_map eF, glRingEquiv_mem_blockUnipotentSubgroup_iff]
  exact realizeGL_mem_unipotent_iff B b n c g.val

end Places

section Finite

open scoped Langlands.PadicField.CanonicalLocalField
attribute [local instance] SplitBC.padic_charZero

variable [NumberField K] (v : FinitePlace K) {p : ℕ} [Fact p.Prime]
  (P Q : PadicField.{u} p) [Algebra P.Carrier Q.Carrier]
  [Algebra.IsQuadraticExtension P.Carrier Q.Carrier] [IsScalarTower (Padic p) P.Carrier Q.Carrier]
  (eP : P.Carrier ≃+* placeCompletion K (.inr v)) (he : Continuous eP) (he' : Continuous eP.symm)
  {C : Module.Basis (Fin 2) P.Carrier Q.Carrier} {j : L →+* Q.Carrier}
  (h : IsFieldPresentation β σ C (QuasiSplitUnitary.conjugation P Q) (baseMap (.inr v) eP) j)
  {b : SplitBC.Family} {n : ℕ}

/-- The p-adic unitary matrix model at a nonsplit finite place, using
the chosen field and basis identifications. -/
def finitePointsHomeomorph :
    QuasiSplitUnitary.points P Q b n ≃ₜ*
      PlaceGroupPoints K (groupScheme β σ (SplitBC.size b n)) (.inr v) := by
  letI := PadicField.padicTowerModuleTopology p P Q
  exact pointsHomeomorph (.inr v) eP he he' h

variable (c : EvenOrthogonal.Cuts n)

theorem finitePointsHomeomorph_mem_parabolic_iff (g : QuasiSplitUnitary.points P Q b n) :
    finitePointsHomeomorph v P Q eP he he' h g ∈
      ((standardParabolic β σ b n c).affinePointsTarget
        (standardParabolicHom β σ b n c) (placeCompletion K (.inr v))).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic P Q b c).P := by
  let _ := PadicField.padicTowerModuleTopology p P Q
  exact pointsHomeomorph_mem_parabolic_iff (.inr v) eP he he' h c g

theorem finitePointsHomeomorph_mem_levi_iff (g : QuasiSplitUnitary.points P Q b n) :
    finitePointsHomeomorph v P Q eP he he' h g ∈
      ((standardLevi β σ b n c).affinePointsTarget
        (standardLeviHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K (.inr v))).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic P Q b c).M := by
  let _ := PadicField.padicTowerModuleTopology p P Q
  exact pointsHomeomorph_mem_levi_iff (.inr v) eP he he' h c g

theorem finitePointsHomeomorph_mem_unipotent_iff (g : QuasiSplitUnitary.points P Q b n) :
    finitePointsHomeomorph v P Q eP he he' h g ∈
      ((standardUnipotent β σ b n c).affinePointsTarget
        (standardUnipotentHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K (.inr v))).range ↔
      g ∈ (QuasiSplitUnitary.standardParabolic P Q b c).N := by
  let _ := PadicField.padicTowerModuleTopology p P Q
  exact pointsHomeomorph_mem_unipotent_iff (.inr v) eP he he' h c g

end Finite

end Langlands.Global.UnitaryMatrixModel
