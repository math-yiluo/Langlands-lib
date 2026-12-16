import Langlands.Representation.Hecke.UnitaryCentralizer
import Langlands.Representation.Hecke.RenardIwahoriHeckeSubalgebraRefutationStatement
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryRelativeRootsProof
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryRationalMatricesStatement
import Langlands.LocalField.Examples.DyadicCyclotomic
import Langlands.BruhatTits.SpecialCompact.RankOneRootSpecialVertexStatement
import Langlands.BruhatTits.Cartan.RamifiedQuadraticTransversalStatement

/-! # The ramified hyperbolic plane over the dyadic quadratic field -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme.QuasiSplitUnitary
open Langlands.LocalField

namespace Langlands.Hecke.UnitaryCongruence

section Field
variable (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

local instance baseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance baseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance baseUltrametric : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

private theorem uniformizer_lt :
    letI := FiniteExtension.normedField F E
    ‖algebraMap F E (SplitTorusValuation.uniformizerUnit F : F)‖ < 1 := by
  change spectralNorm F E (algebraMap F E (uniformizer F)) < 1
  rw [spectralNorm_extends]
  have ho : FML.ord F 1 < FML.ord F (uniformizer F) := by simp
  have h : ‖uniformizer F‖ < ‖(1 : F)‖ := by
    rw [lt_iff_not_ge, LocalGalois.localNormedField_le, ← Valuation.Compatible.vle_iff_le,
      ← FML.ord_le_ord_iff]
    exact not_le.mpr ho
  simpa using h

private theorem norm_conjugate (c : E ≃ₐ[F] E) (x : E) :
    letI := FiniteExtension.normedField F E
    ‖c x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv c x).symm

private theorem proper_extension :
    letI := FiniteExtension.normedField F E
    ProperSpace E := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.normedAlgebra F E
  exact FiniteDimensional.proper F E

end Field

private theorem upper_shape {E : Type*} [Field E] (m : Matrix (Fin 2) (Fin 2) E) :
    (m 1 0 = 0 ∧ m 0 0 = 1 ∧ m 1 1 = 1) ↔ ∃ x, m = !![1,x;0,1] := by
  constructor
  · rintro ⟨h,k,l⟩
    refine ⟨m 0 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h,k,l]
  · rintro ⟨x,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

private theorem lower_shape {E : Type*} [Field E] (m : Matrix (Fin 2) (Fin 2) E) :
    (m 0 1 = 0 ∧ m 0 0 = 1 ∧ m 1 1 = 1) ↔ ∃ x, m = !![1,0;x,1] := by
  constructor
  · rintro ⟨h,k,l⟩
    refine ⟨m 1 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h,k,l]
  · rintro ⟨x,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

section Plane
variable {F E : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E))
  (c : E ≃ₐ[F] E)

local notation "S" => Gm (Spec (CommRingCat.of F))
local notation "G" => groupScheme b c
local notation "λ₀" => cocharacter b c

local instance : IsAffineHom (groupScheme b c).X.hom := isAffineHom_groupScheme b c
local instance : IsAffine (groupScheme b c).X.left := isAffine_of_isAffineHom (groupScheme b c).X.hom
local instance : TopologicalSpace (rationalPoints (groupScheme b c)) :=
  rationalPointTopology F (groupScheme b c).X

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem subgroups (hc : c ≠ AlgEquiv.refl) :
    standardLeviPoints λ₀ (𝟙 S) ∅ = (diagonal b c).carrier (Over.mk (𝟙 _)) ∧
    standardUnipotentPoints λ₀ (𝟙 S) ∅ = (upperUnipotent b c).carrier (Over.mk (𝟙 _)) ∧
    standardOppositeUnipotentPoints λ₀ (𝟙 S) ∅ = (lowerUnipotent b c).carrier (Over.mk (𝟙 _)) := by
  have hG := QuasiSplitUnitary.isConnectedReductive F E κ b c hc
  obtain ⟨hi,_,hν,_⟩ := relativeRootsStatement F E κ b c hc
  have hid : CommGroupScheme.groupHom (𝟙 S) ≫ λ₀ = λ₀ := Category.id_comp _
  have hinv : CommGroupScheme.groupHom (-(𝟙 S)) ≫ λ₀ = inverseCocharacter b c := by
    simpa only [neg_one_smul] using zsmul_comp_cocharacter b c (-1)
  refine ⟨?_,?_,?_⟩
  · rw [standardLeviPoints, standardLevi_empty_eq_torusCentralizer_of_generic _ _ hG hi hν,
      torusCentralizer_gm_eq_dynamicCentralizer, centralizer_cocharacter]
  · rw [standardUnipotentPoints, standardUnipotent_empty_eq_dynamic _ _ hG hi, hid,
      unipotent_cocharacter]
  · rw [standardOppositeUnipotentPoints, Set.image_empty, standardUnipotentPoints,
      standardUnipotent_empty_eq_dynamic _ _ hG hi, hinv, unipotent_inverseCocharacter]

include b in
set_option maxHeartbeats 1600000 in
private theorem refute_of_bounds (hmat : RationalMatricesStatement.{u})
    (hv : RankOneRootSpecialVertexStatement.{u})
    (ht : RamifiedQuadraticTransversalStatement.{u,u})
    (hc : c ≠ AlgEquiv.refl) (i w : E) (hi : c i = -i) (hi2 : i ^ 2 = -1)
    (hord : FML.ord F (Algebra.norm F w) = 1) :
    letI := FiniteExtension.normedField F E
    (0 < ‖(2 : E)‖ ∧ ‖(2 : E)‖ < 1) →
    (‖(2 : E)‖ < ‖w * c w‖ ∧ ‖w * c w‖ < 1) →
    (∀ x : E, ‖x‖ = 1 → ‖x * c x - 1‖ ≤ ‖(2 : E)‖) →
    (∀ x : E, c x = -x → ‖x‖ < 1 → ‖x‖ ^ 2 ≤ ‖(2 : E)‖) →
    ¬ RenardIwahoriHeckeSubalgebraFinitenessStatement.{u} := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.ultrametric F E
  let := proper_extension F E
  intro h2 hw hunit hskew
  have hG := QuasiSplitUnitary.isConnectedReductive F E κ b c hc
  obtain ⟨htor,hr,_,_⟩ := relativeRootsStatement F E κ b c hc
  have C := gmChamber hr
  have hni : ‖i‖ = 1 := by
    have hsq : ‖i‖ ^ 2 = 1 := by rw [← norm_pow, hi2, norm_neg, norm_one]
    nlinarith [norm_nonneg i]
  have hw0 : w ≠ 0 := by
    intro he
    have h := (h2.1.trans hw.1).ne'
    exact h (by rw [he, zero_mul, norm_zero])
  obtain ⟨hemb,hrange,hinv,hd,hu,hl,hdiag⟩ := hmat F E κ b c hc
  let P : Plane E (rationalPoints G) :=
    ⟨c.toRingEquiv, norm_conjugate F E c, i, hi, hni, h2.1, h2.2, hunit, hskew,
      rationalMatrixCoordinates b c, hinv⟩
  have R : P.Realized (standardLeviPoints λ₀ (𝟙 S) ∅) (standardUnipotentPoints λ₀ (𝟙 S) ∅)
      (standardOppositeUnipotentPoints λ₀ (𝟙 S) ∅) := by
    obtain ⟨hd',hu',hl'⟩ := subgroups b c hc
    rw [hd',hu',hl']
    exact ⟨hemb,hrange,hd,fun g => (hu g).trans (upper_shape _),
      fun g => (hl g).trans (lower_shape _)⟩
  have hs : SplitDiagonal λ₀ P := by
    intro t
    have h := hdiag ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm t)
    simp only [MulEquiv.apply_symm_apply] at h
    exact h
  have hπ := uniformizer_lt F E
  refine refute hG htor C P R (splitSection hs c.commutes hπ) (hv F G) ?_
  intro Z
  let w' := Units.mk0 w hw0
  refine escaping_of_two hG htor C P R (conjugation_involutive c) hs hπ (w := w') hw.1 hw.2 Z ?_
  exact fun e he hsplit => ht F G hG λ₀ htor hr Z E e he hsplit w' hord

end Plane

open DyadicCyclotomic in
set_option maxHeartbeats 1200000 in
theorem refutation_of_inputs (hmat : RationalMatricesStatement.{0})
    (hv : RankOneRootSpecialVertexStatement.{0})
    (ht : RamifiedQuadraticTransversalStatement.{0,0})
    (h : NormCongruenceStatement) : RenardIwahoriHeckeSubalgebraRefutationStatement := by
  obtain ⟨hc,hi,hi2,hord,h2,hw,hunit,hskew⟩ := h
  exact refute_of_bounds (Module.finBasis F (Matrix (Fin 2) (Fin 2) E)) c hmat hv ht
    hc i w hi hi2 hord h2 hw hunit hskew

end Langlands.Hecke.UnitaryCongruence
