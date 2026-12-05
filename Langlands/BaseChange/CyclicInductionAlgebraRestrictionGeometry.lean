import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Langlands.BaseChange.FiniteAlgebraUnits

/-! # Restriction and regular conjugacy over a finite algebra

For restriction of scalars from a finite commutative algebra, coordinatewise
algebra automorphisms give lower conjugators. Upper orbits over the regular
locus of restriction are closed embeddings. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Matrix Module _root_.Topology _root_.Polynomial
open Langlands.JacquetLanglands Langlands.TraceFormula Langlands.QuotientIntegration
  Langlands.HarmonicAnalysis.UnitConjugation

universe u v

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E] {m d : ℕ}

/-- The column space of `M_m(E)` in restriction-of-scalars coordinates. -/
def algebraRestrictionColumnBasis (b : Basis (Fin d) F E) (m : ℕ) :
    Basis (Fin (m * d)) F (Fin m → E) :=
  (b.smulTower' (Pi.basisFun E (Fin m))).reindex finProdFinEquiv

theorem algebraRestrictionMatrixAlgHom_eq_toMatrix (b : Basis (Fin d) F E)
    (A : Matrix (Fin m) (Fin m) E) :
    algebraRestrictionMatrixAlgHom b m A =
      LinearMap.toMatrixAlgEquiv (algebraRestrictionColumnBasis b m)
        ((Matrix.toLinAlgEquiv' A).restrictScalars F) := by
  let c := b.smulTower' (Pi.basisFun E (Fin m))
  let L := Matrix.toLinAlgEquiv' A
  have hL : LinearMap.toMatrix (Pi.basisFun E (Fin m)) (Pi.basisFun E (Fin m)) L = A :=
    LinearMap.toMatrix'_toLin' A
  have heq : LinearMap.toMatrix c c (L.restrictScalars F) =
      (A.map (Algebra.leftMulMatrix b)).comp _ _ _ _ _ := by
    rw [LinearMap.restrictScalars_toMatrix, hL]
  ext i j
  change ((A.map (Algebra.leftMulMatrix b)).comp (Fin m) (Fin m) (Fin d) (Fin d) F)
      (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) = _
  rw [← heq, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply]
  simp only [algebraRestrictionColumnBasis, Basis.repr_reindex_apply, Basis.reindex_apply, c, L]

theorem algebraRestrictionMatrixAlgHom_injective_of_field (b : Basis (Fin d) F E) (m : ℕ) :
    Function.Injective (algebraRestrictionMatrixAlgHom b m) := by
  intro A B h
  rw [algebraRestrictionMatrixAlgHom_eq_toMatrix, algebraRestrictionMatrixAlgHom_eq_toMatrix] at h
  have he := (LinearMap.toMatrixAlgEquiv (algebraRestrictionColumnBasis b m)).injective h
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  exact fun y => LinearMap.congr_fun he y

/-- The lower unit corresponding to coordinatewise `τ` on the upper column space. -/
def algebraRestrictionAut (b : Basis (Fin d) F E) (m : ℕ) (τ : E ≃ₐ[F] E) :
    GeneralLinear (m * d) F :=
  Units.map (LinearMap.toMatrixAlgEquiv (algebraRestrictionColumnBasis b m)).toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (LinearEquiv.piCongrRight fun _ : Fin m => τ.toLinearEquiv))

/-- The normalizer determinant is the determinant on one column raised to the upper rank. -/
theorem determinant_algebraRestrictionAut (b : Basis (Fin d) F E) (m : ℕ) (τ : E ≃ₐ[F] E) :
    (GeneralLinear.determinant (algebraRestrictionAut b m τ) : F) =
      LinearMap.det τ.toLinearMap ^ m := by
  let : Module.Finite F E := Module.Finite.of_basis b
  change (LinearMap.toMatrix (algebraRestrictionColumnBasis b m)
    (algebraRestrictionColumnBasis b m)
    (LinearMap.pi fun i : Fin m => τ.toLinearMap.comp (LinearMap.proj i))).det = _
  rw [LinearMap.det_toMatrix, LinearMap.det_pi]
  simp

/-- Entrywise automorphisms on the upper algebra act by conjugation after restriction. -/
theorem algebraRestrictionEmbedding_entrywiseAut (b : Basis (Fin d) F E) (τ : E ≃ₐ[F] E)
    (h : GeneralLinear m E) :
    algebraRestrictionEmbedding b m (entrywiseAut τ m h) =
      algebraRestrictionAut b m τ * algebraRestrictionEmbedding b m h *
        (algebraRestrictionAut b m τ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  let c := algebraRestrictionColumnBasis b m
  let T : Module.End F (Fin m → E) :=
    LinearMap.pi fun i => τ.toLinearMap.comp (LinearMap.proj i)
  change algebraRestrictionMatrixAlgHom b m (h.val.map τ.toRingHom) *
    LinearMap.toMatrixAlgEquiv c T =
      LinearMap.toMatrixAlgEquiv c T * algebraRestrictionMatrixAlgHom b m h.val
  rw [algebraRestrictionMatrixAlgHom_eq_toMatrix, algebraRestrictionMatrixAlgHom_eq_toMatrix,
    ← map_mul, ← map_mul]
  refine congrArg (LinearMap.toMatrixAlgEquiv c) ?_
  apply LinearMap.ext
  intro y
  funext i
  change ((h.val.map (τ : E → E)) *ᵥ (fun j => τ (y j))) i = τ ((h.val *ᵥ y) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

section Topology

variable [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [TopologicalSpace E] [IsModuleTopology F E]

/-- The entrywise action on a finite algebra with its module topology. -/
def algebraEntrywiseContinuousAut (τ : E ≃ₐ[F] E) (m : ℕ) :
    GeneralLinear m E ≃ₜ* GeneralLinear m E where
  toMulEquiv := entrywiseAut τ m
  continuous_toFun := continuous_entrywiseAut_of_isModuleTopology τ m
  continuous_invFun := continuous_entrywiseAut_of_isModuleTopology τ.symm m

private theorem isClosedEmbedding_algebraRestrictionMatrixAlgHom (b : Basis (Fin d) F E) (m : ℕ) :
    IsClosedEmbedding (algebraRestrictionMatrixAlgHom b m) := by
  let : ContinuousAdd E := IsModuleTopology.toContinuousAdd F E
  let : IsModuleTopology F (Matrix (Fin (m * d)) (Fin (m * d)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin (m * d) → Fin (m * d) → F))
  let : IsModuleTopology F (Matrix (Fin m) (Fin m) E) :=
    inferInstanceAs (IsModuleTopology F (Fin m → Fin m → E))
  let f := (algebraRestrictionMatrixAlgHom b m).toLinearMap
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraRestrictionMatrixAlgHom_injective_of_field b m))
  have hleft : Function.LeftInverse r f := LinearMap.congr_fun hr
  exact hleft.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
    (IsModuleTopology.continuous_of_linearMap f)

/-- Restriction of scalars for a finite algebra is a closed group embedding. -/
theorem isClosedEmbedding_algebraRestrictionEmbedding (b : Basis (Fin d) F E) (m : ℕ) :
    IsClosedEmbedding (algebraRestrictionEmbedding b m) := by
  let : Module.Finite F E := Module.Finite.of_basis b
  let : IsTopologicalRing E := IsModuleTopology.isTopologicalRing F E
  have h := isClosedEmbedding_algebraRestrictionMatrixAlgHom b m
  let : T2Space (Matrix (Fin m) (Fin m) E) := h.isEmbedding.t2Space
  exact h.units_map

/-- If the restricted element is regular semisimple, its upper conjugacy orbit is
closed and has the topology of the centralizer quotient. -/
theorem isClosedEmbedding_algebraRestriction_regularOrbit (b : Basis (Fin d) F E)
    (γ : GeneralLinear m E) (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ id) := by
  let A := Matrix (Fin m) (Fin m) E
  let : Module.Finite F E := Module.Finite.of_basis b
  let : Module.Finite F A := inferInstanceAs (Module.Finite F (Fin m → Fin m → E))
  let : IsModuleTopology F A := inferInstanceAs (IsModuleTopology F (Fin m → Fin m → E))
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := (isClosedEmbedding_algebraRestrictionMatrixAlgHom b m).isEmbedding.t2Space
  let hu := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : IsOpenUnits A := ⟨hu⟩
  let ρ := algebraRestrictionMatrixAlgHom b m
  let p := (ρ γ.val).charpoly
  have hp : p.Separable := hγ
  have hroot : aeval γ.val p = 0 := by
    apply algebraRestrictionMatrixAlgHom_injective_of_field b m
    rw [← aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly _
  have horbit := isClosedEmbedding_orbitalPoint_of_separable p hp γ.val hroot
  have hc : twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ =
      conjugationCentralizer γ.val := by
    rw [twistedCentralizer_id]
    ext t
    rw [Subgroup.mem_centralizer_singleton_iff, mem_conjugationCentralizer_iff]
    exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  let e : LeftQuotient (twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ) ≃ₜ
      LeftQuotient (conjugationCentralizer γ.val) :=
    Homeomorph.Quotient.congr (Homeomorph.refl (GeneralLinear m E)) (fun a z => by
      simp only [Homeomorph.refl_apply, id_eq]
      rw [hc])
  have he : (Units.val : Aˣ → A) ∘
      twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ id =
        orbitalPoint γ.val ∘ e := by
    funext q
    induction q using Quotient.inductionOn with
    | h t => rfl
  exact IsClosedEmbedding.of_comp hu.isEmbedding (by rw [he]; exact horbit.comp e.isClosedEmbedding)

end Topology

/-- Restriction of scalars realizes entrywise automorphisms by conjugation and has
closed embeddings of the upper group and of the upper orbits regular below. -/
def CyclicInductionAlgebraRestrictionGeometryStatement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [CommRing E] [Algebra F E]
    (m d : ℕ) (b : Basis (Fin d) F E),
    (∀ τ : E ≃ₐ[F] E,
      (GeneralLinear.determinant (algebraRestrictionAut b m τ) : F) =
        LinearMap.det τ.toLinearMap ^ m ∧
      ∀ h : GeneralLinear m E,
        algebraRestrictionEmbedding b m (entrywiseAut τ m h) =
          algebraRestrictionAut b m τ * algebraRestrictionEmbedding b m h *
            (algebraRestrictionAut b m τ)⁻¹) ∧
    ∀ [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
      [TopologicalSpace E] [IsModuleTopology F E],
      IsClosedEmbedding (algebraRestrictionEmbedding b m) ∧
        ∀ γ : GeneralLinear m E, IsRegularSemisimple (algebraRestrictionEmbedding b m γ) →
          IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id (GeneralLinear m E)) γ id)

theorem cyclicInductionAlgebraRestrictionGeometry :
    CyclicInductionAlgebraRestrictionGeometryStatement.{u, v} := by
  intro F E _ _ _ m d b
  refine ⟨fun τ => ⟨determinant_algebraRestrictionAut b m τ,
    algebraRestrictionEmbedding_entrywiseAut b τ⟩, ?_⟩
  intro _ _ _ _ _
  exact ⟨isClosedEmbedding_algebraRestrictionEmbedding b m,
    isClosedEmbedding_algebraRestriction_regularOrbit b⟩

end Langlands.BaseChange
