import Langlands.BaseChange.Unitary.SimilitudeFiniteWeakApproximationStatement
import Langlands.BaseChange.Unitary.SimilitudeMultiplierApproximation
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Unitary.SimilitudePointTopology

/-! # Finite weak approximation for unitary similitudes -/

noncomputable section

open _root_.Algebra AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Shimura
open Langlands.GroupScheme.SU3Root
open Topology
open scoped TensorProduct CategoryTheory.MonObj NumberField

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

section Topology

variable {k A L : Type} [Field k] [Ring A] [Algebra k A] [Field L] [Algebra k L]
    (s : AlgebraInvolution k A)

private def scalarPoint (a : Lˣ) : s.Points L := (s.baseChange L).scalarSimilitude a

private theorem continuous_scalarPoint [Module.Finite k A] [TopologicalSpace L] [IsTopologicalRing L] :
    Continuous (scalarPoint s : Lˣ → s.Points L) := by
  let : TopologicalSpace (L ⊗[k] A) := moduleTopology L (L ⊗[k] A)
  let : ContinuousAdd (L ⊗[k] A) := IsModuleTopology.toContinuousAdd L _
  have h : Continuous (algebraMap L (L ⊗[k] A)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap L (L ⊗[k] A))
  have hu := h.units_map (algebraMap L (L ⊗[k] A)).toMonoidHom
  exact (hu.prodMk (continuous_id.pow 2)).subtype_mk fun a => (scalarPoint s a).property

private theorem diagonalPoints_scalarPoint (a : kˣ) :
    s.diagonalPoints L (s.scalarSimilitude a) = scalarPoint s (Units.map (algebraMap k L).toMonoidHom a) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact ((Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).commutes (a : k)).trans
      (IsScalarTower.algebraMap_apply k L (L ⊗[k] A) (a : k))
  · exact map_pow (Units.map (algebraMap k L).toMonoidHom) a 2

end Topology

section Approximation

variable {k P A : Type} [Field k] [NumberField k] [Field P] [Algebra k P]
    [IsQuadraticExtension k P] [Algebra.IsSeparable k P]
    [Ring A] [Algebra k A] [Algebra P A] [IsScalarTower k P A] [FiniteDimensional P A]
    [Algebra.IsCentral P A] [IsSimpleRing A]
    (s : AlgebraInvolution k A)
    (hs : ∀ x : P, s (algebraMap P A x) = algebraMap P A (conjugation k P x))

private theorem exists_units_mem_open (S : Finset (FinitePlace k)) (hS : S.Nonempty)
    (U : ∀ v : S, Set (FiniteCompletion k v.val)ˣ) (hU : ∀ v, IsOpen (U v))
    (hn : ∀ v, (U v).Nonempty) :
    ∃ a : kˣ, ∀ v : S, Units.map (algebraMap k (FiniteCompletion k v.val)).toMonoidHom a ∈ U v := by
  obtain ⟨a, ha, _⟩ := AdelicFunctoriality.exists_algebraMap_mem_open S (fun v => Units.val '' U v)
    (fun v => IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (hU v))
    (fun v => (hn v).image Units.val) (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => ⟨1, trivial⟩)
  have ha0 : a ≠ 0 := by
    obtain ⟨v, hv⟩ := hS
    obtain ⟨u, _, hu⟩ := ha ⟨v, hv⟩
    rintro rfl
    exact u.ne_zero (hu.trans (map_zero _))
  refine ⟨Units.mk0 a ha0, fun v => ?_⟩
  obtain ⟨u, hu, he⟩ := ha v
  have h : Units.map (algebraMap k (FiniteCompletion k v.val)).toMonoidHom (Units.mk0 a ha0) = u :=
    Units.ext he.symm
  exact h.symm ▸ hu

include hs in
private theorem exists_similitude_mem_open {d : ℕ} (b : Module.Basis (Fin d) k A)
    (S : Finset (FinitePlace k)) (U : ∀ v : S, Set (s.Points (FiniteCompletion k v.val)))
    (hU : ∀ v, IsOpen (U v)) (g : ∀ v : S, s.Points (FiniteCompletion k v.val))
    (hg : ∀ v, g v ∈ U v) : ∃ g₀ : s.similitudes,
      ∀ v : S, s.diagonalPoints (FiniteCompletion k v.val) g₀ ∈ U v := by
  classical
  by_cases hS : S.Nonempty
  · let : Module.Finite k A := Module.Finite.of_basis b
    let K (v : S) := FiniteCompletion k v.val
    obtain ⟨g₀, hg₀⟩ := exists_similitude_multiplier_squareClasses s hs S g
    let g₀Local (v : S) := s.diagonalPoints (K v) g₀
    let q (v : S) : s.Points (K v) := (g₀Local v)⁻¹ * g v
    have hlift (v : S) : ∃ u : (K v)ˣ × (s.baseChange (K v)).unitary,
        (s.baseChange (K v)).scalarUnitaryProduct u = q v := by
      apply ((s.baseChange (K v)).mem_scalarUnitaryProduct_range_iff (q v)).mpr
      change IsSquare (AlgebraInvolution.Points.multiplier s (K v) ((g₀Local v)⁻¹ * g v))
      rw [map_mul, map_inv, AlgebraInvolution.diagonalPoints_multiplier]
      simpa only [div_eq_mul_inv, mul_comm] using hg₀ v
    choose u hu using hlift
    let uv (v : S) : s.Points (K v) := (s.baseChange (K v)).unitaryInclusion (u v).2
    let F (v : S) (a : (K v)ˣ) := g₀Local v * (scalarPoint s a * uv v)
    let V (v : S) := F v ⁻¹' U v
    have hV (v : S) : IsOpen (V v) :=
      (hU v).preimage (continuous_const.mul ((continuous_scalarPoint s).mul continuous_const))
    have hV₀ (v : S) : (u v).1 ∈ V v := by
      have he : scalarPoint s (u v).1 * uv v = q v := hu v
      change g₀Local v * (scalarPoint s (u v).1 * uv v) ∈ U v
      rw [he]
      change g₀Local v * ((g₀Local v)⁻¹ * g v) ∈ U v
      rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact hg v
    obtain ⟨a, ha⟩ := exists_units_mem_open S hS V hV (fun v => ⟨_, hV₀ v⟩)
    let g₁ := g₀ * s.scalarSimilitude a
    let W (v : S) : Set (s.Points (K v)) := (fun x => s.diagonalPoints (K v) g₁ * x) ⁻¹' U v
    have hW (v : S) : IsOpen (W v) := (hU v).preimage (continuous_const.mul continuous_id)
    have hW₀ (v : S) : uv v ∈ W v := by
      change s.diagonalPoints (K v) (g₀ * s.scalarSimilitude a) * uv v ∈ U v
      rw [map_mul, diagonalPoints_scalarPoint, mul_assoc]
      exact ha v
    obtain ⟨u₀, _, hu₀⟩ := exists_unitarySimilitude_mem_open s hs b S W hW
      (fun v => (u v).2) hW₀
    refine ⟨g₁ * u₀, fun v => ?_⟩
    rw [map_mul]
    exact hu₀ v
  · exact ⟨1, fun v => (hS ⟨v.val, v.property⟩).elim⟩

end Approximation

section SchemePoints

variable {k A : Type} [Field k] [NumberField k] [Ring A] [Algebra k A] {d : ℕ}
    (b : Module.Basis (Fin d) k A) (s : AlgebraInvolution k A)

local notation "G" => globalSimilitudeGroup b s

private def rationalPoint (g₀ : s.similitudes) : RationalGroupPoints k G :=
  (AlgebraInvolution.SchemeModel.affinePointsEquiv b s (CommAlgCat.of k k)).symm (s.basePointsEquiv g₀)

private theorem atFinitePlace_rationalPoint (v : FinitePlace k) (g₀ : s.similitudes) :
    AlgebraInvolution.SchemeModel.affinePointsHomeomorph b s (S := FiniteCompletion k v)
      (AdelicGroupPoints.atFinitePlace k G v (AdelicGroupPoints.rational k G (rationalPoint b s g₀))) =
      s.diagonalPoints (FiniteCompletion k v) g₀ := by
  let f := CommAlgCat.ofHom (adeleProjection k (.inr v))
  let a := CommAlgCat.ofHom (Algebra.ofId k (NumberField.AdeleRing (NumberField.RingOfIntegers k) k))
  change AlgebraInvolution.SchemeModel.affinePointsEquiv b s _
    ((G).affinePointMap f ((G).affinePointMap a (rationalPoint b s g₀))) = _
  rw [GroupScheme.affinePointMap_apply, AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality,
    GroupScheme.affinePointMap_apply, AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality]
  let e : RationalGroupPoints k G ≃* s.Points k :=
    AlgebraInvolution.SchemeModel.affinePointsEquiv b s (CommAlgCat.of k k)
  change s.pointsMap f.hom (s.pointsMap a.hom (e (e.symm (s.basePointsEquiv g₀)))) = _
  rw [e.apply_symm_apply, AlgebraInvolution.basePointsEquiv_apply,
    AlgebraInvolution.pointsMap_diagonalPoints, AlgebraInvolution.pointsMap_diagonalPoints]
  rfl

end SchemePoints

/-- The diagonal rational points are dense in the product of the actual local point
spaces of a unitary similitude group at every finite set of finite places. -/
theorem similitudeFiniteWeakApproximation : SimilitudeFiniteWeakApproximationStatement := by
  intro k P A _ _ _ _ _ _ _ _ _ _ _ _ c s hc hs d b S
  let K (v : S) := FiniteCompletion k v.val
  let G := globalSimilitudeGroup b s
  have hc' : c ≠ 1 := by
    obtain ⟨z, hz⟩ := hc
    exact fun h => hz (congrArg (fun a : P ≃ₐ[k] P => a z) h)
  have h : ∀ z : P, s (algebraMap P A z) = algebraMap P A (conjugation k P z) := by
    rwa [conjugation_unique k P c hc'] at hs
  let e (v : S) : FinitePlaceGroupPoints k G v.val ≃ₜ* s.Points (K v) :=
    AlgebraInvolution.SchemeModel.affinePointsHomeomorph b s
  intro z
  apply mem_closure_iff_nhds.mpr
  intro O hO
  rw [nhds_pi] at hO
  obtain ⟨I, V, hV, hVO⟩ := Filter.mem_pi'.mp hO
  let U (v : S) : Set (s.Points (K v)) := (e v).symm ⁻¹' interior (V v)
  have hU (v : S) : IsOpen (U v) := isOpen_interior.preimage (e v).symm.continuous
  have hz (v : S) : e v (z v) ∈ U v := by
    change (e v).symm (e v (z v)) ∈ interior (V v)
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact mem_interior_iff_mem_nhds.mpr (hV v)
  obtain ⟨g₀, hg₀⟩ := exists_similitude_mem_open s h b S U hU _ hz
  let a := rationalPoint b s g₀
  refine ⟨_, hVO ?_, ⟨a, rfl⟩⟩
  intro v _
  have hv := hg₀ v
  rw [← atFinitePlace_rationalPoint b s v.val g₀] at hv
  change (e v).symm (e v (AdelicGroupPoints.atFinitePlace k G v.val
    (AdelicGroupPoints.rational k G a))) ∈ interior (V v) at hv
  rw [ContinuousMulEquiv.symm_apply_apply] at hv
  exact interior_subset hv

end Langlands.BaseChange.Unitary
