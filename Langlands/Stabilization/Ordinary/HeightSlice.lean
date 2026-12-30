import Langlands.Stabilization.Ordinary.HeightRows
import Langlands.Stabilization.Geometric.RegularOrbitSupport
import Langlands.Endoscopy.SimultaneousTransfer.RegularCompact
import Langlands.Stabilization.Ordinary.Local.GeometricRegularTransportProof
import Langlands.Stabilization.Geometric.Descent.RationalClasses

/-! # Regular torus slices over all completions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open CategoryTheory AlgebraicGeometry Filter Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped Classical CategoryTheory.MonObj Pointwise
open private RegularSlice.diagonal_embedding from Langlands.Endoscopy.SimultaneousTransfer.StableCompact

namespace Langlands.Stabilization.Ordinary.HeightRows.Slice

open OrbitalLift Langlands.TraceFormula.Ordinary.RationalTest AdelicGroupPoints
open scoped PointInstances
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact

variable {F : Type} [Field F] [NumberField F]

/-- A topology on the algebraic closure for which the completion is a closed subfield. -/
theorem closureTopology (v : Place F) :
    ∃ _τ : TopologicalSpace (AlgebraicClosure (AtPlace F v)),
      IsTopologicalRing (AlgebraicClosure (AtPlace F v)) ∧
      ContinuousInv₀ (AlgebraicClosure (AtPlace F v)) ∧ T2Space (AlgebraicClosure (AtPlace F v)) ∧
      IsClosedEmbedding (algebraMap (AtPlace F v) (AlgebraicClosure (AtPlace F v))) := by
  cases v with
  | inl w =>
    let k := AtPlace F (.inl w)
    let L := AlgebraicClosure k
    let : NontriviallyNormedField k := infiniteCompletionNontriviallyNormedField w
    have : CompleteSpace k := inferInstanceAs (CompleteSpace w.Completion)
    let i := NumberField.InfinitePlace.Completion.extensionEmbedding w
    let : Algebra k ℂ := i.toAlgebra
    let j : L →ₐ[k] ℂ := IsAlgClosed.lift
    let : NormedField L := NormedField.induced L ℂ j j.injective
    let : NormedAlgebra k L :=
      { (inferInstance : Algebra k L) with
        norm_smul_le := fun a x => by
          change ‖j (a • x)‖ ≤ ‖a‖ * ‖j x‖
          rw [Algebra.smul_def, map_mul, norm_mul, j.commutes]
          have ha : ‖i a‖ = ‖a‖ :=
            (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
              (map_zero i) a
          exact le_of_eq (congrArg (· * ‖j x‖) ha) }
    exact ⟨inferInstanceAs (TopologicalSpace L), inferInstance, inferInstance, inferInstance,
      (algebraMap_isometry k L).isClosedEmbedding⟩
  | inr w =>
    let k := AtPlace F (.inr w)
    let L := AlgebraicClosure k
    let : ValuativeRel k := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField k := (CompletionPadic.topologicalData w).localField
    let := LocalGalois.localNormedField k
    let := LocalGalois.localNormedField_ultrametric k
    let := LocalGalois.localNormedField_complete k
    let := spectralNorm.normedField k L
    let := spectralNorm.normedAlgebra k L
    exact ⟨inferInstanceAs (TopologicalSpace L), inferInstance, inferInstance, inferInstance,
      (algebraMap_isometry k L).isClosedEmbedding⟩

section Centralizer

variable {k : Type} [Field k] [CharZero k] {C : Component k} {p : C.points}
    (hp : C.StronglyRegular p)

local notation "L" => AlgebraicClosure k
local notation "up" => rationalExtend k L C.G
local notation "BC" => GroupScheme.baseChange (baseMap k L)

include hp in
theorem in_torus {q : C.points} (hq : Commute q p) :
    q ∈ (rationalPoints.map hp.inclusion).range := by
  have h : q ∈ (C.G.pointCentralizer p).carrier (𝟙_ _) := by
    rw [mem_pointCentralizer, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    exact hq.eq
  rw [← hp.represents.2] at h
  exact SubgroupFunctor.mem_range.mp h

include hp in
theorem in_geometric_torus {z : rationalPoints (baseChanged k L C.G)} (hz : Commute z (up p)) :
    z ∈ (rationalPoints.map ((BC).map hp.inclusion)).range := by
  have h := hp.represents.baseChange (baseMap k L)
  rw [pointCentralizer_baseChange] at h
  have e : (baseChangeBasePointsEquiv (baseMap k L) C.G).symm (toUnit _ ≫ p) = up p := by
    apply (baseChangeCoeffEquiv k L C.G).injective
    rw [baseChangeCoeffEquiv_rationalExtend]
    refine ((baseChangeBasePointsEquiv (baseMap k L) C.G).apply_symm_apply (toUnit _ ≫ p)).trans ?_
    apply Over.OverMorphism.ext
    change baseMap k L ≫ p.left = baseMap k L ≫ (rationalCoeffEquiv k C.G p).left
    rw [rationalCoeffEquiv_left]
  rw [e] at h
  have hz' : z ∈ ((baseChanged k L C.G).pointCentralizer (up p)).carrier (𝟙_ _) := by
    rw [mem_pointCentralizer, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    exact hz.eq
  rw [← h.2] at hz'
  exact SubgroupFunctor.mem_range.mp hz'

include hp in
theorem geometric_commute {q : C.points} (hq : Commute q p)
    {z : rationalPoints (baseChanged k L C.G)} (hz : Commute z (up p)) : Commute z (up q) := by
  let T := (CommGroupScheme.baseChange (baseMap k L)).obj hp.torus
  let j : T.toGrp ⟶ baseChanged k L C.G := (BC).map hp.inclusion
  have : IsCommMonObj ((BC).obj hp.torus.toGrp).X := T.comm
  obtain ⟨a, ha⟩ := in_geometric_torus hp hz
  obtain ⟨b, hb⟩ := in_geometric_torus hp (hq.map up)
  rw [← ha, ← hb]
  exact (Commute.all a b).map (rationalPoints.map j)

end Centralizer

section Compact

variable {v : Place F} {C : Component (AtPlace F v)} {p : C.points}
    (hp : C.StronglyRegular p)
local notation "k" => AtPlace F v
local notation "L" => AlgebraicClosure k
local notation "up" => rationalExtend k L C.G
local notation "GK" => baseChanged k L C.G

include hp in
/-- Control the conjugate of the limit by that of a nearby point on the torus. -/
theorem compact_conj {K : Set C.points} (hK : IsCompact K) :
    ∃ D : Set C.points, IsCompact D ∧ ∀ᶠ q in 𝓝 p, Commute q p → ∀ x : C.points,
      x⁻¹ * q * x ∈ K → x⁻¹ * p * x ∈ D := by
  obtain ⟨τ, hring, hinv, ht, hclosed⟩ := closureTopology v
  have : IsAffineHom (GK).X.hom := C.reductive.baseChange_toAlgebraicClosure.isAffineHom
  have : IsAffine (GK).X.left := isAffine_of_isAffineHom (GK).X.hom
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd C.G.X.hom (baseMap k L))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology L (GK).X
  let T := (CommGroupScheme.baseChange (baseMap k L)).obj hp.torus
  let j : T.toGrp ⟶ GK := (GroupScheme.baseChange (baseMap k L)).map hp.inclusion
  obtain ⟨N, R, hR, hd⟩ := RegularSlice.diagonal_embedding (G := GK) (T := T)
    (hp.2.baseChange (K := L)) j
  let ρ := R.comp up
  have hρ : IsClosedEmbedding ρ := hR.comp (RegularSlice.closed_extend (J := C.G) hclosed)
  have diag (q : C.points) (hq : Commute q p) : (ρ q).val.IsDiag := by
    obtain ⟨a, ha⟩ := in_geometric_torus hp (hq.map up)
    change (R (up q)).val.IsDiag
    rw [← ha]
    exact hd a
  let σ := (MulAut.conj p).toMonoidHom
  have hσ : Continuous σ := (continuous_const.mul continuous_id).mul continuous_const
  let P : RegularSlice.DiagonalPower σ ρ :=
    { m := 1
      positive := by decide
      S := ρ p
      power := fun x => by
        change ρ (p * x * p⁻¹) = _
        rw [map_mul, map_mul, map_inv]
      diagonal := diag p (Commute.refl p)
      diagonal_inv := by
        rw [← map_inv]
        exact diag _ (Commute.refl p).inv_left
      fixed := fun z hz => by
        change p * z * p⁻¹ = z at hz
        exact diag z (mul_inv_eq_iff_eq_mul.mp hz).symm }
  obtain ⟨D, hD, hu⟩ := P.compact_translate hσ hρ p id (fun _ => rfl) hK
  refine ⟨D, hD, ?_⟩
  filter_upwards [hu] with q hq
  intro h
  apply hq
  change p * (q * p⁻¹) * p⁻¹ = q * p⁻¹
  rw [← mul_assoc, h.symm.eq, mul_inv_cancel_right]

end Compact

private theorem compact_toral {k : Type} [NontriviallyNormedField k] [ProperSpace k] [CharZero k]
    {C : Component k} {p : C.points} (hp : C.StronglyRegular p)
    {K : Set C.points} (hK : IsCompact K) :
    ∃ B : Set C.points, IsCompact B ∧ ∀ q, Commute q p → (∃ y ∈ K, IsConj q y) → q ∈ B := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k C.G C.reductive.isAffineHom inferInstance
  let t := rationalPoints.map hp.inclusion
  have comm : ∀ a ∈ t.range, ∀ b ∈ t.range, Commute a b := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (Commute.all a b).map t
  have semi : ∀ a ∈ t.range, Lie.IsGeometricallySemisimpleMatrix (ρ.rationalMatrix a).val := by
    rintro _ ⟨a, rfl⟩
    have h := TranslateFiniteness.isGeometricallySemisimple_rationalMatrix
      hp.2.isMultiplicativeType (ρ.restrict hp.inclusion) a
    rw [MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  obtain ⟨B, hB, hb⟩ := ToralCompactBound.compact_classes ρ.rationalMatrix
    (ρ.isClosedEmbedding_rationalMatrix hρ) t.range comm semi hK
  exact ⟨B, hB, fun q hq => hb q (in_torus hp hq)⟩

variable {v : Place F} {C : Component (AtPlace F v)} {p : C.points}
    (hp : C.StronglyRegular p)

include hp in
theorem compact_toral_place {K : Set C.points} (hK : IsCompact K) :
    ∃ B : Set C.points, IsCompact B ∧ ∀ q, Commute q p → (∃ y ∈ K, IsConj q y) → q ∈ B := by
  cases v with
  | inl w =>
    let : NontriviallyNormedField (AtPlace F (.inl w)) := infiniteCompletionNontriviallyNormedField w
    have : ProperSpace (AtPlace F (.inl w)) :=
      ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
    exact compact_toral hp hK
  | inr w =>
    let : ValuativeRel (AtPlace F (.inr w)) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (AtPlace F (.inr w)) := (CompletionPadic.topologicalData w).localField
    let := LocalGalois.localNormedField (AtPlace F (.inr w))
    have : ProperSpace (AtPlace F (.inr w)) :=
      ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
    exact compact_toral hp hK

include hp in
/-- For a test compact modulo the center, control both the arguments of the test
and the conjugates of the limit point. -/
theorem compact_mod_center {K : Set C.points} (hK : IsCompact K) :
    ∃ E D : Set C.points, IsCompact E ∧ IsCompact D ∧ ∀ᶠ q in 𝓝 p, Commute q p →
      ∀ x : C.points, (∃ z, (∀ g, Commute z g) ∧ ∃ y ∈ K, z * y = x⁻¹ * q * x) →
        x⁻¹ * q * x ∈ E ∧ x⁻¹ * p * x ∈ D := by
  obtain ⟨U, hU, hu⟩ := exists_compact_mem_nhds p
  obtain ⟨B, hB, hb⟩ := compact_toral_place hp hK
  have he := (hU.mul hB.inv).mul hK
  obtain ⟨D, hD, hd⟩ := compact_conj hp he
  refine ⟨_, D, he, hD, ?_⟩
  filter_upwards [hu, hd] with q hq hqd
  rintro hc x ⟨z, hz, y, hy, e⟩
  have h : z⁻¹ * q ∈ B := by
    refine hb _ ((hz p).inv_left.mul_left hc) ⟨y, hy, isConj_iff.mpr ⟨x⁻¹, ?_⟩⟩
    rw [inv_inv, ← mul_assoc, ← (hz x⁻¹).inv_left.eq, mul_assoc, mul_assoc,
      ← mul_assoc x⁻¹ q, ← e, inv_mul_cancel_left]
  have hz' : z ∈ U * B⁻¹ := ⟨q, hq, (z⁻¹ * q)⁻¹, Set.inv_mem_inv.mpr h, by simp⟩
  have hy' : x⁻¹ * q * x ∈ U * B⁻¹ * K := ⟨z, hz', y, hy, e⟩
  exact ⟨hy', hqd hc x hy'⟩

end Langlands.Stabilization.Ordinary.HeightRows.Slice
