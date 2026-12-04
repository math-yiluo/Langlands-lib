import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors
import Langlands.Representation.Whittaker.Iwasawa

/-!
# The Iwasawa decomposition of the cover with its lifted integral subgroup

Let `σ` be a central cocycle cover of `GL_r(F)` with a normalized integral splitting `D` in the
sense of Kazhdan–Patterson §0.1, so that the lift `K* = D.lift.range` of `GL_r(𝒪)` is a compact
open subgroup of the cover. With `T` the lifted upper triangular parabolic, this module proves the
hypotheses of `ClosedSemidirect.fixedVectorsEvalEquiv` for `T` and `K*`:

* the cover is `P* K*` (`exists_mem_kpParabolic_mul_mem_lift`), by the Iwasawa decomposition
  `GL_{m+1}(F) = B(F) GL_{m+1}(𝒪)` downstairs;
* the Levi component of an element of `P* ∩ K*` lies in `K*`
  (`kpParabolicProjection_mem_lift`): its image is the diagonal of an integral upper triangular
  matrix with integral inverse, and the radical component is the lift of an integral upper
  unipotent matrix.

Consequently, for every genuine principal series of the cover, evaluation at the identity
identifies the `K*`-fixed vectors with the vectors of the torus representation fixed by the
intersection of `K*` with the covered torus (`kpPrincipalSeriesFixedVectorsEquiv`).
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple)

attribute [local instance] trivialCoefficientAction

universe u

section Integral

variable {F : Type u} [Field F]

/-- An integral invertible matrix, regarded over the field, has integral entries and an integral
inverse. -/
theorem mem_integralSubgroup_of_mem_range_map {O : Subring F} {m : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (m + 1)) F} (hg : g ∈ Conductor.integralSubgroup O m) :
    g ∈ GeneralLinearGroup.integralSubgroup (Fin (m + 1)) O := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (k.val i j).property
  · rw [← map_inv]
    exact (k⁻¹.val i j).property

end Integral

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lift of the base subgroup of a local splitting, as an open subgroup of the cover. -/
def kpLiftOpenSubgroup : @OpenSubgroup σ.Extension _ D.topology :=
  letI := D.topology
  { toSubgroup := D.lift.range
    isOpen' := D.isOpenEmbedding_lift.isOpen_range }

theorem mem_kpLiftOpenSubgroup (x : σ.Extension) :
    letI := D.topology
    x ∈ kpLiftOpenSubgroup σ D ↔ x ∈ D.lift.range :=
  Iff.rfl

/-- Kazhdan–Patterson §0.1 with the Iwasawa decomposition: every element of the cover is an
element of the lifted upper triangular parabolic times an element of the lifted integral
subgroup. -/
theorem exists_mem_kpParabolic_mul_mem_lift (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hr : 0 < r) (g : σ.Extension) :
    ∃ p ∈ @Triple.P σ.Extension _ D.topology (kpParabolicTriple σ D hn (singletons r)),
      ∃ k ∈ D.lift.range, g = p * k := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨b, hb, k, hk, hg⟩ :=
    GeneralLinear.Iwasawa.exists_upperTriangular_mul (ValuativeRel.valuation F) (projection σ g)
  have hkD : k ∈ D.base := by
    change k ∈ D.base.toSubgroup
    rw [hD.1]
    exact mem_integralSubgroup_of_mem_range_map hk
  refine ⟨g * (D.lift ⟨k, hkD⟩)⁻¹, ?_, D.lift ⟨k, hkD⟩, ⟨_, rfl⟩, (inv_mul_cancel_right _ _).symm⟩
  change projection σ (g * (D.lift ⟨k, hkD⟩)⁻¹) ∈ (singletons (m + 1)).parabolic F
  rw [map_mul, map_inv, D.projects, hg, mul_inv_cancel_right,
    BlockShape.singletons_mem_parabolic_iff]
  exact hb

/-- The radical of the lifted upper triangular parabolic meets the kernel of the projection
trivially. -/
theorem eq_of_mem_kpParabolicRadical_of_projection_eq {x y : σ.Extension}
    (hx : x ∈ @Triple.U σ.Extension _ D.topology (kpParabolicTriple σ D hn (singletons r)))
    (hy : y ∈ @Triple.U σ.Extension _ D.topology (kpParabolicTriple σ D hn (singletons r)))
    (h : projection σ x = projection σ y) : x = y := by
  let : TopologicalSpace σ.Extension := D.topology
  let T := kpParabolicTriple σ D hn (singletons r)
  have hU : x⁻¹ * y ∈ T.U := T.U.mul_mem (T.U.inv_mem hx) hy
  have hM : x⁻¹ * y ∈ T.M := by
    change projection σ (x⁻¹ * y) ∈ (singletons r).leviSubgroup F
    rw [map_mul, map_inv, h, inv_mul_cancel]
    exact Subgroup.one_mem _
  have h1 : x⁻¹ * y ∈ T.M ⊓ T.U := ⟨hM, hU⟩
  rw [T.intersection, Subgroup.mem_bot] at h1
  exact (inv_mul_eq_one.mp h1)

/-- Kazhdan–Patterson §0.1: the Levi component of an element of the lifted upper triangular
parabolic lying in the lifted integral subgroup lies in the lifted integral subgroup. -/
theorem kpParabolicProjection_mem_lift (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    ∀ p : (kpParabolicTriple σ D hn (singletons r)).P, (p : σ.Extension) ∈ D.lift.range →
      (((kpParabolicTriple σ D hn (singletons r)).projection p :
        (kpParabolicTriple σ D hn (singletons r)).M) : σ.Extension) ∈ D.lift.range := by
  let : TopologicalSpace σ.Extension := D.topology
  intro p hp
  let T := kpParabolicTriple σ D hn (singletons r)
  obtain ⟨k, hk⟩ := hp
  let u := (T.decomposition p).1
  let m := (T.decomposition p).2
  have hum : (u : σ.Extension) * m = p := T.decomposition_val p
  rw [T.projection_apply]
  change (m : σ.Extension) ∈ D.lift.range
  have hu : projection σ u ∈ upperUnipotent r F :=
    kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ u.property
  let t := torusUnits σ (⟨m.val, m.property⟩ : leviPreimage (singletons r) σ)
  have hm : projection σ m = diagonalUnits t := (diagonalUnits_kpTorusCoordinates σ _).symm
  have hpk : projection σ p = k.val := by rw [← hk, D.projects]
  have hkI : k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
    have h := k.property
    change k.val ∈ D.base.toSubgroup at h
    rwa [hD.1] at h
  have hdiag (i : Fin r) : (projection σ p).val i i = (t i : F) := by
    rw [← hum, map_mul, hm, Units.val_mul, GeneralLinear.Iwasawa.diagonalUnits_val,
      Matrix.mul_diagonal]
    rw [show (projection σ u).val i i = 1 from hu.2 i, one_mul]
  have hdiag' (i : Fin r) : ((projection σ p)⁻¹).val i i = ((t i)⁻¹ : Fˣ) := by
    rw [← hum, map_mul, mul_inv_rev, hm, ← map_inv, Units.val_mul,
      GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
    rw [show ((projection σ u)⁻¹).val i i = 1 from (inv_mem hu).2 i, mul_one]
    rfl
  have ht (i : Fin r) : t i ∈ FML.unitGroup F := by
    refine (mem_unitGroup_iff_mem_ringOfIntegers (t i)).mpr ⟨?_, ?_⟩
    · rw [← hdiag i, hpk]
      exact hkI.1 i i
    · rw [← hdiag' i, hpk]
      exact hkI.2 i i
  have hmD : projection σ m ∈ D.base := by
    rw [hm]
    exact diagonalUnits_mem_base σ D hn hD ht
  have huD : projection σ u ∈ D.base := by
    have h : projection σ u = projection σ p * (projection σ m)⁻¹ := by
      rw [← hum, map_mul, mul_inv_cancel_right]
    rw [h, hpk]
    exact D.base.mul_mem k.property (D.base.inv_mem hmD)
  let ku : D.base := ⟨projection σ u, huD⟩
  have hku : D.lift ku ∈ T.U := hD.2.2.2 ku hu
  have hueq : (u : σ.Extension) = D.lift ku :=
    eq_of_mem_kpParabolicRadical_of_projection_eq σ D hn u.property hku (D.projects ku).symm
  have hmeq : (m : σ.Extension) = (D.lift ku)⁻¹ * D.lift k := by
    rw [← hueq, hk, ← hum, inv_mul_cancel_left]
  rw [hmeq]
  exact D.lift.range.mul_mem (D.lift.range.inv_mem ⟨ku, rfl⟩) ⟨k, rfl⟩

/-- The intersection of the lifted integral subgroup with the covered torus. -/
abbrev kpTorusIntegralSubgroup : Subgroup (leviPreimage (singletons r) σ) :=
  D.lift.range.comap (leviPreimage (singletons r) σ).subtype

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Kazhdan–Patterson §I.1: evaluation at the identity identifies the vectors of a genuine
principal series fixed by the lifted integral subgroup with the vectors of its torus
representation fixed by the intersection of that subgroup with the covered torus. -/
def kpPrincipalSeriesFixedVectorsEquiv (hD : IsKPNormalizedIntegralSplitData σ D hn) (hr : 0 < r)
    (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    fixedVectors (P.principalSeries hn).obj.representation D.lift.range ≃ₗ[ℂ]
      fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D) := by
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn (singletons r)
  let K := kpLiftOpenSubgroup σ D
  exact ClosedSemidirect.fixedVectorsEvalEquiv (ClosedSemidirect.trivialRadicalCharacter T) K
    hD.compact_open.1
    (fun g => by
      obtain ⟨p, hp, k, hk, h⟩ := exists_mem_kpParabolic_mul_mem_lift σ D hn hD hr g
      exact ⟨⟨p, hp⟩, ⟨k, hk⟩, h⟩)
    (kpParabolicProjection_mem_lift σ D hn hD)
    (fun _ _ => rfl) (P.torusRepresentation).obj

/-- The value of `kpPrincipalSeriesFixedVectorsEquiv` is the value at the identity. -/
theorem kpPrincipalSeriesFixedVectorsEquiv_apply (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hr : 0 < r) (P : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology;
      fixedVectors (P.principalSeries hn).obj.representation D.lift.range) :
    ((kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD hr P v :
      (P.torusRepresentation).obj) : (P.torusRepresentation).obj) = v.val.val.val 1 :=
  rfl

end Cover

end Langlands.KazhdanPatterson
