import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicContraction
import Langlands.Representation.Intertwining.PQOuterLeviRegularity

/-! # The Levi projection for an idempotent parabolic -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra.IdempotentParabolic

open _root_.Topology
open Langlands.Aubert.General
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

variable (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] {e : B}

section Decomposition

variable [FiniteDimensional F B] [TopologicalSpace B] [IsTopologicalRing B]

/-- The diagonal and upper unipotent subgroups give the semidirect factors of the parabolic. -/
theorem semidirectDecomposition (he : IsIdempotentElem e) :
    IsSemidirectDecomposition (parabolicUnits F he) (leviUnits F (e := e))
      (upperCornerUnits F he) := by
  have hM := leviUnits_le_parabolicUnits F he
  have hU := upperCornerUnits_le_parabolicUnits F he
  refine ⟨hM, hU, parabolicUnits_le_normalizer F he, ?_⟩
  exact (parabolicUnitsHomeomorph F he).bijective.comp
    ((Subgroup.subgroupOfEquivOfLe hM).toEquiv.prodCongr
      (Subgroup.subgroupOfEquivOfLe hU).toEquiv).bijective

end Decomposition

private theorem complement_mul_corner (he : IsIdempotentElem e) (x : he.Corner) :
    (1 - e) * x.1 = 0 ∧ x.1 * (1 - e) = 0 := by
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
  simp [sub_mul, mul_sub, hl, hr]

private def diagonalSum (he : IsIdempotentElem e) : he.Corner × he.one_sub.Corner →+* B where
  toFun x := x.1.1 + x.2.1
  map_one' := by change e + (1 - e) = 1; abel
  map_zero' := by change (0 : B) + 0 = 0; exact zero_add 0
  map_add' x y := by
    change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = (x.1.1 + x.2.1) + (y.1.1 + y.2.1)
    abel
  map_mul' x y := by
    have h₁ : x.1.1 * y.2.1 = 0 := by
      calc
        x.1.1 * y.2.1 = x.1.1 * ((1 - e) * y.2.1) :=
          congrArg (x.1.1 * ·) ((Subsemigroup.mem_corner_iff he.one_sub).mp y.2.2).1.symm
        _ = 0 := by rw [← mul_assoc, (complement_mul_corner he x.1).2, zero_mul]
    have h₂ : x.2.1 * y.1.1 = 0 := by
      calc
        x.2.1 * y.1.1 = (x.2.1 * (1 - e)) * y.1.1 :=
          congrArg (· * y.1.1) ((Subsemigroup.mem_corner_iff he.one_sub).mp x.2.2).2.symm
        _ = 0 := by rw [mul_assoc, (complement_mul_corner he y.1).1, mul_zero]
    change x.1.1 * y.1.1 + x.2.1 * y.2.1 = (x.1.1 + x.2.1) * (y.1.1 + y.2.1)
    simp [add_mul, mul_add, h₁, h₂]

section CornerComparison

variable [FiniteDimensional F B]

private def leviCornerHom (he : IsIdempotentElem e) :
    leviUnits F (e := e) →* (he.Corner)ˣ × (he.one_sub.Corner)ˣ :=
  (parabolicCornerHom F he).comp (Subgroup.inclusion (leviUnits_le_parabolicUnits F he))

private theorem leviCornerHom_val_sum (he : IsIdempotentElem e) (m : leviUnits F (e := e)) :
    (leviCornerHom F he m).1.val.1 + (leviCornerHom F he m).2.val.1 = m.val.val := by
  let g : Bˣ := m.val
  have hm : g ∈ leviUnits F (e := e) := m.2
  rw [leviUnits_eq_leviGroup F, Langlands.BushnellKutzko.BlockIdempotent.mem_leviGroup] at hm
  exact (congrArg₂ (· + ·) (parabolicCornerHom_fst_val F he
      (Subgroup.inclusion (leviUnits_le_parabolicUnits F he) m))
      (parabolicCornerHom_snd_val F he
        (Subgroup.inclusion (leviUnits_le_parabolicUnits F he) m))).trans
    (diagonalProjection_of_commute (F := F) he hm.symm)

private theorem leviCornerHom_bijective (he : IsIdempotentElem e) :
    Function.Bijective (leviCornerHom F he) := by
  constructor
  · intro m n h
    apply Subtype.ext (Units.ext ?_)
    rw [← leviCornerHom_val_sum F he m, ← leviCornerHom_val_sum F he n, h]
  · intro a
    let g : Bˣ := Units.map (diagonalSum he).toMonoidHom (MulEquiv.prodUnits.symm a)
    have hg : g.val = a.1.val.1 + a.2.val.1 := rfl
    obtain ⟨h₁l, h₁r⟩ := (Subsemigroup.mem_corner_iff he).mp a.1.val.2
    obtain ⟨h₂l, h₂r⟩ := complement_mul_corner he.one_sub a.2.val
    rw [sub_sub_cancel] at h₂l h₂r
    have hm : g ∈ leviUnits F (e := e) := by
      rw [leviUnits_eq_leviGroup F, Langlands.BushnellKutzko.BlockIdempotent.mem_leviGroup]
      rw [hg, add_mul, mul_add, h₁r, h₂r, h₁l, h₂l]
    refine ⟨⟨g, hm⟩, Prod.ext (Units.ext (Subtype.ext ?_)) (Units.ext (Subtype.ext ?_))⟩
    · change (parabolicCornerHom F he ⟨g, leviUnits_le_parabolicUnits F he hm⟩).1.val.1 = _
      rw [parabolicCornerHom_fst_val, show (g : B) = g.val from rfl, hg,
        mul_add, h₁l, h₂l, add_zero, h₁r]
    · change (parabolicCornerHom F he ⟨g, leviUnits_le_parabolicUnits F he hm⟩).2.val.1 = _
      obtain ⟨h₁l', _⟩ := complement_mul_corner he a.1.val
      obtain ⟨h₂l', h₂r'⟩ := (Subsemigroup.mem_corner_iff he.one_sub).mp a.2.val.2
      rw [parabolicCornerHom_snd_val, show (g : B) = g.val from rfl, hg,
        mul_add, h₁l', h₂l', zero_add, h₂r']

private def cornerCompression (he : IsIdempotentElem e) : B →ₗ[F] he.Corner where
  toFun := toCorner he
  map_add' x y := Subtype.ext (by
    change e * (x + y) * e = e * x * e + e * y * e
    rw [mul_add, add_mul])
  map_smul' c x := Subtype.ext (by
    change e * (c • x) * e = c • (e * x * e)
    rw [mul_smul_comm, smul_mul_assoc])

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace B] [IsModuleTopology F B]

/-- Taking the two diagonal blocks identifies the Levi with the product of corner unit groups. -/
def leviCornerEquiv (he : IsIdempotentElem e)
    [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
    [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner] :
    leviUnits F (e := e) ≃ₜ* (he.Corner)ˣ × (he.one_sub.Corner)ˣ := by
  let E := MulEquiv.ofBijective (leviCornerHom F he) (leviCornerHom_bijective F he)
  let : ContinuousAdd B := IsModuleTopology.toContinuousAdd F B
  let : ContinuousAdd he.Corner := IsModuleTopology.toContinuousAdd F he.Corner
  let : ContinuousAdd he.one_sub.Corner := IsModuleTopology.toContinuousAdd F he.one_sub.Corner
  refine { __ := E, continuous_toFun := ?_, continuous_invFun := ?_ }
  · let hval : Continuous (fun m : leviUnits F (e := e) => m.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · apply (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
        (F := F) (A := he.Corner)).isInducing.continuous_iff.mpr
      have hf : Units.val ∘ (fun m : leviUnits F (e := e) => (E m).1) =
          fun m => cornerCompression F he m.val.val := by
        funext m
        exact Subtype.ext (parabolicCornerHom_fst_val F he
          (Subgroup.inclusion (leviUnits_le_parabolicUnits F he) m))
      change Continuous (Units.val ∘ (fun m : leviUnits F (e := e) => (E m).1))
      rw [hf]
      exact (IsModuleTopology.continuous_of_linearMap (cornerCompression F he)).comp hval
    · apply (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
        (F := F) (A := he.one_sub.Corner)).isInducing.continuous_iff.mpr
      have hf : Units.val ∘ (fun m : leviUnits F (e := e) => (E m).2) =
          fun m => cornerCompression F he.one_sub m.val.val := by
        funext m
        exact Subtype.ext (parabolicCornerHom_snd_val F he
          (Subgroup.inclusion (leviUnits_le_parabolicUnits F he) m))
      change Continuous (Units.val ∘ (fun m : leviUnits F (e := e) => (E m).2))
      rw [hf]
      exact (IsModuleTopology.continuous_of_linearMap (cornerCompression F he.one_sub)).comp hval
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
      (F := F) (A := B)).isInducing.continuous_iff.mpr
    have hf : Units.val ∘ (Subtype.val ∘ E.symm) =
        fun a : (he.Corner)ˣ × (he.one_sub.Corner)ˣ => a.1.val.1 + a.2.val.1 := by
      funext a
      have h := (leviCornerHom_val_sum F he (E.symm a)).symm
      change (E.symm a).val.val = (E (E.symm a)).1.val.1 + (E (E.symm a)).2.val.1 at h
      rwa [E.apply_symm_apply] at h
    change Continuous (Units.val ∘ (Subtype.val ∘ E.symm))
    rw [hf]
    exact ((IsModuleTopology.continuous_of_linearMap (Brauer.cornerInclusion F he)).comp
      (Units.continuous_val.comp continuous_fst)).add
      ((IsModuleTopology.continuous_of_linearMap (Brauer.cornerInclusion F he.one_sub)).comp
        (Units.continuous_val.comp continuous_snd))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace B] [IsModuleTopology F B] in
private theorem parabolicCornerHom_unipotent (he : IsIdempotentElem e)
    (u : upperCornerUnits F he) :
    parabolicCornerHom F he (Subgroup.inclusion (upperCornerUnits_le_parabolicUnits F he) u) = 1 := by
  let g : Bˣ := u.val
  have hu : g ∈ upperCornerUnits F he := u.2
  rw [upperCornerUnits_eq_upperGroup F he, Langlands.BushnellKutzko.BlockIdempotent.mem_upperGroup]
    at hu
  refine Prod.ext (Units.ext (Subtype.ext ?_)) (Units.ext (Subtype.ext ?_))
  · change (parabolicCornerHom F he ⟨u, upperCornerUnits_le_parabolicUnits F he u.2⟩).1.val.1 = e
    rw [parabolicCornerHom_fst_val, show ((u.val : Bˣ) : B) = u.val.val from rfl,
      mul_assoc, hu.1, he.eq]
  · change (parabolicCornerHom F he ⟨u, upperCornerUnits_le_parabolicUnits F he u.2⟩).2.val.1 = 1 - e
    rw [parabolicCornerHom_snd_val, show ((u.val : Bˣ) : B) = u.val.val from rfl, hu.2,
      he.one_sub.eq]

/-- The corner homomorphism is the semidirect Levi projection followed by the corner equivalence. -/
theorem parabolicCornerHom_eq (he : IsIdempotentElem e)
    [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
    [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
    (h : IsSemidirectDecomposition (parabolicUnits F he) (leviUnits F (e := e))
      (upperCornerUnits F he)) (p : parabolicUnits F he) :
    parabolicCornerHom F he p = leviCornerEquiv F he (h.projection p) := by
  let m := h.projection p
  let u : upperCornerUnits F he := ⟨m.val⁻¹ * p.val, h.projection_inv_mul_mem p⟩
  have heq : p = Subgroup.inclusion h.levi_le m * Subgroup.inclusion h.unipotent_le u :=
    Subtype.ext (mul_inv_cancel_left m.val p.val).symm
  change parabolicCornerHom F he p = leviCornerHom F he m
  rw [heq, map_mul, parabolicCornerHom_unipotent, mul_one]
  rfl

end CornerComparison

section Modulus

variable [TopologicalSpace B] [LocallyCompactSpace Bˣ] [NonarchimedeanGroup Bˣ]

/-- The upper-corner subgroup is abelian, so its inner conjugations have Haar modulus one. -/
theorem upperCorner_isUnimodularModulus (he : IsIdempotentElem e)
    (hU : IsClosed (upperCornerUnits F he : Set Bˣ)) :
    IsUnimodularModulus (upperCornerUnits F he) hU := by
  intro u
  apply RepresentedParabolic.closedNormalizerCharacter_eq_one_of_commute' (upperCornerUnits F he) hU
  intro x hx
  obtain ⟨a, ha⟩ := u.2
  obtain ⟨b, rfl⟩ := hx
  change u.val * upperCornerUnitsHom F he b = upperCornerUnitsHom F he b * u.val
  rw [← ha, ← map_mul, ← map_mul, mul_comm]

end Modulus

end Langlands.GodementJacquet.SimpleAlgebra.IdempotentParabolic
