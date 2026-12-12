import Langlands.BaseChange.Unitary.RationalBorelModelTorusLevel

/-! # Valuation coordinates on the maximal torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Geometry.Building
open Langlands.GroupScheme Langlands.GroupScheme.CocharacterUniformizer Langlands.Plancherel
open scoped CategoryTheory.MonObj ValuativeRel WithZero

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : RationalBorelModel k B)
  {S : FieldCommGroup k} {a : S.toGrp ⟶ M.torus.toGrp}

private abbrev valuationRangeMap :=
  (rationalCharacterValuation M.torus.toGrp).rangeRestrict

/-- Evaluate cocharacters of the split torus at the uniformizer and include into
the field points of the full torus. -/
def torusUniformizer (a : S.toGrp ⟶ M.torus.toGrp) :
    Multiplicative (cocharacterLattice S) →* rationalPoints M.torus.toGrp :=
  (rationalPoints.map a).comp (latticeSection k S)

private def cocharacterValuationRangeEquiv (ha : IsMaximalSplitTorus a) :
    Multiplicative (cocharacterLattice S) ≃* (rationalCharacterValuation M.torus.toGrp).range :=
  MulEquiv.ofBijective ((valuationRangeMap M).comp (M.torusUniformizer a)) (by
    have hker : (valuationRangeMap M).ker = M.torusModel.integralPoints := by
      rw [MonoidHom.ker_rangeRestrict, rationalCharacterValuation_ker,
        ← M.torusIntegralPoints_eq_normKernel]
    constructor
    · apply (MonoidHom.ker_eq_bot_iff _).mp
      ext c
      change (valuationRangeMap M) (M.torusUniformizer a c) = 1 ↔ c = 1
      rw [← MonoidHom.mem_ker, hker]
      exact M.map_latticeSection_mem_torusIntegralPoints_iff a ha.1 c
    · rintro ⟨_, x, rfl⟩
      obtain ⟨c, hc⟩ := M.exists_mul_inv_latticeSection_mem_torusIntegralPoints a ha x
      refine ⟨c, Subtype.ext ?_⟩
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hc
      exact congrArg Subtype.val hc.symm)

/-- The valuation of a torus point in the cocharacter lattice of its maximal
split subtorus. Its value describes the point modulo the integral torus. -/
def cocharacterValuation (ha : IsMaximalSplitTorus a) :
    rationalPoints M.torus.toGrp →* Multiplicative (cocharacterLattice S) :=
  (M.cocharacterValuationRangeEquiv ha).symm.toMonoidHom.comp (valuationRangeMap M)

theorem cocharacterValuation_uniformizer (ha : IsMaximalSplitTorus a)
    (c : Multiplicative (cocharacterLattice S)) :
    M.cocharacterValuation ha (M.torusUniformizer a c) = c :=
  (M.cocharacterValuationRangeEquiv ha).symm_apply_apply c

theorem ker_cocharacterValuation (ha : IsMaximalSplitTorus a) :
    (M.cocharacterValuation ha).ker = M.torusModel.integralPoints := by
  have hr : (valuationRangeMap M).ker = M.torusModel.integralPoints := by
    rw [MonoidHom.ker_rangeRestrict, rationalCharacterValuation_ker,
      ← M.torusIntegralPoints_eq_normKernel]
  rw [← hr]
  ext x
  let e := (M.cocharacterValuationRangeEquiv ha).symm
  change e ((valuationRangeMap M) x) = 1 ↔ (valuationRangeMap M) x = 1
  have h : e 1 = 1 := map_one e
  rw [← h, e.injective.eq_iff]

/-- The residue-normalized order of the field unit used by the lattice section. -/
theorem uniformizerUnit_discreteValuation :
    (LocalFieldData.ofInstances k).discreteValuation
        (SplitTorusValuation.uniformizerUnit k : k) = WithZero.exp (-1) := by
  rw [SplitTorusValuation.uniformizerUnit_val]
  change FML.normalizedMultiplicativeValuation k (LocalField.uniformizer k) = _
  have h := LocalField.ord_uniformizer k
  rw [FML.ord_of_ne_zero k (LocalField.uniformizer_ne_zero k)] at h
  have hlog : -WithZero.log (FML.normalizedMultiplicativeValuation k
      (LocalField.uniformizer k)) = 1 := by exact_mod_cast h
  have hval := (FML.normalizedMultiplicativeValuation k).ne_zero_iff.mpr
    (LocalField.uniformizer_ne_zero k)
  rw [← WithZero.exp_log hval, show WithZero.log (FML.normalizedMultiplicativeValuation k
      (LocalField.uniformizer k)) = -1 from by omega]

/-- The field-point valuation in any integral basis of the split cocharacter
lattice, with its section given by evaluation at the uniformizer. -/
def torusCoordinates (ha : IsMaximalSplitTorus a) {r : ℕ}
    (e : cocharacterLattice S ≃+ (Fin r → ℤ)) : TorusCoordinates B where
  rank := r
  q := (LocalFieldData.ofInstances k).residueCardinality
  one_lt_q := LocalField.residueCardinality_gt_one k
  valuation := e.toMultiplicative.toMonoidHom.comp
    ((M.cocharacterValuation ha).comp M.torusPointEquiv.symm.toMonoidHom)
  uniformizer := M.torusPoints.comp
    ((M.torusUniformizer a).comp e.toMultiplicative.symm.toMonoidHom)
  valuation_uniformizer c := by
    change e.toMultiplicative (M.cocharacterValuation ha
      (M.torusPointEquiv.symm (M.torusPointEquiv
        (M.torusUniformizer a (e.toMultiplicative.symm c))))) = c
    rw [MulEquiv.symm_apply_apply, M.cocharacterValuation_uniformizer ha,
      MulEquiv.apply_symm_apply]
  ker_valuation := by
    ext t
    obtain ⟨x, rfl⟩ := M.torusPointEquiv.surjective t
    change e.toMultiplicative (M.cocharacterValuation ha
      (M.torusPointEquiv.symm (M.torusPointEquiv x))) = 1 ↔
      M.torusPoints x ∈ B.torusLevel.subgroup
    rw [MulEquiv.symm_apply_apply, ← map_one e.toMultiplicative,
      e.toMultiplicative.injective.eq_iff, ← MonoidHom.mem_ker, M.ker_cocharacterValuation ha,
      M.torusPoints_mem_torusLevel_iff]

theorem torusCoordinates_valuation_uniformizer (ha : IsMaximalSplitTorus a) {r : ℕ}
    (e : cocharacterLattice S ≃+ (Fin r → ℤ)) (ν : cocharacterLattice S) :
    let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm
      (SplitTorusValuation.uniformizerUnit k)
    (M.torusCoordinates ha e).valuation
      (M.torusPoints (rationalPoints.map (Additive.toMul ν ≫ a) x)) =
        Multiplicative.ofAdd (e ν) := by
  dsimp only
  rw [rationalPoints.map_comp_apply]
  change e.toMultiplicative (M.cocharacterValuation ha (M.torusPointEquiv.symm
    (M.torusPointEquiv (M.torusUniformizer a (Multiplicative.ofAdd ν))))) = _
  rw [MulEquiv.symm_apply_apply, M.cocharacterValuation_uniformizer ha]
  rfl

omit [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k] in
/-- A split torus admits an integral coordinate lattice indexed by a finite
initial segment. -/
theorem exists_cocharacterCoordinates (S : FieldCommGroup k) (hS : IsSplitTorus S.toGrp) :
    ∃ r : ℕ, Nonempty (cocharacterLattice S ≃+ (Fin r → ℤ)) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hS
  let := hI
  let := Fintype.ofFinite I
  let eT : S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  exact ⟨Fintype.card I, ⟨(cocharacterLattice.congr eT).trans
    ((splitTorus.cocharacterLatticeEquiv k I).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin I).symm).toAddEquiv)⟩⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel
