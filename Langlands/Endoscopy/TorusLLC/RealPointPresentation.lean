import Langlands.Endoscopy.TorusLLC.RealNormCharacter
import Langlands.GroupScheme.Rational.RealTorusNormTopology
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.LinearAlgebra.Countable

/-! # Presenting real torus points by signs and norms -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean.RealWeil GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "Γ" => Gal(Ω/ℝ)
local notation "σ" => MW.realWeilProjection j

private local instance : FiniteDimensional ℝ Ω := Module.Finite.equiv realClosureEquiv.toLinearEquiv
private local instance : TopologicalSpace Ω := moduleTopology ℝ Ω
private local instance : IsModuleTopology ℝ Ω := ⟨rfl⟩
private local instance : IsTopologicalRing Ω := IsModuleTopology.isTopologicalRing ℝ Ω

theorem realProjection_j_ne_one : σ ≠ 1 := by
  intro h
  rw [realWeilProjection_apply, ← map_one realClosureEquiv.autCongr] at h
  have hj := (toGalois_eq_one j).mp (realClosureEquiv.autCongr.injective h)
  exact Bool.noConfusion hj

theorem realGalois_univ : (Finset.univ : Finset Γ) = {1, σ} := by
  have hc : Nat.card Γ = 2 := (IsGalois.card_aut_eq_finrank ℝ Ω).trans
    (realClosureEquiv.toLinearEquiv.finrank_eq.symm.trans Complex.finrank_real_complex)
  obtain ⟨_, _, h⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp hc
  ext τ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases ht : τ = 1
  · exact Or.inl ht
  · exact Or.inr ((h τ ht).trans (h σ realProjection_j_ne_one).symm)

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))

local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)) T
local notation "Y" => cocharacterLattice U
local notation "P" => TorusPoints Ω U
local notation "RT" => TorusPoints ℝ T
local notation "ρ" => torusAction ℝ Ω T

/-- Fixed geometric cocharacters in multiplicative notation. -/
def realFixed : Subgroup (Multiplicative Y) where
  carrier := {m | ρ σ m.toAdd = m.toAdd}
  one_mem' := map_zero _
  mul_mem' := by
    intro m n (hm : ρ σ m.toAdd = m.toAdd) (hn : ρ σ n.toAdd = n.toAdd)
    change ρ σ (m.toAdd + n.toAdd) = _
    rw [map_add, hm, hn]; rfl
  inv_mem' := by
    intro m (hm : ρ σ m.toAdd = m.toAdd)
    change ρ σ (-m.toAdd) = _
    rw [map_neg, hm]; rfl

/-- Extension of real points to split coordinates. -/
def realExtend : RT →* P := (realGeometricEquiv T).symm.toMonoidHom.comp
  (GaloisPoint.extend ℝ Ω T.toGrp)

theorem realGeometricEquiv_extend (x : RT) :
    realGeometricEquiv T (realExtend T x) = GaloisPoint.extend ℝ Ω T.toGrp x :=
  (realGeometricEquiv T).apply_symm_apply _

variable [IsAffine T.X.left]

theorem realExtend_injective : Function.Injective (realExtend T) :=
  (realGeometricEquiv T).symm.injective.comp (GaloisPoint.extend_injective ℝ Ω T.toGrp)

/-- The point norm with codomain the real points. -/
def realPointNorm : P →* RT := (GaloisPoint.norm ℝ Ω T).comp (realGeometricEquiv T).toMonoidHom

theorem realExtend_norm (y : P) : realExtend T (realPointNorm T y) = realNorm T y := by
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_extend, realNorm_apply, map_mul, realGeometricEquiv_conj]
  change GaloisPoint.extend ℝ Ω T.toGrp (GaloisPoint.norm ℝ Ω T (realGeometricEquiv T y)) = _
  rw [GaloisPoint.extend_norm, realGalois_univ, Finset.prod_insert
    (Finset.notMem_singleton.mpr realProjection_j_ne_one.symm), Finset.prod_singleton,
    GaloisPoint.conjugate_one]

variable (hT : IsTorus T.toGrp)

omit [IsAffine T.X.left] in
include hT in
private theorem realSign_fixed (m : realFixed T) :
    realGeometricEquiv T (realSign T m.val) ∈ GaloisPoint.fixedSubgroup ℝ Ω T.toGrp := by
  intro τ
  have ht : τ ∈ ({1, σ} : Finset Γ) := realGalois_univ ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp ht with h | h
  · rw [h, GaloisPoint.conjugate_one]
  · rw [Finset.mem_singleton.mp h, ← realGeometricEquiv_conj]
    have he := realConj_sign T hT m.val.toAdd
    rw [show ρ σ m.val.toAdd = m.val.toAdd from m.property] at he
    exact congrArg (realGeometricEquiv T) he

/-- The real point corresponding to the sign of a fixed cocharacter. -/
def realPointSign : realFixed T →* RT :=
  (GaloisPoint.fixedEquiv ℝ Ω T.toGrp).symm.toMonoidHom.comp
    (((realGeometricEquiv T).toMonoidHom.comp ((realSign T).comp (realFixed T).subtype)).codRestrict
      (GaloisPoint.fixedSubgroup ℝ Ω T.toGrp) (realSign_fixed T hT))

theorem realExtend_sign (m : realFixed T) : realExtend T (realPointSign T hT m) = realSign T m.val := by
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_extend]
  exact GaloisPoint.extend_fixedEquiv_symm ℝ Ω T.toGrp
    ⟨realGeometricEquiv T (realSign T m.val), realSign_fixed T hT m⟩

/-- The product of the sign and norm maps. -/
def realPresentation : realFixed T × P →* RT :=
  ((realPointSign T hT).comp (MonoidHom.fst _ _)) * ((realPointNorm T).comp (MonoidHom.snd _ _))

theorem realPresentation_apply (m : realFixed T) (y : P) :
    realPresentation T hT (m, y) = realPointSign T hT m * realPointNorm T y := rfl

theorem realPresentation_surjective : Function.Surjective (realPresentation T hT) := by
  intro x
  obtain ⟨ν, y, hν, hx⟩ := realTorusNormRepresentatives ℝ (RingEquiv.refl ℝ) T hT x
  refine ⟨(⟨ofAdd ν, hν σ⟩, (realGeometricEquiv T).symm y), ?_⟩
  apply realExtend_injective T
  rw [realPresentation_apply, map_mul, realExtend_sign, realExtend_norm]
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_extend, map_mul, realNorm_apply, map_mul, realGeometricEquiv_conj,
    MulEquiv.apply_symm_apply]
  exact (hx σ realProjection_j_ne_one).symm

include hT in
theorem realPointNorm_continuous : Continuous (realPointNorm T) := by
  let := hT.isConnectedReductive_of_fieldSplitting.smooth
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine (baseChanged ℝ Ω T.toGrp).X.left := isAffine_of_isAffineHom (baseChanged ℝ Ω T.toGrp).X.hom
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology ℝ T.X
  let : TopologicalSpace (rationalPoints (baseChanged ℝ Ω T.toGrp)) := rationalPointTopology Ω (baseChanged ℝ Ω T.toGrp).X
  let e : rationalPoints T.toGrp ≃ₜ RT := rationalPointsAffineHomeomorph (R := ℝ) T.toGrp
  let f : rationalPoints (baseChanged ℝ Ω T.toGrp) ≃ₜ P := rationalPointsAffineHomeomorph (R := Ω) (baseChanged ℝ Ω T.toGrp)
  have hc := e.continuous.comp ((GaloisNorm.rationalNormContinuousHom ℝ Ω T).continuous.comp
    f.symm.continuous)
  apply hc.congr
  intro y
  change e (rationalNorm ℝ Ω T (f.symm y)) = realPointNorm T y
  have he (x : rationalPoints T.toGrp) : rationalCoeffEquiv ℝ T.toGrp x = e x :=
    rationalCoeffEquiv_eq ℝ T.toGrp x
  have hf (x : rationalPoints (baseChanged ℝ Ω T.toGrp)) : rationalCoeffEquiv Ω (baseChanged ℝ Ω T.toGrp) x = f x :=
    rationalCoeffEquiv_eq Ω (baseChanged ℝ Ω T.toGrp) x
  rw [← he, rationalCoeffEquiv_rationalNorm, ← GaloisNorm.baseChange_rationalCoeff, hf,
    Homeomorph.apply_symm_apply]
  rfl

omit [IsAffine T.X.left] in
include hT in
private theorem realFixed_countable : Countable (realFixed T) := by
  have hU := real_split T hT
  let : Module.Finite ℤ (characterLattice U) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hU).2
  let : Module.Free ℤ (characterLattice U) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hU).1
  let : Countable (Module.Dual ℤ (characterLattice U)) :=
    Finsupp.Countable.of_moduleFinite (R := ℤ)
  let : Countable Y := Function.Injective.countable
    hU.isPerfPair_latticePairing.bijective_right.injective
  exact Function.Injective.countable (toAdd.injective.comp
    (show Function.Injective (Subtype.val : realFixed T → Multiplicative Y) from
      Subtype.val_injective))

omit [IsAffine T.X.left] in
include hT in
private theorem realGeometric_topology : IsTopologicalGroup P ∧ SigmaCompactSpace P := by
  let : TopologicalSpace (CommAlgCat.of Ω Ω) := inferInstanceAs (TopologicalSpace Ω)
  let : IsTopologicalRing (CommAlgCat.of Ω Ω) := inferInstanceAs (IsTopologicalRing Ω)
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine (U).toGrp.X.left :=
    isAffine_of_isAffineHom (baseChanged ℝ Ω T.toGrp).X.hom
  let : IsTopologicalGroup P := GroupScheme.affinePointsIsTopologicalGroup (U).toGrp
    (CommAlgCat.of Ω Ω)
  refine ⟨inferInstance, ?_⟩
  obtain ⟨I, _, ν, p, hp⟩ := split_points_prod U (real_split T hT)
  let f : (I → ℂˣ) → P := fun a => ∏ i, cocharacterPoint U (ν i) (realComplexUnits.symm (a i))
  have hc : Continuous f := continuous_finsetProd _ fun i _ =>
    (continuous_cocharacterPoint U (ν i)).comp
      (realComplexUnits.symm.continuous.comp (continuous_apply i))
  have hs : Function.Surjective f := by
    intro y
    refine ⟨fun i => realComplexUnits (p i y), ?_⟩
    simp only [f, ContinuousMulEquiv.symm_apply_apply]
    exact (hp y).symm
  rw [← isSigmaCompact_univ_iff, ← Set.range_eq_univ.mpr hs]
  let : SigmaCompactSpace ℂˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let : SigmaCompactSpace (I → ℂˣ) := inferInstance
  exact isSigmaCompact_range hc

include hT in
private theorem realPoint_topology : IsTopologicalGroup RT ∧ T2Space RT ∧ LocallyCompactSpace RT := by
  let : TopologicalSpace (CommAlgCat.of ℝ ℝ) := inferInstanceAs (TopologicalSpace ℝ)
  let : IsTopologicalRing (CommAlgCat.of ℝ ℝ) := inferInstanceAs (IsTopologicalRing ℝ)
  let : T2Space (CommAlgCat.of ℝ ℝ) := inferInstanceAs (T2Space ℝ)
  let : LocallyCompactSpace (CommAlgCat.of ℝ ℝ) := inferInstanceAs (LocallyCompactSpace ℝ)
  let := hT.isConnectedReductive_of_fieldSplitting.smooth
  exact ⟨GroupScheme.affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of ℝ ℝ),
    GroupScheme.affinePointsT2Space T.toGrp (CommAlgCat.of ℝ ℝ),
    GroupScheme.affinePointsLocallyCompactSpace T.toGrp (CommAlgCat.of ℝ ℝ)⟩

/-- The sign and norm presentation realizes the topology of the real torus as
the quotient of the discrete fixed lattice times the complex torus. -/
theorem realPresentation_quotient [TopologicalSpace (realFixed T)] [DiscreteTopology (realFixed T)] :
    _root_.Topology.IsQuotientMap (realPresentation T hT) := by
  obtain ⟨h₁, h₂, h₃⟩ := realPoint_topology T hT
  obtain ⟨h₄, h₅⟩ := realGeometric_topology T hT
  let := realFixed_countable T hT
  have hs := realPresentation_surjective T hT
  have hc : Continuous (realPresentation T hT) :=
    ((continuous_of_discreteTopology (f := realPointSign T hT)).comp continuous_fst).mul
      ((realPointNorm_continuous T hT).comp continuous_snd)
  exact ((realPresentation T hT).isOpenMap_of_sigmaCompact hs hc).isQuotientMap hc hs

end Langlands.Endoscopy.TorusLLC
