import Langlands.Endoscopy.Weighted.OrdinaryPlace

/-! # Rational adeles as fixed points of the cyclic completed torus -/

noncomputable section
universe u v w a b c
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.OrdinaryPlace
open LangSubgroup LangSubgroup.IndexedOrbits CyclicTwists LocalLieFamily
section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : OrdinaryPlace F)
local notation "L" => CompletedField F

/-- Rational torus points over the original local field. -/
abbrev rational := Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ P.chart.T.X

/-- The ambient integral subgroup pulled back to the rational torus. -/
def level : Subgroup P.rational := P.C.B.integralPoints.comap (rationalPoints.map P.chart.ambient)

/-- The constant tuple of completed extensions at all branches of the place. -/
def diagonalMap (n : ℕ) : P.rational →* (Fin (n+1) → P.center) :=
  (diagonal n).comp (centerExtension P.chart.T)

theorem extend_injective : Function.Injective (centerExtension P.chart.T) := by
  have : IsAffine P.chart.T.toGrp.X.left := P.chart.affine
  intro x y h
  have he := congrArg (baseChangeCoeffEquiv F L P.chart.T.toGrp) h
  change baseChangeCoeffEquiv F L P.chart.T.toGrp (rationalExtend F L P.chart.T.toGrp x) =
    baseChangeCoeffEquiv F L P.chart.T.toGrp (rationalExtend F L P.chart.T.toGrp y) at he
  rw [baseChangeCoeffEquiv_rationalExtend, baseChangeCoeffEquiv_rationalExtend] at he
  exact (rationalCoeffEquiv F P.chart.T.toGrp).injective
    (GaloisPoint.extend_injective F L P.chart.T.toGrp he)

theorem diagonal_injective (n : ℕ) : Function.Injective (P.diagonalMap n) :=
  fun _ _ h => P.extend_injective (congrFun h 0)

theorem fixed_iff (x : P.center) :
    P.orbits.action x = x ↔ x ∈ (centerExtension P.chart.T).range := by
  have : IsAffine P.chart.T.toGrp.X.left := P.chart.affine
  have : Smooth P.chart.T.toGrp.X.hom := P.chart.hm.1.smooth
  exact CompletedLie.group_fixed_iff P.Fr P.geometric P.chart.T.toGrp x

theorem cycle_fixed_iff (n : ℕ) (x : Fin (n+1) → P.center) :
    (P.orbits.cycle n).action x = x ↔ x ∈ (P.diagonalMap n).range := by
  change rotate n P.orbits.action.toMonoidHom x = x ↔ _
  rw [rotate_fixed]
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨t, ht⟩ := (P.fixed_iff _).mp h
    exact ⟨t, funext fun i => ht.trans (hc i).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(P.fixed_iff _).mpr ⟨t, rfl⟩, fun _ => rfl⟩

theorem extend_level (t : P.rational) :
    P.orbits.orbits.embed (centerExtension P.chart.T t) ∈ P.subgroup.integral ↔ t ∈ P.level := by
  have h := P.C.B.mem_integralPoints_rationalExtend_iff_valued L
    (rationalPoints.map P.chart.ambient t)
  rw [rationalExtend_map] at h
  exact (P.integral_iff _).trans h

theorem diagonal_level (n : ℕ) (t : P.rational) :
    (P.orbits.cycle n).orbits.embed (P.diagonalMap n t) ∈ (P.subgroup.cycle n).integral ↔
      t ∈ P.level := by
  exact ⟨fun h => (P.extend_level t).mp (h 0), fun h _ => (P.extend_level t).mpr h⟩
end

section
variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i)) (n : V → ℕ)

/-- The rational torus adeles for the ambient model subgroups. -/
abbrev adeles := RestrictedProduct (fun i => (P i).rational) (fun i => (P i).level) cofinite

/-- The local system of ordinary charts repeated over the geometric branches. -/
abbrev cyclic (i : V) := (P i).orbits.cycle (n i)

/-- Fixed subgroup of the completed restricted product under the combined shift. -/
def fixed : Subgroup (family (cyclic P n)).center :=
  (MonoidHom.id _ / frobenius (cyclic P n)).ker

/-- Diagonal extension at every place. -/
def extension : adeles P →* (family (cyclic P n)).center where
  toFun t := RestrictedProduct.mk (fun i => (P i).diagonalMap (n i) (t i)) (by
    filter_upwards [t.property] with i hi
    exact ((P i).diagonal_level (n i) _).mpr hi)
  map_one' := RestrictedProduct.ext _ _ fun i => map_one ((P i).diagonalMap (n i))
  map_mul' x y := RestrictedProduct.ext _ _ fun i =>
    map_mul ((P i).diagonalMap (n i)) (x i) (y i)

theorem extension_injective : Function.Injective (extension P n) := by
  intro x y h
  exact RestrictedProduct.ext _ _ fun i => (P i).diagonal_injective (n i)
    (congrArg (fun z : (family (cyclic P n)).center => z i) h)

theorem mem_fixed_iff (x : (family (cyclic P n)).center) :
    x ∈ fixed P n ↔ ∀ i, x i ∈ ((P i).diagonalMap (n i)).range := by
  change x / frobenius (cyclic P n) x = 1 ↔ _
  rw [div_eq_one, eq_comm]
  constructor
  · intro h i
    exact ((P i).cycle_fixed_iff (n i) _).mp
      (congrArg (fun z : (family (cyclic P n)).center => z i) h)
  · exact fun h => RestrictedProduct.ext _ _ fun i => ((P i).cycle_fixed_iff (n i) _).mpr (h i)

theorem extension_range : (extension P n).range = fixed P n := by
  ext z : 1
  rw [mem_fixed_iff]
  constructor
  · rintro ⟨t, rfl⟩ i
    exact ⟨t i, rfl⟩
  · intro h
    choose t ht using fun i => show ∃ a, (P i).diagonalMap (n i) a = z i from h i
    have ht' : ∀ᶠ i in cofinite, t i ∈ (P i).level := by
      filter_upwards [z.property] with i hi
      apply ((P i).diagonal_level (n i) (t i)).mp
      exact (ht i).symm ▸ hi
    refine ⟨(RestrictedProduct.mk t ht' : adeles P), ?_⟩
    apply RestrictedProduct.ext
    intro i
    exact ht i

/-- The fixed adeles recover the rational restricted product, including the
restriction at almost all places. -/
def fixedEquiv : adeles P ≃* fixed P n :=
  (MonoidHom.ofInjective (extension_injective P n)).trans
    (MulEquiv.subgroupCongr (extension_range P n))

theorem fixedEquiv_apply (t : adeles P) (i : V) (j : Fin (n i + 1)) :
    (fixedEquiv P n t).val i j = centerExtension (P i).chart.T (t i) := rfl
end
end Langlands.Endoscopy.Weighted.OrdinaryPlace
