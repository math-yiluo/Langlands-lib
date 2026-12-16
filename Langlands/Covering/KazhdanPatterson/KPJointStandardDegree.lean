import Langlands.Covering.KazhdanPatterson.KPJointDegreeCut

/-! # Determinant degrees of normalized standard Hecke words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Hecke Hecke.HeckeAlgebra.Corner
open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped Classical ComplexConjugate
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {χ : Fˣ →* ℂˣ} {η : Subgroup.center σ.Extension →* ℂˣ}
local notation "G" => GeneralLinear (r+1) F
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "Z" => Subgroup.subtype (Subgroup.center σ.Extension)
local notation "L" => Fin (r+2) × Bool
local notation "d" => kpTraceDeterminantDegree F (r+1)

/-- Determinant class of one standard Hecke letter, inverted for an adjoint. -/
def kpJointLetterDegree (r : ℕ) (ϖ : Fˣ) (z : Fin (r+2) × Bool) : Fˣ ⧸ FML.unitGroup F :=
  let a := kpTraceDeterminantDegree F (r+1) (diagonalUnits (kpStandardTuple r ϖ z.1))
  if z.2 then a⁻¹ else a

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpJointDegreeCut.linearUnit {f : G → ℂ} (hf : IsSphericalCosetFunction K scalar χ 1 1 f) :
    kpJointDegreeCut d (1 : Fˣ ⧸ FML.unitGroup F) f = kpIntegralUnitFunction := by
  funext x
  rw [kpJointDegreeCut]
  split_ifs with hx
  · exact eq_kpIntegralUnitFunction_of_unit_det (Nat.succ_pos r) hf
      ((QuotientGroup.eq_one_iff (determinant x)).mp hx)
  · rw [kpIntegralUnitFunction, ite_eq_right (mt kpTraceDeterminantDegree.integral hx)]

variable {B : Type} [Group B] (j : σ.Extension ≃* B)
local notation "p" => ((d).comp (projection σ)).comp j.symm.toMonoidHom

theorem kpJointDegreeCut.coverUnit {hn : (n : F) ≠ 0} (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {ε : rootsOfUnity n F →* ℂˣ} (hε : ∀ a, η ⟨inl σ a, σ.inl_mem_center a⟩ = ε a)
    {u : B → ℂ} (hu : IsSphericalCosetFunction D.lift.range Z η 1 1 (u ∘ j)) :
    kpJointDegreeCut (p) (1 : Fˣ ⧸ FML.unitGroup F) u = kpCoveredIntegralUnitFunction σ D ε ∘ j.symm := by
  funext x
  rw [kpJointDegreeCut]
  split_ifs with hx
  · have he := eq_kpCoveredIntegralUnitFunction_of_unit_det σ D ε (Nat.succ_pos r) hn hD hε hu
      ((QuotientGroup.eq_one_iff (determinant (projection σ (j.symm x)))).mp hx)
    simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using he
  · have hp : projection σ (j.symm x) ∉ D.base := by
      intro h
      apply hx
      apply kpTraceDeterminantDegree.integral (x := projection σ (j.symm x))
      rwa [← hD.1]
    rw [Function.comp_apply, kpCoveredIntegralUnitFunction, dite_eq_right hp]

private theorem degree_pow_prod {A W : Type} [CommGroup A] (s : W → A) (l : List W) (m : ℕ) :
    (l.map (fun z => s z ^ m)).prod = (l.map s).prod ^ m := by
  induction l with
  | nil => simp
  | cons w l h => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, h, mul_pow]

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  (μ : Measure X) [μ.IsHaarMeasure] (U : OpenSubgroup X) (hU : IsCompact (U : Set X))
  (e : X ≃* GeneralLinear (r+1) F) (he : ∀ x, e x ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F) ↔ x ∈ U)
  (ν : Measure σ.Extension) [ν.IsHaarMeasure] (V : OpenSubgroup σ.Extension)
  (hV : IsCompact (V : Set σ.Extension)) (hLV : V.toSubgroup = D.lift.range)
  (hD : D.base.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F))
  (ϖ : Fˣ) (g : Fin (r+2) → X) (hg : ∀ i, e (g i) = diagonalUnits (kpStandardTuple r ϖ i))
local notation "lTest" => fun z : L => kpTraceCornerLetter (doubleCoset U hU μ (g z.1)) z.2
local notation "rTest" => fun z : L => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include he hg in
theorem kpJointDegreeCut.standardLinear (l : List L) (f : G → ℂ) :
    kpTraceInsertWord (X := fun _ : L => X) (fun _ => μ) (fun _ => ⇑e) (lTest) l
      (kpJointDegreeCut d (1 : Fˣ ⧸ FML.unitGroup F) f) = kpJointDegreeCut d (l.map (kpJointLetterDegree r ϖ)).prod
        (kpTraceInsertWord (X := fun _ : L => X) (fun _ => μ) (fun _ => ⇑e) (lTest) l f) := by
  apply kpJointDegreeCut.insertWord
  intro z x hx
  have hs (x : X) (h : x ∈ U) : d (e x) = 1 := kpTraceDeterminantDegree.integral ((he x).mpr h)
  have h := kpTraceCornerLetter.degree (A := Fˣ ⧸ FML.unitGroup F) (μ := μ) (hU := hU) d e.toMonoidHom hs
    (g z.1) z.2 (c := 1) (map_one _) x
  rw [one_smul] at h
  have heq : d (e x) = if z.2 then (d (e (g z.1)))⁻¹ else d (e (g z.1)) := h hx
  rw [hg] at heq
  exact heq

include hLV hD in
theorem kpJointDegreeCut.standardCover (l : List L) (u : B → ℂ) :
    kpTraceInsertWord (X := fun _ : L => σ.Extension) (fun _ => ν) (fun _ => ⇑j) (rTest) l
      (kpJointDegreeCut (p) (1 : Fˣ ⧸ FML.unitGroup F) u) = kpJointDegreeCut (p) ((l.map (kpJointLetterDegree r ϖ)).prod ^ n)
        (kpTraceInsertWord (X := fun _ : L => σ.Extension) (fun _ => ν) (fun _ => ⇑j) (rTest) l u) := by
  rw [← degree_pow_prod (A := Fˣ ⧸ FML.unitGroup F)]
  apply kpJointDegreeCut.insertWord
  intro z x hx
  have hp (y : σ.Extension) : (p) (j y) = d (projection σ y) := by
    change d (projection σ (j.symm (j y))) = _
    rw [j.symm_apply_apply]
  have hs (y : σ.Extension) (h : y ∈ V) : (p) (j y) = 1 := by
    change y ∈ V.toSubgroup at h
    rw [hLV] at h
    obtain ⟨k,rfl⟩ := h
    rw [hp, D.projects]
    exact kpTraceDeterminantDegree.integral (hD ▸ k.property)
  let a := kpStandardTuple r ϖ z.1
  have h := kpTraceCornerLetter.degree (A := Fˣ ⧸ FML.unitGroup F) (μ := ν) (hU := hV) (p) j.toMonoidHom hs
    (sectionMap σ (diagonalUnits (a ^ n))) z.2
    (c := (kpDiagonalHalfModulus F (a ^ n) : ℂ) / (kpDiagonalHalfModulus F a : ℂ)) (by simp) x hx
  change (p) (j x) = if z.2 then ((p) (j (sectionMap σ (diagonalUnits (a ^ n)))))⁻¹
    else (p) (j (sectionMap σ (diagonalUnits (a ^ n)))) at h
  rw [h, hp, NormalizedTwoCocycle.Extension.projection_sectionMap, map_pow, map_pow]
  change _ = (if z.2 then (d (diagonalUnits a))⁻¹ else d (diagonalUnits a)) ^ n
  split
  · exact (inv_pow (d (diagonalUnits a)) n).symm
  · rfl

end Langlands.KazhdanPatterson
