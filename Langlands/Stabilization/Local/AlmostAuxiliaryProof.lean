import Langlands.Stabilization.Local.AlmostAuxiliary
import Langlands.Stabilization.Local.AuxiliaryDetectionProof
import Langlands.Stabilization.Local.AuxiliarySumProof
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.SolvablePoints

/-! # Inversion by slicing the auxiliary sums at twisted heights -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HeightChart
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {Y : StableSpace F}

private theorem fixed_eval {p q : rationalPoints M.G} (hc : geometricConjugate M.α p q)
    (χ : FixedCharacter M.α) : rationalCharacterEval χ.val p = rationalCharacterEval χ.val q := by
  let b := toAlgebraicClosure F
  let T := Over.mk b
  let e := baseChangeBasePointsEquiv b M.G
  obtain ⟨x, hx⟩ := hc
  change x⁻¹ * baseChangeBasePoint b M.G p *
    (x ≫ ((GroupScheme.baseChange b).map M.α.hom).hom.hom) = baseChangeBasePoint b M.G q at hx
  have hy := congrArg e hx
  simp only [map_mul, map_inv, e, baseChangeBasePointsEquiv_comp, baseChangeBasePoint,
    MulEquiv.apply_symm_apply] at hy
  have hz := congrArg (characterEval χ.val T) hy
  rw [map_mul, map_mul, map_inv, ← characterEval_characterRestrict, χ.property,
    mul_comm _ (characterEval χ.val T (baseChangeBasePointsEquiv b M.G x)),
    ← mul_assoc, mul_inv_cancel, one_mul] at hz
  have hh := (Gm.pointsEquiv _ T).injective hz
  have hb := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Flat b := hb.2.1
  have : Surjective b := hb.1
  have : Epi b := Flat.epi_of_flat_of_surjective b
  rw [rationalCharacterEval_apply, rationalCharacterEval_apply]
  congr 1
  apply Over.OverMorphism.ext
  apply (cancel_epi b).mp
  simp only [Over.comp_left]
  have hleft := congrArg (fun z => z.left) hh
  simp only [Over.comp_left, Category.assoc, constantPoint] at hleft
  exact hleft

theorem height_of_geometric {p q : rationalPoints M.G} (hc : geometricConjugate M.α p q) :
    (twistedHeight M.α).height p = (twistedHeight M.α).height q := by
  apply congrArg ((twistedHeight M.α).origin + ·)
  apply Subtype.ext
  funext χ
  change (localHeight M.G p).toAdd χ.val = (localHeight M.G q).toAdd χ.val
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, fixed_eval (M := M) hc χ]

private theorem slice_eval {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : Type*} [AddCommGroup H] {D : HeightChart G H} {I : Type*} (O : OrbitalChart D I)
    (i : I) (b : H) (x : O.almost.Q) : O.compact.eval i (O.component b x) =
      point b (O.ht i) * O.almost.eval i x := by
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective x
  change O.value i (D.slice b f) = point b (O.ht i) * O.value i (D.slice (O.ht i) f)
  by_cases hi : O.ht i = b
  · subst b
    simp [point]
  have he : D.compactCut (point b) (D.slice b f) = D.slice b f := by
    apply Subtype.ext
    funext g
    change point b (D.height g) * (point b (D.height g) * f.val g) = point b (D.height g) * f.val g
    by_cases hg : D.height g = b <;> simp [point, hg]
  rw [← he, O.atHeight]
  simp [point, hi]

private theorem compact_eval {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : Type*} [AddCommGroup H] {D : HeightChart G H} {I : Type*} (O : OrbitalChart D I)
    (i : I) (z : O.compact.Q) : O.almost.eval i (O.ofCompact z) = O.compact.eval i z := by
  obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective z
  change O.value i (D.compactCut (point (O.ht i)) f) = O.value i f
  rw [O.atHeight]
  simp [point]

variable [CharZero F]

private theorem row_slice (A : LocalMatching M Y) (p : A.N.rows Y.E) :
    ∃ h : HeightImage M.α, ∀ b x, auxiliaryValue A p ((sourceChart M).component b x) =
      point b h * almostAuxiliaryValue A p x := by
  let R := NormData.consistent (A.reps p)
  have hex : ∃ h, ∀ i ∈ R.reps, (sourceChart M).ht i = h := by
    by_cases hn : R.reps.Nonempty
    · obtain ⟨j, hj⟩ := hn
      refine ⟨(sourceChart M).ht j, fun i hi => height_of_geometric (M := M) ?_⟩
      exact normClass _ _ _ _ A.N.chart A.N.weyl _ _ _
        (R.classes.mem ⟨i, hi⟩).2.2 (R.classes.mem ⟨j, hj⟩).2.2
    · exact ⟨0, fun i hi => (hn ⟨i, hi⟩).elim⟩
  obtain ⟨h, hh⟩ := hex
  refine ⟨h, fun b x => ?_⟩
  let z : M.tests.Q := (sourceChart M).component b x
  change auxiliaryValue A p z = _
  simp only [auxiliaryValue, auxiliarySum, almostAuxiliaryValue, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show M.tests.eval i z = _ from slice_eval (sourceChart M) i b x,
    hh i hi, mul_left_comm]

theorem almostAuxiliaryRestriction : AlmostAuxiliaryRestriction.{u} := by
  intro F _ _ _ _ _ M Y A p
  refine ⟨?_, row_slice A p, ?_⟩
  · intro z
    simp only [almostAuxiliaryValue, auxiliaryValue, auxiliarySum, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (_ * ·) (compact_eval (sourceChart M) i z)
  intro V B q x
  obtain ⟨a, ha⟩ := row_slice A p
  obtain ⟨b, hb⟩ := row_slice B q
  by_cases he : a = b
  · subst b
    refine ⟨(sourceChart M).component a x, ?_, ?_⟩
    · rw [ha]; simp [point]
    · rw [hb]; simp [point]
  refine ⟨(sourceChart M).component a x + (sourceChart M).component b x, ?_, ?_⟩
  · refine (map_add (auxiliaryValue A p) ((sourceChart M).component a x)
      ((sourceChart M).component b x)).trans ?_
    refine (congrArg₂ (· + ·) (ha a x) (ha b x)).trans ?_
    simp [point, he]
  · refine (map_add (auxiliaryValue B q) ((sourceChart M).component a x)
      ((sourceChart M).component b x)).trans ?_
    refine (congrArg₂ (· + ·) (hb a x) (hb b x)).trans ?_
    simp [point, Ne.symm he]

theorem almostAuxiliaryRecovery : AlmostAuxiliaryRecovery.{u} := by
  intro F _ _ _ _ _ G M Y A laws hm L f x s hs
  let y := L.constant laws f
  let U := {p : A.N.rows Y.E // auxiliaryValue A p y ≠ 0}
  let O := sourceChart M
  have loc (z : M.tests.Q) : IsLocallyConstant (fun p : U => auxiliaryValue A p.val z) :=
    (auxiliary_local A laws hm z).comp_continuous continuous_subtype_val
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨a, ha⟩ := row_slice A p.val
  have he (q : A.N.rows Y.E) : auxiliaryValue A q (O.component a x) =
      s q * auxiliaryValue A q (O.component a (O.ofCompact y)) := by
    obtain ⟨b, hb⟩ := row_slice A q
    rw [hb, hb, (almostAuxiliaryRestriction A q).1 y, hs, mul_left_comm]
  have hn : auxiliaryValue A p.val (O.component a (O.ofCompact y)) ≠ 0 := by
    rw [ha, (almostAuxiliaryRestriction A p.val).1 y]
    simpa [point] using p.property
  filter_upwards [(loc (O.component a x)).eventually_eq p,
    (loc (O.component a (O.ofCompact y))).eventually_eq p] with q hq hy
  apply mul_right_cancel₀ hn
  exact (congrArg (s q.val * ·) hy.symm).trans
    ((he q.val).symm.trans (hq.trans (he p.val)))

theorem almostAuxiliarySeparation : AlmostAuxiliarySeparation.{u,w} := by
  intro F _ _ _ _ _ Z laws ht x y
  refine ⟨fun h e p => congrArg _ h, fun h => ?_⟩
  let O := sourceChart Z.X
  have hc (b : HeightImage Z.X.α) : O.component b x = O.component b y := by
    apply (auxiliarySeparation Z laws ht _ _).1.mpr
    intro e p
    obtain ⟨a, ha⟩ := row_slice (Z.main e) p
    rw [ha, ha, h e p]
  apply (orbitalQuotient O.almost).2
  intro i
  have he := congrArg (O.compact.eval i) (hc (O.ht i))
  rw [slice_eval, slice_eval] at he
  simpa only [point, ite_true, one_mul] using he

theorem almostAuxiliary : AlmostAuxiliaryStatement.{u,w} :=
  ⟨almostAuxiliaryRestriction, almostAuxiliaryRecovery, almostAuxiliarySeparation⟩

end Langlands.Stabilization.Local
