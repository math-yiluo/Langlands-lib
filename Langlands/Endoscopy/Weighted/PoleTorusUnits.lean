import Langlands.Endoscopy.Weighted.RamifiedPoleTransport
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCharacters

/-! # Integral points in a torus conjugated by a simple pole -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization PinnedTransition
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 14000

namespace PoleTorus
variable {k : Type u} [Field k] {T T' : CommGroupScheme (Spec (CommRingCat.of k))}

theorem eval_map (f : T ⟶ T') (t : rationalPoints T.toGrp) (χ : characterLattice T') :
    torusCharEval T' χ (rationalPoints.map (CommGroupScheme.groupHom f) t) =
      torusCharEval T (f ≫ χ) t := by
  change Gm.affinePointsEquiv (𝟙 _) ((t ≫ f.hom.hom) ≫ χ.hom.hom) =
    Gm.affinePointsEquiv (𝟙 _) (t ≫ f.hom.hom ≫ χ.hom.hom)
  rw [Category.assoc]

def evalHom (t : rationalPoints T.toGrp) : characterLattice T →+ Additive kˣ where
  toFun χ := Additive.ofMul (torusCharEval T χ t)
  map_add' χ ψ := by
    unfold torusCharEval
    rw [map_add, rationalCharacterEval_add]
    rfl
  map_zero' := by
    unfold torusCharEval
    rw [map_zero, rationalCharacterEval_zero]
    rfl

private theorem all_coordinates {I : Type u} [Fintype I]
    (t : rationalPoints (coordTorus k I).toGrp) (H : Subgroup kˣ)
    (h : ∀ i, torusCharEval (coordTorus k I) (splitTorus.proj _ I i) t ∈ H)
    (χ : characterLattice (coordTorus k I)) : torusCharEval (coordTorus k I) χ t ∈ H := by
  classical
  let e := splitTorus.characterLatticeEquiv k I
  have hx : χ = ∑ i, e χ i • (splitTorus.proj (Spec (CommRingCat.of k)) I i :
      characterLattice (coordTorus k I)) := by
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [← Finset.univ_sum_single (e χ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, show e (splitTorus.proj _ I i) = Pi.single i 1 from
      splitTorus.characterLatticeEquiv_proj I i]
    ext j
    simp [Pi.single_apply]
  change evalHom (T := coordTorus k I) t χ ∈ H.toAddSubgroup
  rw [hx, map_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _ (h i) _

private theorem split_criterion {R : Type u} [CommRing R] [IsDomain R]
    [Algebra R k] [IsFractionRing R k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (M : IntegralModel R k G) {I : Type u} [Fintype I]
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group) (hj : IsClosedSubgroup j)
    (f : T.toGrp ⟶ G) (φ : (coordTorus k I).toGrp ≅ T.toGrp)
    (hφ : M.genericSplitTorusHom j = φ.hom ≫ f) (t : rationalPoints T.toGrp) :
    rationalPoints.map f t ∈ M.integralPoints ↔
      ∀ χ, torusCharEval T χ t ∈ (Units.map (algebraMap R k : R →* k)).range := by
  let c := CommGroupScheme.isoOfGroupIso (T := coordTorus k I) φ
  let x := rationalPoints.map φ.inv t
  have he : rationalPoints.map f t = rationalPoints.map (M.genericSplitTorusHom j) x := by
    change t ≫ f.hom.hom = (t ≫ φ.inv.hom.hom) ≫ (M.genericSplitTorusHom j).hom.hom
    rw [hφ, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id_assoc]
  rw [he]
  have hm := M.genericSplitTorusValue_mem_integralPoints_iff j hj
    (fun i => torusCharEval (coordTorus k I) (splitTorus.proj _ I i) x)
  rw [IntegralModel.genericSplitTorusValue, ← eq_pointsEquiv_symm_torusCharEval] at hm
  refine hm.trans ⟨fun hu χ => ?_, fun hu i => ?_⟩
  · have hv := all_coordinates x (Units.map (algebraMap R k : R →* k)).range hu (c.hom ≫ χ)
    change torusCharEval _ _ (rationalPoints.map (CommGroupScheme.groupHom c.inv) t) ∈ _ at hv
    rwa [eval_map, Iso.inv_hom_id_assoc] at hv
  · change torusCharEval _ _ (rationalPoints.map (CommGroupScheme.groupHom c.inv) t) ∈
      (Units.map (algebraMap R k : R →* k)).range
    rw [eval_map]
    exact hu _
end PoleTorus

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => extensionIntegers F (SeparableClosure F)

open private lift_unit from Langlands.Endoscopy.Weighted.IntegralUnitSteps

private theorem unit_iff (s : (SeparableClosure F)ˣ) :
    s ∈ (Units.map (algebraMap O Ω : O →* Ω)).range ↔ ν s.val = 0 := by
  refine ⟨?_, lift_unit s⟩
  rintro ⟨x,rfl⟩
  change ν (algebraMap O Ω x.val) = 0
  have hu (y : Oˣ) := (Facet.integers_iff (algebraMap O Ω y.val)).mpr ⟨_,rfl⟩
  refine le_antisymm ?_ (hu x)
  calc
    _ ≤ ν (algebraMap O Ω x.val) + ν (algebraMap O Ω (x⁻¹).val) := le_add_of_nonneg_right (hu _)
    _ = 0 := by rw [← AddValuation.map_mul, ← map_mul, Units.mul_inv, map_one, AddValuation.map_one]

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
local notation "P" => C.P.toSplitPinning

theorem split_torus_criterion (t : rationalPoints (P).torus.toGrp) :
    rationalPoints.map (P).inclusion t ∈ A.splitModel.integralPoints ↔
      ∀ χ, ν (torusCharEval (P).torus χ t : Ω) = 0 := by
  obtain ⟨I, hI, j, φ, hj, -, hφ⟩ := A.exists_splitTorus
  rw [PoleTorus.split_criterion A.splitModel j hj (P).inclusion φ hφ]
  exact forall_congr' fun _ => unit_iff _

end LocalLevi.ToralModel

namespace PoleTorus

/-- A unit inverting an odd-order root point separates it from a commuting torus. -/
private theorem separate {G : Type*} [Group G] (K : Subgroup G) {t d u : G}
    (hd : d ∈ K) (hc : Commute d t) (he : d * u = u⁻¹ * d)
    {p : ℕ} (hp : Odd p) (hu : u ^ p = 1) : u * t ∈ K ↔ u ∈ K ∧ t ∈ K := by
  refine ⟨fun h => ?_, fun h => K.mul_mem h.1 h.2⟩
  have hm : u⁻¹ * t ∈ K := by
    have := K.mul_mem (K.mul_mem hd h) (K.inv_mem hd)
    rwa [← mul_assoc d, he, mul_assoc u⁻¹ d, hc.eq, mul_assoc, mul_inv_cancel_right] at this
  have h2 : u ^ 2 ∈ K := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, pow_two] using
      K.mul_mem h (K.inv_mem hm)
  obtain ⟨m, rfl⟩ := hp
  have h1 := K.mul_mem (K.inv_mem (K.pow_mem h2 m)) (show u ^ (2 * m + 1) ∈ K by
    rw [hu]; exact K.one_mem)
  rw [← pow_mul, pow_succ, inv_mul_cancel_left] at h1
  exact ⟨h1, (K.mul_mem_cancel_left h1).mp h⟩

private theorem point_pow {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (w : Ga k ⟶ G) (x : k) (n : ℕ) : fieldRootPoint w x ^ n = fieldRootPoint w (n • x) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, fieldRootPoint_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, fieldRootPoint_add]

open private RamifiedRootStage.ord_le_iff from Langlands.Endoscopy.Weighted.RamifiedRootStage
open Plancherel

private theorem pole_test {Q : RamifiedRootStage F} {s : Q.Kˣ}
    (hs : (fieldOrderUnits Q.K s).toAdd = -1) (x : Ω) :
    0 ≤ ν (x * (s.val : Ω)) ↔ ((1/2 : ℝ) : WithTop ℝ) ≤ ν x := by
  have hv : ν ((s⁻¹).val : Ω) = ((1/2 : ℝ) : WithTop ℝ) := by
    rw [← Q.uniformizer_half]
    have ho : FML.ord Q.K (s⁻¹).val = FML.ord Q.K (LocalField.uniformizer Q.K) := by
      rw [fieldOrderUnits_ord, map_inv, toAdd_inv, hs, neg_neg, LocalField.ord_uniformizer,
        WithTop.coe_one]
    exact le_antisymm ((RamifiedRootStage.ord_le_iff Q (s⁻¹).ne_zero (LocalField.uniformizer_ne_zero _)).mp ho.le)
      ((RamifiedRootStage.ord_le_iff Q (LocalField.uniformizer_ne_zero _) (s⁻¹).ne_zero).mp ho.ge)
  rw [← hv]
  have he : (s.val : Ω) * ((s⁻¹).val : Ω) = 1 := by
    rw [← IntermediateField.coe_mul, Units.mul_inv, IntermediateField.coe_one]
  constructor
  · intro h
    have hm := add_le_add_left h (ν ((s⁻¹).val : Ω))
    simpa only [zero_add, ← AddValuation.map_mul, mul_assoc, he,
      mul_one] using hm
  · intro h
    rw [AddValuation.map_mul]
    exact le_trans (le_of_eq (by rw [← AddValuation.map_mul, mul_comm, he, AddValuation.map_one]))
      (add_le_add_left h (ν (s.val : Ω)))

end PoleTorus

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1)) {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "P" => C.P.toSplitPinning
local notation "u₊" => fieldRootPoint (N.upperMap r)
local notation "j" => rationalPoints.map C.P.toSplitPinning.inclusion
local notation "χ" => C.P.toSplitPinning.rootDatum.root i

private theorem torus_action (t : rationalPoints (P).torus.toGrp) (s : Ω) :
    j t * u₊ s * (j t)⁻¹ = u₊ ((torusCharEval (P).torus χ t : Ω) * s) := by
  have h : VectorGroup.charValue χ (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))) t =
      baseRingEquiv (torusCharEval (P).torus χ t : Ω) :=
    ChevalleyRootFamily.charValue_eq_rationalCharacterEval χ t
  rw [rationalPoints.map_apply, fieldRootPoint, fieldRootPoint, map_mul, ← h]
  exact N.upper_weight r _ t (baseRingEquiv s)

private theorem root_separate (Q : RamifiedRootStage F) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (t : rationalPoints (P).torus.toGrp) (x : Ω) :
    u₊ x * j t ∈ A.splitModel.integralPoints ↔
      u₊ x ∈ A.splitModel.integralPoints ∧ j t ∈ A.splitModel.integralPoints := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hsign : (Plancherel.fieldOrderUnits Q.K 1).toAdd =
      (Plancherel.fieldOrderUnits Q.K (-1)).toAdd := by
    have h := congrArg (fun x => (Plancherel.fieldOrderUnits Q.K x).toAdd)
      (show (-1 : Q.Kˣ) * -1 = 1 by simp)
    simp only [map_one, map_mul, toAdd_mul, toAdd_one] at h ⊢
    omega
  obtain ⟨z, hz⟩ := RamifiedRootStage.exists_poleScale (Q := Q) p hp hsign
  have hsq : (z : Ω) ^ 2 = -1 := by simpa using hz.equation
  let d := N.binary r (sl2Diag z)
  have hd : d ∈ A.splitModel.integralPoints :=
    (overField_mem_modelPoints_iff A.levi d).mp (A.poleScale_mem r N hz)
  refine PoleTorus.separate _ hd ?_ ?_ hp ?_
  · unfold d
    rw [N.binary_diag, SplitPinning.cocharacterPoint_eq_map]
    exact (Commute.all _ _).map (j)
  · unfold d
    rw [KostantRootMaps.fieldRootPoint_inv, ← N.binary_upper, ← N.binary_upper,
      ← map_mul, ← map_mul, SL2.root_action, hsq, neg_one_mul]
  · rw [PoleTorus.point_pow, nsmul_eq_mul, CharP.cast_eq_zero Ω p, zero_mul, fieldRootPoint_zero]

theorem pole_torus_criterion (h : C.Integral) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) {Q : RamifiedRootStage F} {s : Q.Kˣ}
    (hs : (Plancherel.fieldOrderUnits Q.K s).toAdd = -1) (t : rationalPoints (P).torus.toGrp) :
    (u₊ (s.val : Ω))⁻¹ * j t * u₊ (s.val : Ω) ∈ A.splitModel.integralPoints ↔
      (∀ a, ν (torusCharEval (P).torus a t : Ω) = 0) ∧
      ((1/2 : ℝ) : WithTop ℝ) ≤ ν ((torusCharEval (P).torus χ t : Ω) - 1) := by
  rw [mul_assoc, ← inv_mul_cancel_right (j t * u₊ (s.val : Ω)) (j t),
    torus_action A r N, ← mul_assoc, KostantRootMaps.fieldRootPoint_inv,
    ← fieldRootPoint_add, root_separate A r N Q p hp,
    A.upper_integral_iff N r h N.mem.1, split_torus_criterion, and_comm]
  rw [show -(s.val : Ω) + (torusCharEval (P).torus χ t : Ω) * (s.val : Ω) =
    ((torusCharEval (P).torus χ t : Ω) - 1) * (s.val : Ω) by ring, PoleTorus.pole_test hs]

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
