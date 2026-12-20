import Langlands.Endoscopy.Weighted.CorootCorrection
import Langlands.Endoscopy.Weighted.FinitePinnedChartProof
import Langlands.Endoscopy.Weighted.PinnedOrderProof
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # The Weyl norm on central products of coroots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u v

namespace CorootCorrection

variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] (P : SplitPinning H)

local notation "S" => Spec (CommRingCat.of k)
local notation "V" => Over.mk (𝟙 S)

private theorem separate (y : rationalPoints P.torus.toGrp)
    (hy : ∀ χ : characterLattice P.torus, evalPoint y χ = 0) : y = 1 := by
  obtain ⟨I, _, ⟨e⟩⟩ := P.isSplitTorus
  let f : P.torus ≅ splitTorus.commGroupScheme S I := CommGroupScheme.isoOfGroupIso e
  apply (rationalPoints.mapEquiv e).injective
  rw [map_one]
  apply (splitTorus.pointsEquiv I V).injective
  rw [map_one]
  funext i
  have h := congrArg Additive.toMul (hy (f.hom ≫ splitTorus.proj S I i))
  rw [evalPoint_apply, comp_groupHom_comp] at h
  rw [← splitTorus.comp_proj]
  change Gm.pointsEquiv S V ((y ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
    (CommGroupScheme.groupHom (splitTorus.proj S I i)).hom.hom) = 1
  rw [h, toMul_zero, map_one]

private theorem eval_reflection {y : rationalPoints P.torus.toGrp}
    (hy : rationalPoints.map P.inclusion y ∈ Subgroup.center (rationalPoints H))
    (i : P.rootIndex) (χ : characterLattice P.torus) :
    evalPoint y (P.rootDatum.reflection i χ) = evalPoint y χ := by
  obtain ⟨n, s, hs, hr⟩ := P.isRootDatum.2.2 i
  have h : y ≫ (CommGroupScheme.groupHom s.inv).hom.hom = y := by
    let : Mono P.inclusion.hom.hom := P.isMaximalTorus.2.1.mono_overHom
    apply (cancel_mono P.inclusion.hom.hom).mp
    change (y ≫ (CommGroupScheme.groupHom s.symm.hom).hom.hom) ≫ _ = _
    rw [← hs.inv.conj_comp V y]
    have hc := Subgroup.mem_center_iff.mp hy (H.constantPoint n⁻¹ V)
    change _ * (y ≫ P.inclusion.hom.hom) = _ at hc
    rw [hc, mul_inv_cancel_right]
    rfl
  apply Additive.toMul.injective
  rw [← hr, characterAut_apply, evalPoint_apply, comp_groupHom_comp, h, evalPoint_apply]

private theorem eval_weyl {y : rationalPoints P.torus.toGrp}
    (hy : rationalPoints.map P.inclusion y ∈ Subgroup.center (rationalPoints H))
    (w : P.rootDatum.weylGroup) (χ : characterLattice P.torus) :
    evalPoint y (P.rootDatum.weylGroupRootRep w χ) = evalPoint y χ := by
  obtain ⟨g, hg⟩ := w
  change evalPoint y (g • χ) = _
  induction hg using RootPairing.weylGroup.induction generalizing χ with
  | mem i => exact eval_reflection P hy i χ
  | one => rw [one_smul]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh]

private theorem eval_invariant [Module.Free ℤ (characterLattice P.torus)]
    (χ : characterLattice P.torus) (hχ : χ ∈ P.rootDatum.weylGroupRootRep.invariants)
    {y : rationalPoints P.torus.toGrp} (hy : y ∈ corootPoints P) : evalPoint y χ = 0 := by
  let f := rationalPoints.map (CommGroupScheme.groupHom χ)
  suffices corootPoints P ≤ f.ker from Additive.toMul.injective (this hy)
  rw [corootPoints, Subgroup.closure_le]
  rintro _ ⟨i, x, rfl⟩
  have hi := (DiagramCentersProof.weyl_fixed_iff P.rootDatum χ).mp hχ i
  change P.rootDatum.toLinearMap χ (P.rootDatum.coroot i) = 0 at hi
  rw [P.isRootDatum.1, latticePairing_apply] at hi
  have hzero : P.rootDatum.coroot i ≫ χ = 0 := (gmEndEquiv k).injective (by rw [hi, map_zero])
  change (x ≫ (CommGroupScheme.groupHom (P.rootDatum.coroot i)).hom.hom) ≫
    (CommGroupScheme.groupHom χ).hom.hom = 1
  rw [← comp_groupHom_comp, hzero, comp_groupHom_zero]

theorem central_pow [Module.Free ℤ (characterLattice P.torus)] {z : rationalPoints H}
    (hc : z ∈ Subgroup.center (rationalPoints H))
    (hz : z ∈ (corootPoints P).map (rationalPoints.map P.inclusion)) :
    z ^ Nat.card P.rootDatum.weylGroup = 1 := by
  classical
  let := Ngo.finite_weylGroup P.rootDatum
  let := Fintype.ofFinite P.rootDatum.weylGroup
  obtain ⟨y, hy, rfl⟩ := hz
  rw [← map_pow]
  suffices y ^ Nat.card P.rootDatum.weylGroup = 1 by rw [this, map_one]
  apply separate P
  intro χ
  have h := eval_invariant P (P.rootDatum.weylGroupRootRep.norm χ)
    (fun g => P.rootDatum.weylGroupRootRep.self_norm_apply g χ) hy
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, eval_weyl P hc,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  apply Additive.toMul.injective
  change rationalPoints.map (CommGroupScheme.groupHom χ) (y ^ _) = 1
  rw [map_pow]
  exact congrArg Additive.toMul h

theorem coprime_card {p : ℕ} (hp : p.Prime)
    [Module.Free ℤ (characterLattice P.torus)] [Module.Finite ℤ (characterLattice P.torus)]
    (hlt : Module.finrank ℤ (characterLattice P.torus) < p - 1) :
    p.Coprime (Nat.card P.rootDatum.weylGroup) := by
  let := Ngo.finite_weylGroup P.rootDatum
  have : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p h
  have hw' : P.rootDatum.weylGroupRootRep w ≠ 1 := by
    intro he
    have hw1 : w = 1 := by
      apply Subtype.ext
      apply RootPairing.Equiv.weightHom_injective P.rootDatum
      apply LinearEquiv.ext
      intro χ
      exact LinearMap.congr_fun he χ
    rw [hw1, orderOf_one] at hw
    exact hp.ne_one hw.symm
  exact hlt.not_ge (PinnedOrder.lattice_dimension hp _ (by
    rw [← map_pow, ← hw, pow_orderOf_eq_one, map_one]) hw')

end CorootCorrection

attribute [local instance] twistedLeviTopology

/-- For the coroot choice the chart requires no further prime bound. -/
theorem corootCorrection : CorootCorrectionStatement.{u,v} := by
  intro F _ _ _ _ G M _ X B U m T ht
  classical
  let := T.charZero
  let L := inertiaFixedField F
  let P := T.pinning.pin
  let W := P.rootDatum.weylGroup
  let := Ngo.finite_weylGroup P.rootDatum
  obtain ⟨I, _, ⟨e⟩⟩ := P.isSplitTorus
  let eX : characterLattice P.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).trans
      (splitTorus.characterLatticeEquiv L I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice P.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice P.torus) := Module.Finite.equiv eX.symm
  refine ⟨T.coprime_pinned_order, Nat.card_pos (α := W), ?_, ?_⟩
  · have hp := residueChar_prime F
    apply CorootCorrection.coprime_card P hp
    let := Fintype.ofFinite I
    rw [eX.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    by_contra! h
    obtain ⟨eF, heF, _, _, hall⟩ := PinnedOrder.geometric_bound P T.bound e
    have hlt := hall (residueChar F) hp.pos (by rwa [Nat.totient_prime hp])
    have := Nat.le_mul_of_pos_right (residueChar F) heF
    omega
  · intro σ
    let t := rationalPoints.map P.inclusion T.pinning.t
    let BC := GroupScheme.baseChange (baseMap F L)
    have h1 := ht 1
    rw [rationalConjugate_one] at h1
    apply CorootCorrection.central_pow P _ ((corootPoints P).map
      (rationalPoints.map P.inclusion) |>.mul_mem (ht σ) (Subgroup.inv_mem _ h1))
    exact FinitePinnedChart.central (rationalConjugate F L G σ)
      (rationalPoints.mapEquiv (BC.mapIso T.pinning.θ.asIso))
      (rationalPoints.mapEquiv (BC.mapIso T.δ)) t
      (FinitePinnedChart.theta_action T)
      (rationalConjugate_naturality F L T.pinning.θ.asIso.hom σ)
      (rationalConjugate_naturality F L T.δ.hom σ)

end Langlands.Endoscopy.Weighted
