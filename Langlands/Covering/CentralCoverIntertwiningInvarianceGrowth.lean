import Langlands.Covering.CentralCoverIntertwiningIntegralMajorant
import Langlands.Covering.CentralCoverIntertwiningRationalLevi

/-! Lifted target invariance and moderate growth for regular covering intertwining operators. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (σ : rationalSubgroup F G →* E)
  {jU : parabolicUnipotentImage F p iU →* E} (jV : parabolicUnipotentImage F q iV →* E)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
local notation "Γ" => intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "ν" => intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "lift" => jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
local notation "Op" => intertwiningOperator hK hK' π σ iU l iV jV c π' w

include hπ hσ hjU hjV in
omit [IsAffineHom G.X.hom] [IsTopologicalGroup E] in
/-- The quotient change-of-variable identities imply invariance under the lifted
adelic target radical and rational Levi subgroup. -/
theorem coverIntertwiningOperator_leftInvariant
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hw : IsWeylConjugation p l q l' w c)
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (lam : ComplexCharacterParameter F P) :
    IsLeftInvariantUnder (parabolicCoverSubgroup σ iV l' jV) (Op φ lam) := by
  let S : Subgroup E :=
    { carrier := {x | ∀ e, Op φ lam (x * e) = Op φ lam e}
      one_mem' := fun e => by rw [one_mul]
      mul_mem' := fun {x y} hx hy e => by rw [mul_assoc, hx, hy]
      inv_mem' := fun {x} hx e => by rw [← hx (x⁻¹ * e), mul_inv_cancel_left] }
  suffices h : parabolicCoverSubgroup σ iV l' jV ≤ S from fun _ hx => h hx
  apply sup_le
  · rintro _ ⟨n, rfl⟩
    intro e
    obtain ⟨z, hz⟩ := n.property
    let n' : Vₐ := ⟨n.val, ⟨z, hz⟩⟩
    have he : jV n = lift n' := rfl
    have hlift : IsUnipotentLift π σ _ lift :=
      ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift _,
        fun x hx => hjV.rational _ hx⟩
    change map F V G (iV ≫ q) z = n.val at hz
    unfold intertwiningOperator
    rw [map_mul, hjV.lift, ← hz, hK'.heightPower_unipotent_mul hV.1.isUnipotent iV, he]
    congr 1
    exact (coverIntertwiningRadicalInvariance F G P U V p iU (iV ≫ q) w hU hV.1.smooth
      hV.1.connectedSpace hV.1.isUnipotent E π σ hπ hσ jU lift hjU hlift K hK φ
      (fun x y => hφ _ (Subgroup.mem_sup_left ⟨x, rfl⟩) y) lam n' e).1
  · rintro _ ⟨x, hx, rfl⟩
    intro e
    obtain ⟨m, hm⟩ := hx
    let mA := map F M' G (l' ≫ q) (rational F M' m)
    let b := σ ⟨mA, rationalImage_le_rationalSubgroup (l' ≫ q) ⟨m, rfl⟩⟩
    have hb : σ x = b := by
      apply congrArg σ
      apply Subtype.ext
      exact hm.symm
    have hlift : IsUnipotentLift π σ _ lift :=
      ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun y => hjV.lift _,
        fun y hy => hjV.rational _ hy⟩
    have hbπ : π b = mA := hσ _
    have hmA : mA = map F Q G q (rational F Q (M'.affinePointsTarget l' (CommAlgCat.of F F) m)) := by
      dsimp only [mA]
      rw [map_comp_apply_of_hom, map_rational_eq_rational]
    unfold intertwiningOperator
    rw [hb, map_mul, hbπ, hmA, hK'.heightPower_rational_mul]
    congr 1
    exact (coverIntertwiningRationalLeviInvariance F G P M U Q M' V p iU l q iV l' w c
      hw hU hl hV E π σ hπ hσ jU lift hjU hlift K hK φ hφ lam m e).1

omit [IsTopologicalGroup E] in
/-- At sufficiently regular parameters, covering intertwining operators preserve the
inducing function's moderate growth property, and satisfy the lifted target invariances. -/
def CoverIntertwiningInvarianceGrowthStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  IsIso (subgroupMultiplication l' iV) → IsWeylConjugation p l q l' w c →
  ∀ φ : E → ℂ, IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ → HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      IsLeftInvariantUnder (parabolicCoverSubgroup σ iV l' jV) (Op φ lam) ∧
        HasModerateGrowth rho π (Op φ lam)

set_option maxHeartbeats 1700000 in
omit [IsTopologicalGroup E] in
theorem coverIntertwiningInvarianceGrowth : CoverIntertwiningInvarianceGrowthStatement
    iU l r hA hT iV l' π' w c hK hK' σ jV hπ hσ hjU hjV rho hN hrho := by
  intro hG hU hQ hV hmul hW φ hφ hGrowth
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  have hlift : IsUnipotentLift π σ _ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  obtain ⟨ψ, hψP, hψGrowth, hψ⟩ := exists_moderateGrowth_normMajorant hπ.surjective hGrowth hφ
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψP
  obtain ⟨R, hR⟩ := coverIntertwiningIntegralMajorant (iU := iU) (l' := l') (c := c)
    r hA hT w hK hσ hlift rho hN hrho hG hU hQ hV hmul hW ψ hψP hψGrowth
  refine ⟨R, fun lam hreg => ⟨coverIntertwiningOperator_leftInvariant iU l iV l' π' w c hK hK'
    σ jV hπ hσ hjU hjV hU r.isCompatible.levi hV hW hφ lam, ?_⟩⟩
  obtain ⟨D, B, hD, hB, hB₀, hbd⟩ := hR lam hreg
  let H (e : E) := adelicHeight F G rho (π e)
  let raw := intertwiningIntegral hK π σ iU (iV ≫ q) lift w φ lam
  have hRaw (e : E) : ‖raw e‖ ≤ (∫ x, B x ∂ν) * H e ^ D := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hB.mul_const _) (Eventually.of_forall fun x => hbd φ hψ x e)
  obtain ⟨C, D', hC, hD', hheight⟩ :=
    hK'.exists_norm_heightPower_le_adelicHeight rho hN hrho (-weylParameter l c π' lam)
  let scale : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hscale : 0 < scale := pow_pos (Nat.cast_pos.mpr hN) _
  let B₀ := C * (∫ x, B x ∂ν)
  have hB₀' : 0 ≤ B₀ := mul_nonneg hC.le (integral_nonneg hB₀)
  refine ⟨B₀ * scale ^ (D' + D) + 1, by positivity, D' + D, fun e => ?_⟩
  have hNpos := (adelicSourceNorm_pos F G rho hN (π e)).le
  have hHpos := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN (π e))
  calc
    ‖Op φ lam e‖ ≤ B₀ * H e ^ (D' + D) := by
      change ‖hK'.heightPower (-weylParameter l c π' lam) (π e) * raw e‖ ≤ _
      rw [norm_mul, Real.rpow_add hHpos]
      exact (mul_le_mul (hheight (π e)) (hRaw e) (norm_nonneg _)
        (mul_nonneg hC.le (Real.rpow_nonneg hHpos.le _))).trans_eq (by dsimp only [B₀, H]; ring)
    _ = B₀ * scale ^ (D' + D) * adelicSourceNorm F G rho (π e) ^ (D' + D) := by
      rw [show H e = scale * adelicSourceNorm F G rho (π e) from adelicHeight_eq_scalar_mul_sourceNorm ..,
        Real.mul_rpow hscale.le hNpos]
      simp only [B₀, mul_assoc]
    _ ≤ (B₀ * scale ^ (D' + D) + 1) * adelicSourceNorm F G rho (π e) ^ (D' + D) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hNpos _)

end Langlands.Covering.CentralCover
