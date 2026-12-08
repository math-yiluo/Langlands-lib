import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Global.AdelicLeviFiniteVolume

/-! # The bound for covering Eisenstein constant-term unfolding

On a lifted subgroup with compact rational quotient, a compact-uniform majorant
for the Eisenstein terms and rational reindexing bound the sum of absolute
values over the entire lifted orbit. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

section Reindex

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {φ : E → ℂ}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- Rational reindexing also preserves the sum of the norms of the covering terms. -/
theorem tsum_enorm_parameterTwist_rational_mul (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (lam : ComplexCharacterParameter F P) (delta : rationalSubgroup F G) (x : E) :
    (∑' c : ParabolicRationalCosets F p,
      ‖parameterTwist hK π φ lam (σ c.out * (σ delta * x))‖ₑ) =
    ∑' c : ParabolicRationalCosets F p, ‖parameterTwist hK π φ lam (σ c.out * x)‖ₑ := by
  let H := parabolicRationalSubgroup F p
  let equiv : ParabolicRationalCosets F p ≃ ParabolicRationalCosets F p :=
    (LeftCosetSpace.rightTranslateHomeomorph H delta).toEquiv
  calc
    _ = ∑' c : ParabolicRationalCosets F p,
        ‖parameterTwist hK π φ lam (σ (Quotient.out (equiv c)) * x)‖ₑ := by
      apply tsum_congr
      intro c
      have hc : Quotient.mk (QuotientGroup.rightRel H) (c.out * delta) = equiv c := by
        change LeftCosetSpace.rightTranslate H delta (LeftCosetSpace.mk H c.out) =
          LeftCosetSpace.rightTranslate H delta c
        exact congrArg (LeftCosetSpace.rightTranslate H delta) (Quotient.out_eq c)
      rw [parameterTwist_eq_of_representative hK hσ hjU hφ hl hU lam x (equiv c) _ hc,
        map_mul, mul_assoc]
    _ = _ := equiv.tsum_eq (fun c => ‖parameterTwist hK π φ lam (σ (Quotient.out c) * x)‖ₑ)

end Reindex

/-- A finite uniform bound for the sum of norms on a lifted subgroup orbit whose
rational quotient is compact, for sufficiently regular Eisenstein parameters. -/
def CoverConstantTermOrbitBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ),
      IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
      HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ (lam : ComplexCharacterParameter F P), r.IsRegularParameter hA hT R lam →
      ∀ (V : GroupScheme (Spec (CommRingCat.of F))) [IsAffine V.X.left]
        (i : V ⟶ G) [IsClosedImmersion i.hom.hom.left]
        [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range i))],
      ∀ (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) →* E),
        IsUnipotentLift π σ (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i)) jV →
      ∀ x : E, ∃ B : ℝ≥0∞, B ≠ ∞ ∧
        ∀ n : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i),
          (∑' c : ParabolicRationalCosets F p,
            ‖parameterTwist hK π φ lam (σ (Quotient.out c) * (jV n * x))‖ₑ) ≤ B

theorem coverConstantTermOrbitBound : CoverConstantTermOrbitBoundStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU
    K hK N rho φ hinv hφ
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hinv hφ
  obtain ⟨d, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  refine ⟨R, fun lam hlam V _ i _ _ jV hjV x => ?_⟩
  let Vₐ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i)
  let Vᵣ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range i)
  have : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G i
  have : LocallyCompactSpace Vₐ := this.locallyCompactSpace
  obtain ⟨C, hC, hrep⟩ := LeftCosetSpace.exists_isCompact_cover Vᵣ
  let liftC (n : Vₐ) := jV n * x
  have hc : Continuous liftC := hjV.continuous.mul continuous_const
  obtain ⟨b, hb, hmajorant⟩ :=
    hR (liftC '' C) (hC.image hc) d e {e.symm lam} isCompact_singleton (by
      rintro s rfl
      simpa only [LinearEquiv.apply_symm_apply] using hlam)
  obtain ⟨m, -, hm⟩ := hrep (1 : Vₐ)
  have hb₀ (c : ParabolicRationalCosets F p) : 0 ≤ b c :=
    (norm_nonneg _).trans (hmajorant c _ ⟨m * 1, hm, rfl⟩ _ (mem_singleton _))
  refine ⟨ENNReal.ofReal (∑' c, b c), ENNReal.ofReal_ne_top, fun n => ?_⟩
  obtain ⟨delta, hdelta, hn⟩ := hrep n
  have hδr : delta.val ∈ rationalSubgroup F G := by
    obtain ⟨y, hy⟩ := hdelta
    exact ⟨y.val, congrArg Subtype.val hy⟩
  let deltaF : rationalSubgroup F G := ⟨delta.val, hδr⟩
  have hmove : σ deltaF⁻¹ * (jV (delta * n) * x) = jV n * x := by
    rw [map_inv, ← hjV.rational delta hδr, map_mul, mul_assoc (jV delta), inv_mul_cancel_left]
  have hsum := tsum_enorm_parameterTwist_rational_mul hK hσ hjU hinv r.isCompatible.levi hU
    lam deltaF⁻¹ (jV (delta * n) * x)
  rw [hmove] at hsum
  rw [hsum, ENNReal.ofReal_tsum_of_nonneg hb₀ hb]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have h := hmajorant c _ ⟨delta * n, hn, rfl⟩ _ (mem_singleton _)
  simpa only [LinearEquiv.apply_symm_apply, liftC] using h

end Langlands.Covering.CentralCover
