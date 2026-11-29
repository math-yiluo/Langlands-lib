import Langlands.Global.AdelicEisensteinFamilyCompactChange
import Langlands.Global.AdelicSquareIntegrableHeightConjugateCompact
import Langlands.Global.AdelicSquareIntegrableCompactChange
import Langlands.Global.AdelicWavePacketCompactCutoffs

/-! # Changes of Iwasawa compact with square-integrable inducing cutoffs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  WavePacketCompactChange RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Points" => AdelicGroupPoints F G

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The finite height change after archimedean conjugation can be realized by
cutoffs that remain square-integrable inducing forms. -/
def SquareIntegrableCompactTwistComparisonStatement : Prop :=
  ∀ (I : Idx) (K L : Subgroup Points)
    (hK : IsIwasawaCompact (fam.p I) K) (hL : IsIwasawaCompact (fam.p I) L),
    IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
    ∀ (b : InfiniteAdelicGroupPoints F G),
      (K.comap (ofInfinite F G).toMonoidHom).map (MulAut.conj b).toMonoidHom =
        L.comap (ofInfinite F G).toMonoidHom →
      ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
        (hsmooth : SmoothOfRelativeDimension d G.X.hom)
        (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : Points → ℂ),
        IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
          (fam.p I) (fam.iU I) (fam.l I) φ →
        ∃ (k : ℕ) (v : Fin k → Points → ℂ)
          (ell : Fin k → ComplexCharacterParameter F (fam.P I) →ₗ[ℂ] ℂ),
          (∀ i, IsSquareIntegrableInducedForm L hL.isCompact rho hsmooth hcalc
            (fam.p I) (fam.iU I) (fam.l I) (v i)) ∧
          ∀ (lam : ComplexCharacterParameter F (fam.P I)) (g : Points),
            hK.parameterTwist φ lam (g * ofInfinite F G b) =
              ∑ i, Complex.exp (ell i lam) * hL.parameterTwist (v i) lam g

set_option maxHeartbeats 2400000 in
theorem squareIntegrableCompactTwistComparison : fam.SquareIntegrableCompactTwistComparisonStatement := by
  classical
  intro I K L hK hL hKmax hLmax b hinf N d rho hsmooth hcalc φ hφ
  let t := ofInfinite F G b
  let C := K.map (MulAut.conj t).toMonoidHom
  have hC : IsIwasawaCompact (fam.p I) C := by
    simpa only [C, inv_inv] using hK.conjInv t⁻¹
  have hCmax : IsMaximalCompactSubgroup F G C := hKmax.map_conj t
  have hCL : C.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom := by
    change (K.map (MulAut.conj (ofInfinite F G b)).toMonoidHom).map (infinite F G).toMonoidHom = _
    rw [map_infinite_map_conj_ofInfinite, ← hKmax.comap_ofInfinite_eq_map_infinite, hinf,
      hLmax.comap_ofInfinite_eq_map_infinite]
  have hφC := fam.isSquareIntegrableInducedForm_infiniteRightTranslate I rho hsmooth hcalc
    hK b hC.isCompact hφ
  have hφL := fam.isSquareIntegrableInducedForm_of_compact_change I rho hsmooth hcalc
    hC hL.isCompact hCmax hLmax hCL hφC
  obtain ⟨k, u, hu, hcover, hAuto⟩ := exists_cutoff_family (iU := fam.iU I) (l := fam.l I)
    hK hL b hKmax hLmax hinf rho hsmooth hcalc
  let Δ := heightDifference hK hL t
  let v (i : Fin k) := cutoff hK hL t (u i) φ
  refine ⟨k, v, fun i => complexParameterPairingAt (u i), ?_, ?_⟩
  · intro i
    have hΔ (x : AdelicGroupPoints F (fam.P I)) (g : Points) :
        Δ (map F (fam.P I) G (fam.p I) x * g) = Δ g := by
      simp only [Δ, heightDifference, mul_assoc, hK.height_map_mul, hL.height_map_mul]
      abel
    have hcov : IsSplitComponentEquivariant (fam.p I) (fam.l I) (v i) := by
      intro a ha g
      simp only [v, cutoff, ← show Δ = heightDifference hK hL t from rfl,
        hΔ, mul_assoc, hφ.2.1 a ha]
      split <;> simp_all
    refine ⟨hAuto hφ.1 i, hcov, ?_⟩
    let Z := L × CanonicalQuotient F (fam.M I)
    let mP (z : Z) := map F (fam.M I) (fam.P I) (fam.l I) z.2.out
    let atPoint (z : Z) := map F (fam.P I) G (fam.p I) (mP z) * z.1.val
    let W (z : Z) := ‖parameterPower F (fam.P I) (-modulusParameter F (fam.P I)) (mP z)‖ *
      ‖φ (atPoint z * t)‖ ^ 2
    let S : Set Z := {z | Δ z.1.val = u i}
    have hΔc : Continuous Δ := by
      exact (hK.continuous_height.comp (continuous_id.mul continuous_const)).sub hL.continuous_height
    have hS : MeasurableSet S :=
      (isClosed_singleton.preimage hΔc).measurableSet.preimage
        (measurable_subtype_coe.comp measurable_fst)
    have hW : Integrable W ((compactHaarProbability F G L hL.isCompact).prod
        (canonicalMeasure F (fam.M I))) := hφL.2.2
    refine (hW.indicator hS).congr (Filter.Eventually.of_forall fun z => ?_)
    change S.indicator W z =
      ‖parameterPower F (fam.P I) (-modulusParameter F (fam.P I)) (mP z)‖ *
        ‖v i (atPoint z)‖ ^ 2
    have hPoint : Δ (atPoint z) = Δ z.1.val := hΔ _ _
    by_cases hz : Δ z.1.val = u i
    · simp [S, W, v, cutoff, ← show Δ = heightDifference hK hL t from rfl, hPoint, hz]
    · simp [S, W, v, cutoff, ← show Δ = heightDifference hK hL t from rfl, hPoint, hz]
  · intro lam g
    exact parameterTwist_cutoff hK hL hu hcover φ lam g

end Langlands.Global.StandardParabolicFamily
