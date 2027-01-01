import Langlands.Endoscopy.Cover.Levi.OrbitReduction
import Langlands.Endoscopy.Cover.Levi.ReductionParameter

/-! # Tits factors and Weil cochains on the roots of a twisted Levi -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor

universe u v r w

set_option maxHeartbeats 1000000 in
/-- Factorization on the actual Weyl orbits, with separate comparison elements
for the complementary roots and for the full system. -/
def LeviRootFactorsStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G) (hm : IsTwistedLevi m)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (a : M ⟶ T.toGrp), IsLeviAbelianization a →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hg : IsMaximalTorus (j ≫ m))
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hm.levi.isAffineHom
    letI := hm.ambient.isAffineHom
    ∀ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K m j),
    let A := CoverDatum.ofRoots hm.levi hj hs
    let C := CoverDatum.ofRootSet hs hC
    let D := CoverDatum.ofRoots hm.ambient hg hs
    let f := torusLatticeHom F K (leviTorusMap j a)
    ∀ (e : (↥(rootFinset K j) ⊕ ↥(leviComplement K m j)) ≃ ↥(rootFinset K (j ≫ m)))
      (Q : CoverDatum F K T ↥(leviOrbitSet K m hj)) (π : AdmissibleSet.Reduction
        C.toAdmissibleSet Q.toAdmissibleSet), A.IsPartition C D e → IsLeviOrbitReduction m hj a C Q π →
    ∀ (I : Type v) (J : Type r) [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
      (b : P.Base) (g : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ m) R →
    IsLeviCompatibleBase P R b g → ∀ (p : A.Gauge) (d : D.Gauge),
    IsBaseGauge A P b p → IsBaseGauge D R g d →
    let compatible := fun p c d => A.IsGaugePartition C D e p (π.pullGauge c) d
    (∃! c : Q.Gauge, compatible p c d) ∧
    ∀ c, compatible p c d →
      (∀ (U : A.TitsSystem) (V : D.TitsSystem) (B : Q.TitsSystem),
        V.cocycle d = U.cocycle p * adjointCocycle f (B.cocycle c)) ∧
      (∀ p' c' d', compatible p' c' d' → ∀ σ,
        D.gaugeChange d d' σ = A.gaugeChange p p' σ * analyticPull f (Q.gaugeChange c c' σ)) ∧
      ∀ α β, A.IsChi α → A.IsContinuous α → Q.IsChi β → Q.IsContinuous β →
      ∃ χ : splitCharacters F K S → Kˣ → ℂˣ,
        χ ∘ A.label = α ∧ χ ∘ C.label = π.inflate β ∧ (∀ x, x ∉ rootFinset K (j ≫ m) → χ x = 1) ∧
        D.IsChi (χ ∘ D.label) ∧ D.IsContinuous (χ ∘ D.label) ∧
        ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
          (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q → ∀ art : Subgroup W → W → Kˣ,
          C.IsArtinFamily q art → Q.IsArtinFamily q art → D.IsArtinFamily q art →
          IsStabilizerNorm q art → ∀ (H : Q.WeilChoice q) (Z : C.WeilChoice q),
          let t := fun w => analyticPull f (H.chiParameter art c β w)
          (∃ z : AnalyticDual (torusAction F K S), ∀ w,
            t w = z * Z.chiParameter art (π.pullGauge c) (χ ∘ C.label) w * (q w • z⁻¹)) ∧
          ∀ (U : A.WeilChoice q) (V : D.WeilChoice q),
          ∃ y : AnalyticDual (torusAction F K S), ∀ w,
            U.chiParameter art p α w * t w = y * V.chiParameter art d (χ ∘ D.label) w * (q w • y⁻¹)

end Langlands.Endoscopy.Cover
