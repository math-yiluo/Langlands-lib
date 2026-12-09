import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

/-! # The normalized cocycle on real singleton character blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape Set
open Langlands.Global.RankinSelbergGlobal

open private clearedComposition_of_values_on_open regularLocus_permuted openDense_den openDense_inter
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => realParameterSystem

set_option maxHeartbeats 4200000 in
/-- Length-additive normalized composition for irreducible admissible real
blocks, with unrestricted spectral exponents. -/
theorem realNormalizedCocycleAt_of_lengthAdditive {n : ℕ} {B : BlockShape n}
    {π : Blocks ℝ B} (hπ : ∀ l, (π l).IsIrreducibleAdmissible) (a : ℝˣ)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    NormalizedCocycleAt PS a σ τ π := by
  intro P Q R hP hQ hR
  obtain ⟨ds, U, hds, hU, hRU⟩ := hR
  have hR : IsNormalizedPresentation PS a (τ * σ) π R := ⟨ds, U, hds, hU, hRU⟩
  have hpar (l : Fin B.length) {xs ys : List RealBlock}
      (hx : IsRealLanglandsParameter (π l) xs) (hy : IsRealLanglandsParameter (π l) ys) : xs.Perm ys :=
    realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique (hπ l) hx hy
  let α := normalizingNumerator PS (τ * σ) ds
  have hα : ∃ t, α t ≠ 0 :=
    exists_normalizingNumerator_ne_zero (S := PS) (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity
      xs ys z h) (τ * σ) ds
  have hA : IsOpen {t | α t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable (τ * σ) ds).continuous continuous_const
  have hO := openDense_inter (openDense_inter (openDense_den P)
    (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)) (openDense_den R)
  let hadm := fun l => (hπ (σ⁻¹ l)).2
  refine clearedComposition_of_values_on_open P Q R hadm (hA.inter hO.1)
    (hO.2.inter_open_nonempty _ hA hα) ?_
  rintro t ⟨ht, ⟨hPt, hQt⟩, hRt⟩
  have hn : α t ≠ 0 := ht
  let T := P.compPermuted Q (fun l => (hπ (σ⁻¹ l)).2) hPt hQt
  have hT : IsNormalizedPresentation PS a (τ * σ) π T :=
    isNormalizedPresentation_compPermuted_of_lengthAdditive hlen hπ hpar
      (fun hx hy => realPairLFactor_perm hx hy) (fun hx hy z => realPairEpsilon_perm hx hy a _ _ z)
      ⟨U, hU⟩ hP hQ hPt hQt
  have hTval : IsNormalizedValue PS a (τ * σ) π t (T.value t) :=
    ⟨T, hT, mul_ne_zero hPt hQt, rfl⟩
  have hRval : IsNormalizedValue PS a (τ * σ) π t (R.value t) := ⟨R, hR, hRt, rfl⟩
  have hn' (es : Fin B.length → List realParameterSystem.Param) (hes : IsBlockParameters PS π es) :
      normalizingNumerator PS (τ * σ) es t ≠ 0 := by
    suffices he : normalizingNumerator PS (τ * σ) es t = α t from he ▸ hn
    change _ = normalizingNumerator PS (τ * σ) ds t
    unfold normalizingNumerator
    apply Finset.prod_congr rfl
    intro p _
    change (realPairLFactor (es p.1) ((es p.2).map RealLocalJacquet.dualBlock)).denominator
      (1 + t p.1 - t p.2) =
      (realPairLFactor (ds p.1) ((ds p.2).map RealLocalJacquet.dualBlock)).denominator (1 + t p.1 - t p.2)
    rw [realPairLFactor_perm (hpar p.1 (hes p.1) (hds p.1))
      ((hpar p.2 (hes p.2) (hds p.2)).map RealLocalJacquet.dualBlock)]
  have hval := normalizedValue_eq_of_normalizingNumerator_ne_zero hpar
    (fun hx hy => realPairLFactor_perm hx hy) (fun hx hy z => realPairEpsilon_perm hx hy a _ _ z)
    (realPairEpsilon_differentiable a) hn' hTval hRval
  refine ⟨hPt, hQt, hRt, ?_⟩
  exact congrArg Subtype.val
    ((P.compPermuted_value Q (fun l => (hπ (σ⁻¹ l)).2) hPt hQt t).symm.trans hval)

private def characterSystem : ParameterSystem ℝ :=
  { realParameterSystem with IsDiscrete := fun d => d.rank = 1 }

private theorem characterSystem_presentation : DiscreteSeriesNormalizedPresentationExistenceFor ℝ characterSystem := by
  intro a n B π hπ σ
  exact exists_realNormalizedPresentation realUnnormalizedPresentationExistence a (fun i => (hπ i).1) σ

private theorem characterSystem_lengthAdditive : LengthAdditiveDiscreteSeriesCocycleFor ℝ characterSystem := by
  intro a n B π hπ σ τ hlen P Q R hP hQ hR
  exact realNormalizedCocycleAt_of_lengthAdditive (fun i => (hπ i).1) a hlen P Q R hP hQ hR

private theorem characterSystem_adjacentInverse : DiscreteSeriesAdjacentInverseFor ℝ characterSystem := by
  intro a n B π hπ
  have hB : B = singletons n := eq_singletons_of_size_one fun i => by
    obtain ⟨t, x, hx, hr, _⟩ := (hπ i).2
    change x.rank = 1 at hr
    change IsRealLanglandsParameter (π i) [x] at hx
    exact hx.1.symm.trans (by simpa [realRank] using hr)
  subst B
  intro i j hij
  exact RealSingletonFourier.realSingletonNormalizedInverse a n π (fun i => (hπ i).1) i j hij.symm

/-- The normalized cocycle for real irreducible admissible singleton blocks. -/
def RealSingletonNormalizedCocycleStatement : Prop :=
  ∀ (a : ℝˣ) (n : ℕ) (π : Blocks ℝ (singletons n)),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ τ : Equiv.Perm (Fin n)), NormalizedCocycleAt (B := singletons n) PS a σ τ π

theorem realSingletonNormalizedCocycle : RealSingletonNormalizedCocycleStatement := by
  intro a n π hπ σ τ
  refine discreteSeriesNormalizedCocycle_of_adjacentInverse characterSystem_presentation
    characterSystem_lengthAdditive characterSystem_adjacentInverse a n (singletons n) π ?_ σ τ
  intro i
  refine ⟨hπ i, ?_⟩
  obtain ⟨d, hmem, _⟩ := exists_realCharacterData_of_block (π i) (hπ i)
  exact ⟨0, .character d, isRealLanglandsParameter_singleton_of_mem (π i) d hmem, rfl, rfl⟩

end Langlands.NormalizedIntertwining.Archimedean
