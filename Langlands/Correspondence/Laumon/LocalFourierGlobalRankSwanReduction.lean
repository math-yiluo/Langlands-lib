import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierRankSwanReduction
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.FourierLocalRankReduction
import Langlands.Correspondence.Laumon.CurvePerverseLissity
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.LisseMonodromyRankProof
import Langlands.Correspondence.Laumon.InfinityMonodromyRankProof
import Langlands.Correspondence.Laumon.OriginLisseSwan

/-!
# The rank and Swan conductor of `FTψ(j_!F)` at `∞'` from the conductor formulas

Let `F` be a lisse sheaf on `𝔾_m`, tame at `∞`, and `M = FTψ(j_!F[1])[-1]`. This module proves
that the local monodromy of `𝓗⁰M` at `∞'` has rank `r(F) + s₀(F)` and Swan conductor `s₀(F)`
(Laumon 1987, (2.5.5), p. 168). It deduces `LocalFourierZeroInfinityGlobalRankSwanStatement`
from `FourierZeroExtensionRanksStatement` and `FourierLocalRankStatement`. The theorem
`originLisseSwan` (module `OriginLisseSwan`) identifies the Swan conductor of `F` at the origin
with the Swan conductor of its local monodromy on the punctured henselian trait.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- The rank formula of Corollaire (2.3.1.3)(i) and the inverse conductor formulas (i)' and
(iii)' of Proposition (2.3.1.1) imply `LocalFourierZeroInfinityGlobalRankSwanStatement`. -/
def LocalFourierZeroInfinityGlobalRankSwanReductionStatement : Prop :=
  FourierZeroExtensionRanksStatement.{u} → FourierLocalRankStatement.{u} →
    LocalFourierZeroInfinityGlobalRankSwanStatement.{u}

section Lemmas

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The local monodromy at `∞` of `𝓗ⁿ(K[-1])` is that of `𝓗ᵐK` for `-1 + n = m`. -/
theorem nonempty_infinityMonodromy_shift_neg_one_iso
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n m : ℤ) (h : -1 + n = m) :
    Nonempty (infinityMonodromy k ℓ ((shiftFunctor _ (-1 : ℤ)).obj K) n ≅
      infinityMonodromy k ℓ K m) := by
  rw [infinityMonodromy_eq_of_isAdicLisseSheaf k ℓ _ n (infinityEndLisse k ℓ _ n),
    infinityMonodromy_eq_of_isAdicLisseSheaf k ℓ K m (infinityEndLisse k ℓ K m)]
  exact ⟨(FiniteRepresentation.restrictFunctor (completionRestriction k)).mapIso
    ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso
      (ObjectProperty.isoMk _ ((puncturedEndToLine k .infinity)^*ᵃ[ℓ].mapIso
        (curveCohomologySheafShiftIso ℓ (fourierLine k).left K (-1) n m h))))⟩

/-- If the cohomology sheaves of `K[-1]` vanish on `𝔾_m` outside degree `0`, then only degree `-1`
of `K` contributes at `∞`. -/
theorem finrank_infinityMonodromy_eq_zero_of_shift
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj K) i)))
    (n : ℤ) (hn : n ≠ -1) :
    Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0 := by
  rw [infinityMonodromyRank k ℓ K n]
  have hz : IsZero (((gmOpen k).ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierLine k).left K n)) :=
    (hZ (n + 1) (by omega)).of_iso (((gmOpen k).ι)^*ᵃ[ℓ].mapIso
      (curveCohomologySheafShiftIso ℓ (fourierLine k).left K (-1) (n + 1) n (by omega))).symm
  have h0 : IsZero (genericStalk ℓ (fourierLine k).left
      (curveCohomologySheaf ℓ (fourierLine k).left K n)) :=
    @isZero_genericStalk_of_isZero_restrict _ _ _ _ _ (gmOpen k) (gmOpen_nonempty_points k) hz
  have := ModuleCat.subsingleton_of_isZero h0
  exact Module.finrank_zero_of_subsingleton

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- If the cohomology sheaves of `K[-1]` are lisse on `𝔾_m`, so are those of `K`. -/
theorem isAdicLisseSheaf_of_shift_neg_one
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hL : ∀ i : ℤ, ProEtale.IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left ((shiftFunctor _ (-1 : ℤ)).obj K) i)))
    (i : ℤ) :
    ProEtale.IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left K i)) :=
  (hL (i + 1)).of_iso (((gmOpen k).ι)^*ᵃ[ℓ].mapIso
    (curveCohomologySheafShiftIso ℓ (fourierLine k).left K (-1) (i + 1) i (by omega)))

/-- For a complex `K` with perverse Weil realization whose cohomology sheaves are lisse on
`𝔾_m`, the sum `Σ deg(x) a_x(K)` over the closed points of `A` is the total conductor at the
origin. -/
theorem conductorSum_eq_totalConductor_origin
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hKp : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (hL : ∀ i : ℤ, ProEtale.IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left K i)))
    (z₀ : (fourierLine k).left.finitePoints) (hz₀ : z₀.1 = fourierPoint k 0) :
    conductorSum K = totalConductor k ℓ (fourierLine k) K z₀ := by
  obtain ⟨-, hdeg, hout, -⟩ := fourierLineFinitePoints k
  unfold conductorSum
  rw [finsum_eq_single _ z₀ fun x hx => ?_]
  · rw [hz₀, hdeg, Nat.cast_one, one_mul]
  · have hx' : x.1 ∈ gmOpen k := by
      by_contra h
      exact hx (Subtype.ext ((hout x.1 h).trans hz₀.symm))
    have hlis : IsLisseAtPoint ℓ (fourierLine k).left K x.1 := by
      unfold IsLisseAtPoint
      exact ⟨gmOpen k, hx', hL⟩
    rw [((curvePerverseLissity k ℓ (fourierLine k) K hKp x).2.2.2.2).1 hlis, mul_zero]

/-- The generic rank of `j_!F[1]` is `-r(F)`. -/
theorem genericRank_zeroExtendedShift (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    (genericRank ℓ (fourierLine k).left (zeroExtendedShift k ℓ F) : ℝ) =
      -(lisseRank ℓ (gmOpen k) F : ℝ) := by
  unfold zeroExtendedShift
  rw [genericRank_shift, (@zeroExtensionLocalTerms k _ _ ℓ _ _ (fourierLine k) _ _ _ _ _ (gmOpen k)
      (gmOpen_nonempty_points k) F).1]
  simp [Int.negOnePow_one]
  rfl

/-- The stalk rank of `j_!F[1]` at the origin is `0`. -/
theorem stalkRank_zeroExtendedShift_origin (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (z : (fourierLine k).left.finitePoints) (hz : z.1 = fourierPoint k 0) :
    stalkRank k ℓ (fourierLine k) (zeroExtendedShift k ℓ F) z = 0 := by
  have hz' : z.1 ∉ gmOpen k := by
    rw [hz]
    exact fourierPoint_zero_notMem_gmOpen k
  unfold zeroExtendedShift
  rw [stalkRank_shift,
    ((@zeroExtensionLocalTerms k _ _ ℓ _ _ (fourierLine k) _ _ _ _ _ (gmOpen k)
      (gmOpen_nonempty_points k) F).2.2.1 z hz').1, mul_zero]

variable {k ℓ}

/-- **The slope computation.** Let `K'` be a complex on `A` of which only degree `-1` contributes
at `∞`, `N' = (𝓗⁻¹K')_{η_∞}`, and `r, s₀, a` real numbers with `r(K') = -(r + s₀)`, `a ≤ -r`,
`-r = a - r_{]1,∞[}(K') + s_{]1,∞[}(K')` and `0 = -r - r_{[0,1[}(K') + s_{[0,1[}(K')`. Then
`N'` has rank `r + s₀` and Swan conductor `s₀`. Indeed, writing `d_μ` for the dimension of the
slope-`μ` part of `N'`, the slopes `> 1` give
`r_{]1,∞[}(K') - s_{]1,∞[}(K') = Σ_{μ>1} (μ-1) d_μ ≥ 0`. By the third hypothesis this sum is
`a + r ≤ 0`, so it vanishes. -/
theorem rank_swan_of_slope_conductors
    (K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK' : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K' n) = 0)
    (r s₀ a : ℝ) (hgen : (genericRank ℓ (fourierLine k).left K' : ℝ) = -(r + s₀))
    (ha : a ≤ -r)
    (hi : -r = a - infinitySlopeRank k ℓ K' (Set.Ioi 1) + infinitySlopeSwan k ℓ K' (Set.Ioi 1))
    (hiii : (0 : ℝ) = -r - infinitySlopeRank k ℓ K' (Set.Ico 0 1) +
      infinitySlopeSwan k ℓ K' (Set.Ico 0 1)) :
    (Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K' (-1)) : ℝ) = r + s₀ ∧
      ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K' (-1)) = s₀ := by
  rw [infinitySlopeRank_eq_neg_slopeDim K' hK', infinitySlopeSwan_eq_neg_slopeDim K' hK'] at hi hiii
  rw [finsum_mem_Ico_eq_Iio fun μ hμ => slopeDim_of_neg K' hμ,
    finsum_mem_Ico_eq_Iio (g := fun μ => μ * slopeDim K' μ)
      fun μ hμ => by rw [slopeDim_of_neg K' hμ, mul_zero]] at hiii
  have hg := genericRank_eq_neg_slopeDim infinityMonodromyRank K' hK'
  have hdim : (Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K' (-1)) : ℝ) =
      (∑ᶠ μ ∈ Set.Iio (1 : ℝ), slopeDim K' μ) + slopeDim K' 1 +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), slopeDim K' μ :=
    finrank_eq_Iio_add_one_add_Ioi _ (laurentSeries_residue_natCast_ne_zero k ℓ)
      (isEmbedding_galoisId k) (le_range_galoisId k _) _
      (isLadicContinuous_infinityMonodromy k ℓ K' (-1))
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K' (-1))
  have hsw : ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K' (-1)) =
      (∑ᶠ μ ∈ Set.Iio (1 : ℝ), μ * slopeDim K' μ) + slopeDim K' 1 +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K' μ :=
    ladicSwan_eq_Iio_add_one_add_Ioi _ (laurentSeries_residue_natCast_ne_zero k ℓ)
      (isEmbedding_galoisId k) (le_range_galoisId k _) _
      (isLadicContinuous_infinityMonodromy k ℓ K' (-1))
      (isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K' (-1))
  have hfin : (Function.support fun μ : ℝ => slopeDim K' μ).Finite :=
    (finite_support_slopeDim K' (-1)).subset fun μ hμ h => hμ (by simp only [slopeDim, h,
      Nat.cast_zero])
  have hfin' : (Function.support fun μ : ℝ => (μ - 1) * slopeDim K' μ).Finite :=
    hfin.subset (Function.support_mul_subset_right _ _)
  have hsplit : ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * slopeDim K' μ =
      (∑ᶠ μ ∈ Set.Ioi (1 : ℝ), slopeDim K' μ) +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), (μ - 1) * slopeDim K' μ := by
    rw [← finsum_mem_add_distrib' (hfin.inter_of_right _) (hfin'.inter_of_right _)]
    exact finsum_mem_congr rfl fun μ _ => by ring
  have hnn : 0 ≤ ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), (μ - 1) * slopeDim K' μ :=
    finsum_nonneg fun μ => finsum_nonneg fun hμ =>
      mul_nonneg (by linarith [Set.mem_Ioi.1 hμ]) (Nat.cast_nonneg _)
  constructor <;> linarith

end Lemmas

/-- Fix `F` lisse on `𝔾_m`, tame at `∞`, with `F|η₀ ≅ V`; write `K = j_!F[1]`, `K' = FTψ(K)`
and `M = K'[-1]`. By Corollaire (2.3.1.3)(i) (`FourierZeroExtensionRanksStatement`), `M` is lisse
on `𝔾_m'` in degree `0` with `r(M) = r(F) + s₀(F)` and `r_0'(M) = s₀(F)`. The inverse formulas
(i)' and (iii)' (`FourierLocalRankStatement`) for `K`, with `r(K) = -r(F)` and `r_0(K) = 0`
(`zeroExtensionLocalTerms`), and the bound `a_0'(K') ≤ r(K') - r_0'(K') = -r(F)` of Lemme
(2.2.1.1) (`curvePerverseLissity`) give the rank and the Swan conductor of `(𝓗⁻¹K')_{η_∞'}`,
which is `(𝓗⁰M)_{η_∞'}`. `lisseMonodromyRank` and `originLisseSwan` identify `r(F)`
and `s₀(F)` with the rank and the Swan conductor of `V`. -/
theorem localFourierZeroInfinityGlobalRankSwanReduction :
    LocalFourierZeroInfinityGlobalRankSwanReductionStatement.{u} := by
  intro hFZER hFLR k _ _ ℓ _ _ ψ hψ F V hTame hFV
  dsimp only [zeroExtensionTransform]
  obtain ⟨⟨hLis, hZero⟩, hgenM, hstM⟩ := (hFZER k ℓ ψ hψ F).2.1 hTame
  obtain ⟨h0, -, -, -⟩ := fourierLineFinitePoints k
  let z₀ : (fourierLine k).left.finitePoints := ⟨fourierPoint k 0, h0⟩
  have hKp := isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse F
  have hK'p := isCurvePerverse_fourier_zeroExtendedShift k ℓ zeroExtensionPerverse ψ hψ F
  have hK' := finrank_infinityMonodromy_eq_zero_of_shift k ℓ _ hZero
  have hcs := conductorSum_eq_totalConductor_origin k ℓ _ hK'p
    (isAdicLisseSheaf_of_shift_neg_one k ℓ _ hLis) z₀ rfl
  have hCPL := (curvePerverseLissity k ℓ (fourierLine k) _ hK'p z₀).1
  push_cast at hCPL
  have hgenShift := genericRank_shift_neg_one k ℓ
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))
  have hstShift := stalkRank_shift_neg_one k ℓ
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) z₀
  have hst := hstM z₀ rfl
  obtain ⟨-, -, -, -, hi, -, hiii⟩ := hFLR k ℓ ψ hψ _ hKp
  have hi' : (genericRank ℓ (fourierLine k).left (zeroExtendedShift k ℓ F) : ℝ) =
      conductorSum ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) -
        infinitySlopeRank k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
          (zeroExtendedShift k ℓ F)) (Set.Ioi 1) +
        infinitySlopeSwan k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
          (zeroExtendedShift k ℓ F)) (Set.Ioi 1) := hi
  have hiii' := hiii z₀ rfl
  rw [hcs, genericRank_zeroExtendedShift k ℓ F] at hi'
  rw [stalkRank_zeroExtendedShift_origin k ℓ F z₀ rfl, genericRank_zeroExtendedShift k ℓ F,
    Int.cast_zero] at hiii'
  obtain ⟨hdim, hsw⟩ := rank_swan_of_slope_conductors _ hK' (lisseRank ℓ (gmOpen k) F)
    (lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0))
    (totalConductor k ℓ (fourierLine k)
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) z₀)
    (by linarith) (by linarith) hi' hiii'
  obtain ⟨eN⟩ := nonempty_infinityMonodromy_shift_neg_one_iso k ℓ
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) 0 (-1)
    (by norm_num)
  obtain ⟨e⟩ := hFV
  let eA := (fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso e
  have hrank : (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).rank =
      lisseRank ℓ (gmOpen k) F :=
    (FiniteRepresentation.rank_eq_of_equiv (FiniteRepresentation.equivOfIso eA)).symm.trans
      (lisseMonodromyRank ℓ (gmOpen k) (endField k) (endGenericClosure k)
        (puncturedEndToGm k .zero) F)
  have hswan : ladicSwan (MonoidHom.id _)
      ((fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V).restrict
        (completionRestriction k)) =
      lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) :=
    (ladicSwan_congr _ ((FiniteRepresentation.restrictFunctor
      (completionRestriction k)).mapIso eA)).symm.trans (originLisseSwan k ℓ F).symm
  refine ⟨?_, ?_⟩
  · rw [FiniteRepresentation.rank_eq_of_equiv (FiniteRepresentation.equivOfIso eN), hrank, hswan]
    exact hdim
  · rw [ladicSwan_congr _ eN, hswan]
    exact hsw

end Langlands.Henniart.Laumon
