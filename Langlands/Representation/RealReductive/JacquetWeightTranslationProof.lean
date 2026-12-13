import Langlands.Representation.RealReductive.JacquetWeightTranslationStatement
import Langlands.Representation.RealReductive.JacquetWeightTransport
import Langlands.Representation.RealReductive.JacquetWeightFunctional
import Langlands.Representation.RealReductive.JacquetWeightDirection
import Langlands.Representation.RealReductive.JacquetWeightAligned
import Langlands.Representation.RealReductive.JacquetTranslationCompact

/-! # Translation of minimal quotient exponents to Jacquet weights -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra JacquetTranslation

universe u v w s

section

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [ConnectedSpace G]
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "K" => R.complexCartanSubalgebra 𝔱

set_option maxHeartbeats 1600000 in
private theorem translate (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (hint : R.IsAnalyticallyIntegral 𝔱 lam)
    (hΔ : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam))
    (X₀ : 𝔱) (hX : R.IsRegularElement 𝔱 X₀)
    (hreg : IsRealRegular K (-Complex.I • R.complexCartanOne X₀))
    (hdom : ∀ i : ReflectionRoot K, 0 < (i.root (-Complex.I • R.complexCartanOne X₀)).re →
      0 < (R.complexCartanForm lam i.coroot).re)
    (X : GKModule.{u,v,w} R) (hadm : X.IsAdmissible) (hfg : X.IsFinitelyGenerated)
    (hs : ∀ z : R.envelopingCenter, Langlands.Archimedean.envelopingAction X.lieAction z =
        algebraMap ℂ (Module.End ℂ X.Space) (R.compactCartanCentralCharacter ht hΔ lam z))
    (P : ParabolicPair R) (hP : P.IsMinimal)
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (f : Module.Dual ℂ X.Space) (hf : f ≠ 0) (hk : X.nilradicalPower P 1 ≤ f.ker)
    (a : P.splitPart) (ha : a ≠ 0) (c : ℂ)
    (hc : ∀ x, f (X.lieAction (splitElement P a) x) = c * f x) :
    let hK : IsSplitCartan K := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 ht.1
    let D := -Complex.I • R.complexCartanOne X₀
    ∃ T : 𝔱, (∃ α : 𝔱 →ₗ[ℝ] ℂ, R.IsRoot 𝔱 α ∧ (α T).im < 0) ∧
      c.re = P.rho a + (lam T).im ∧
      ∀ μ : 𝔱 →ₗ[ℝ] ℂ, R.IsAnalyticallyIntegral 𝔱 μ →
      ∀ (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ F.Space]
        (I : Type) [Fintype I] (b : Module.Basis I ℂ F.Space) (η : I → K →ₗ[ℂ] ℂ),
        (∀ i (x : K), F.lieAction x (b i) = η i x • b i) →
        (∃ i, η i = R.complexCartanForm μ ∧ ∀ j, (η j D).re ≤ (η i D).re) →
        (∀ j, highestWeightParameterCharacter hK (R.complexCartanForm lam + η j) =
          highestWeightParameterCharacter hK (R.complexCartanForm lam + R.complexCartanForm μ) →
          η j = R.complexCartanForm μ) →
        let M := X.translation F (R.compactCartanCentralCharacter ht hΔ (lam + μ)) hI
        ∃ g ∈ M.jacquetModule P, g ≠ 0 ∧ ∃ d : ℂ,
          d.re = P.rho a + ((lam + μ) T).im ∧
          ∀ x, g (M.lieAction (splitElement P a) x) = d * g x := by
  intro hK D
  have hchar (ν : 𝔱 →ₗ[ℝ] ℂ) : highestWeightParameterCharacter hK (R.complexCartanForm ν) =
      R.compactCartanCentralCharacter ht hΔ ν :=
    (R.cartanSliceParameterCharacter_eq_complex ht.1 ν).symm.trans
      (R.cartanSliceParameterCharacter_compact ht hΔ ν)
  have hscalar (z : R.envelopingCenter) (v : X.Space) : lift ℂ X.lieAction z.val v =
      R.compactCartanCentralCharacter ht hΔ lam z • v := by
    exact (LinearMap.congr_fun (hs z) v).trans (Module.algebraMap_end_apply _ _ _ _ _)
  obtain ⟨H, hH, B, A, x, Λ, q, hA, hn, hx, hnorm, hrho, heval, hχ, hq, hp, hν⟩ :=
    exists_parameter P X a c f hf hk hc _ hscalar
  obtain ⟨e, hm, hΛ, hτ, hbasis⟩ := exists_jacquet_identification.{s} hH hK Λ
    (R.complexCartanForm lam) (hχ.trans (hchar lam).symm)
  let j := e.ofSubalgebras H K hm
  let τ := j.toLinearEquiv.dualMap
  let Y := -(j.symm D)
  obtain ⟨hY, hΛdom⟩ := jacquet_opposite_chamber B e hm hreg (R.complexCartanForm lam) hdom
  have hΛ' : τ (R.complexCartanForm lam) = Λ := hΛ
  have hpos : ∀ i : ReflectionRoot H, (i.root Y).re < 0 → 0 ≤ (Λ i.coroot).re := by
    rw [← hΛ']; exact hΛdom
  obtain ⟨T, hT, hform⟩ := exists_direction P ht X₀ hX ha e (j x) (congrArg e hx)
  have hl : (Λ x).re = (lam T).im := by rw [← hΛ']; exact hform lam hint
  refine ⟨T, hT, ?_, ?_⟩
  · rw [← heval, LinearMap.add_apply, Complex.add_re, hrho, Complex.ofReal_re, hl, add_comm]
  intro μ hμ F _ I _ b η hb hmax hu
  let m := τ (R.complexCartanForm μ)
  have heq (ν : K →ₗ[ℂ] ℂ) : highestWeightParameterCharacter hH (Λ + τ ν) =
      highestWeightParameterCharacter hK (R.complexCartanForm lam + ν) := by
    rw [← hΛ', ← map_add]; exact hτ _
  have htarget : R.compactCartanCentralCharacter ht hΔ (lam + μ) =
      highestWeightParameterCharacter hH (Λ + m) := by
    have hadd : R.complexCartanForm (lam + μ) = R.complexCartanForm lam + R.complexCartanForm μ :=
      R.complexCartan_ext (fun y => by simp only [R.complexCartanForm_one, LinearMap.add_apply])
    exact (hchar _).symm.trans (hadd ▸ (heq (R.complexCartanForm μ)).symm)
  obtain ⟨b', hb'⟩ := hbasis F.Space F.lieAction I b η hb
  have hmin : ∃ i, τ (η i) = m ∧ ∀ k, (m Y).re ≤ (τ (η k) Y).re := by
    obtain ⟨i, hi, hmax⟩ := hmax
    have hi' : τ (η i) = m := congrArg τ hi
    refine ⟨i, hi', fun k => ?_⟩
    rw [← hi']
    change (η i (j (-(j.symm D)))).re ≤ (η k (j (-(j.symm D)))).re
    rw [map_neg, LieEquiv.apply_symm_apply, map_neg, map_neg, Complex.neg_re, Complex.neg_re]
    exact neg_le_neg (hmax k)
  have huniq : ∀ i, highestWeightParameterCharacter hH (Λ + τ (η i)) =
      highestWeightParameterCharacter hH (Λ + m) → τ (η i) = m := by
    intro i hi
    exact congrArg τ (hu i ((heq _).symm.trans (hi.trans (heq _))))
  have hsc : ∀ (z : R.envelopingCenter) (v : X.Space), lift ℂ X.lieAction z.val v =
      highestWeightParameterCharacter hH Λ z • v := by rw [hχ]; exact hscalar
  obtain ⟨g, hg, hne, hact⟩ := GKModule.exists_jacquetWeight_aligned hI P hP X hadm hfg F
    hH B hA hY hn x hnorm Λ m hpos hsc q hq hp hν b' (fun i => τ (η i)) hb' hmin huniq
  rw [htarget]
  refine ⟨g, hg, hne, (Λ + B.rho A + m) x, ?_, ?_⟩
  · have hm' : (m x).re = (μ T).im := hform μ hμ
    rw [LinearMap.add_apply, LinearMap.add_apply, Complex.add_re, Complex.add_re,
      hrho, Complex.ofReal_re, hl, hm', LinearMap.add_apply, Complex.add_im]
    ring
  · rw [← hx]; exact hact

end

/-- Regular translation of minimal quotient exponents, with the transpose Jacquet convention. -/
theorem jacquetWeightTranslation : JacquetWeightTranslationStatement.{u,v,w,s} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ hI 𝔱 ht lam hreg hint hΔ X hadm hfg hs P hP hfd
    f hf hk η hη a _ ha
  obtain ⟨X₀, hX, hch⟩ := show R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam) from hΔ
  obtain ⟨T, hT, heval, hshift⟩ := translate.{u,v,w,s} hI ht lam hint hΔ X₀ hX
    (compact_regular R ht X₀ hX) (compact_dominance R ht lam hreg hint X₀ hX hch)
    X hadm hfg hs P hP f hf hk a ha (η a) (hη a)
  refine ⟨T, hT, heval, ?_⟩
  intro μ _ hμ F _ hirr hhw
  obtain ⟨b, ω, hb, hmax, hu⟩ := compact_weights R ht lam hreg hint X₀ hX hch μ F hirr hhw
  exact hshift μ hμ F _ b ω hb hmax hu

end Langlands.RealReductive
