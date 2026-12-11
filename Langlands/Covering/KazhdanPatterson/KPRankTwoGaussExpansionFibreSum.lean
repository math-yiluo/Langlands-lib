import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionModuli

/-! # The sum over a fibre of the Gauss sum terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit divisorPlaces)
open KPRankTwoGaussPrime (gaussProd)
open KPRankTwoGaussSummability (modulusDivisor modulusDivisor_apply)
open HeckeDivisor (principalDivisor principalDivisor_mul principalDivisor_inv)
open Langlands.Global.DivisorEulerProduct (coefficient)
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

section Coefficient

variable {ι : Type*}

/-- The coefficient of a divisor is the finite product of the local coefficients when these are
`1` in degree zero outside the exceptional set. -/
theorem coefficient_eq_finprod (S₀ : Finset ι) (h : ι → ℤ → ℂ) (hzero : ∀ i ∉ S₀, h i 0 = 1)
    (d : ι →₀ ℤ) : coefficient S₀ h d = ∏ᶠ i, h i (d i) := by
  classical
  unfold coefficient
  refine (finprod_eq_prod_of_mulSupport_subset (fun i => h i (d i)) ?_).symm
  intro i hi
  by_contra hiT
  rw [Finset.mem_coe, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hiT
  exact hi (by simp only; rw [hiT.2, hzero i hiT.1])

theorem finite_mulSupport_of_zero (S₀ : Finset ι) (h : ι → ℤ → ℂ) (hzero : ∀ i ∉ S₀, h i 0 = 1)
    (d : ι →₀ ℤ) : (mulSupport fun i => h i (d i)).Finite := by
  classical
  refine (S₀ ∪ d.support).finite_toSet.subset fun i hi => ?_
  by_contra hiT
  rw [Finset.mem_coe, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hiT
  exact hi (by simp only; rw [hiT.2, hzero i hiT.1])

end Coefficient

section Scaling

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  {S : Finset (FinitePlace K)} (P : SectionData D S)
  (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers) (t : Fin 2 → Kˣ)
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))

include hy in
/-- **Scaling of the coefficients.** Right translation by a rational point of the inducing torus
does not change the archimedean weight times the product of the pieces in the degrees of a
divisor. -/
theorem infWeight_mul_finprod_mul [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (hω : letI := D.adelicTopology; Continuous P.ωStar)
    (hω' : ∀ (t : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus D S),
      (h : D.cocycle.Extension) = σ (diagonalMatrixUnits K t) → P.ωStar h = 1)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    {q : Fin 2 → Kˣ} (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S)
    (γ : Fin 2 → Kˣ) (S₀ : Finset (FinitePlace K))
    (hzero : ∀ v ∉ S₀, localPiece D P ψ μ y t γ v 0 = 1) (d : FinitePlace K →₀ ℤ) :
    infWeight D P y (γ * q) * ∏ᶠ v, localPiece D P ψ μ y t (γ * q) v (d v) =
      infWeight D P y γ * ∏ᶠ v, localPiece D P ψ μ y t γ v (d v) := by
  obtain ⟨hfin, hprod⟩ := finprod_scaleFactor D P y hy hω hω' hσ hq γ
  have hfinl : (mulSupport fun v : FinitePlace K => scaleFactor D P y γ q (.inl v)).Finite :=
    hfin.preimage Sum.inl_injective.injOn
  have hhfin := finite_mulSupport_of_zero S₀ (localPiece D P ψ μ y t γ) hzero d
  rw [infWeight_mul D P y hy hq γ,
    finprod_congr fun v => localPiece_mul D P ψ μ y t hy hq γ v (d v),
    finprod_mul_distrib hfinl hhfin]
  have h1 : (∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
      ∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w) = 1 := by
    rw [← finprod_eq_prod_of_fintype (fun w : InfinitePlace K => scaleFactor D P y γ q (.inr w)),
      ← finprod_sum_type _ hfin, hprod]
  calc (∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w)) * infWeight D P y γ *
        ((∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
          ∏ᶠ v, localPiece D P ψ μ y t γ v (d v))
      = ((∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
          ∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w)) *
          (infWeight D P y γ * ∏ᶠ v, localPiece D P ψ μ y t γ v (d v)) := by ring
    _ = _ := by rw [h1, one_mul]

end Scaling

section Fibre

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

/-- The class of the translate of the selected modulus of a class. -/
def fibreMap (C : KPGaussModulusClass K S n) : (Fin 2 → Kˣ) ⧸ rationalTorus (D₀) S σ₀ :=
  QuotientGroup.mk (translate t C.out.val)

/-- The constant `κ = ∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v) · W⁻¹` of the expansion. -/
def expansionConstant (e : FinitePlace K → ℤ) (W : ℂˣ) : ℂ :=
  ((∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-e v) * vol μ v 0 : ℝ) : ℂ) * (W : ℂ)⁻¹

include hcoeff hTor in
/-- **The support of the coefficients.** A divisor with a nonzero coefficient for the translate
of a modulus is the divisor of the selected modulus of a class in the same fibre. -/
theorem exists_fibre_of_coefficient_ne_zero
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (hS : IsPrincipalIdealRing R[K, S]) (C : KPGaussModulusClass K S n)
    (S₀ : Finset (FinitePlace K))
    (hzero : ∀ v ∉ S₀, localPiece (D₀) P ψ μ y t (translate t C.out.val) v 0 = 1)
    (d : FinitePlace K →₀ ℤ)
    (hd : coefficient S₀ (localPiece (D₀) P ψ μ y t (translate t C.out.val)) d ≠ 0) :
    ∃ C' : KPGaussModulusClass K S n,
      fibreMap hζ hc ρ hJ s hs hcoeff hTor t C' = fibreMap hζ hc ρ hJ s hs hcoeff hTor t C ∧
        modulusDivisor C'.out = d := by
  classical
  set c₀ := C.out
  set γ₀ := translate t c₀.val
  set h := localPiece (D₀) P ψ μ y t γ₀
  obtain ⟨a, -, hfin, -⟩ := gElt_translate hζ hc ρ hJ s hs hcoeff hTor P y hy hs' t c₀.val
  have hne : ∀ v, h v (d v) ≠ 0 := by
    intro v
    by_cases hv : v ∈ S₀ ∪ d.support
    · unfold coefficient at hd
      exact Finset.prod_ne_zero_iff.mp hd v hv
    · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hv
      rw [hv.2, hzero v hv.1]
      exact one_ne_zero
  have hdS : ∀ v ∈ S, d v = 0 := by
    intro v hv
    by_contra hdv
    apply hne v
    show localPiece (D₀) P ψ μ y t γ₀ v (d v) = 0
    unfold localPiece
    rw [ite_eq_left hv, ite_eq_right hdv]
  have hdn : ∀ v ∉ S, 0 ≤ d v ∧ (n : ℤ) ∣ d v - principalDivisor c₀.val v := by
    intro v hv
    have hnv : (n : KTheory.placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
    have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
    have hg : projection _ (gElt (D₀) P y t γ₀ v) = diagonalMatrixUnits _
        ![(mapPlaceUnit (.inl v) c₀.val)⁻¹, mapPlaceUnit (.inl v) c₀.val] := by
      rw [hfin v]
      exact projection_inl_mul_diagLift_inv _ hnv hA _ _
    have ha : ∀ i, FML.ord (KTheory.placeCompletion K (.inl v))
        ((![(mapPlaceUnit (.inl v) c₀.val)⁻¹, mapPlaceUnit (.inl v) c₀.val] i :
          (KTheory.placeCompletion K (.inl v))ˣ) : KTheory.placeCompletion K (.inl v)) =
          ((![-principalDivisor c₀.val v, principalDivisor c₀.val v] i : ℤ) : WithTop ℤ) := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · show FML.ord _ (((mapPlaceUnit (.inl v) c₀.val)⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
          KTheory.placeCompletion K (.inl v)) = ((-principalDivisor c₀.val v : ℤ) : WithTop ℤ)
        rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv, ord_mapPlaceUnit]
        rfl
      · exact ord_mapPlaceUnit v c₀.val
    obtain ⟨h0, h1, -⟩ := dvd_of_localPiece_ne_zero hζ hc ρ hJ s hs hcoeff P ψ μ y t γ₀ hv hg ha
      (hne v)
    refine ⟨h0, ?_⟩
    have h1' : (n : ℤ) ∣ -principalDivisor c₀.val v + d v := h1
    rwa [neg_add_eq_sub] at h1'
  set m : FinitePlace K →₀ ℤ :=
    Finsupp.mapRange (fun z : ℤ => z / (n : ℤ)) (by simp) (d - principalDivisor c₀.val) with hm
  obtain ⟨b, hb⟩ := exists_principalDivisor_eq hS m
  have hpd : ∀ w ∉ S, principalDivisor (c₀.val * b ^ n) w = d w := by
    intro w hw
    rw [principalDivisor_mul, SIntegerPowerDecomposition.principalDivisor_pow, Finsupp.add_apply,
      Finsupp.smul_apply, hb w hw, hm, Finsupp.mapRange_apply, Finsupp.coe_sub, Pi.sub_apply,
      nsmul_eq_mul, Int.mul_ediv_cancel' (hdn w hw).2]
    ring
  have hint : ((c₀.val * b ^ n : Kˣ) : K) ∈ R[K, S] := fun w hw => by
    rw [KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor, hpd w hw,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    linarith [(hdn w hw).1]
  set c'' : KPGaussModulus K S n := ⟨c₀.val * b ^ n, hint,
    mul_mem c₀.property.2 (KPRankTwoGaussPrime.pow_mem_locallyNthPowers b S n)⟩
  set C' : KPGaussModulusClass K S n := Quotient.mk _ c''
  have hC'out : ∀ w ∉ S, principalDivisor C'.out.val w = d w := fun w hw =>
    (principalDivisor_eq_of_class_eq (Quotient.out_eq C') hw).trans (hpd w hw)
  refine ⟨C', ?_, ?_⟩
  · unfold fibreMap
    rw [QuotientGroup.eq]
    exact translate_inv_mul_mem hζ hc ρ hJ s hs hcoeff hTor y hy t C'.out c₀
      (fun w hw => by rw [hC'out w hw]; exact (hdn w hw).2)
  · ext w
    rw [modulusDivisor_apply]
    split_ifs with hw
    · exact (hdS w hw).symm
    · exact hC'out w hw

include hcoeff hTor in
/-- **The sum over a fibre.** For a class `C` of moduli, the Gauss sum terms of the classes in the
fibre of `C`, multiplied by `κ`, sum to the term of the rank-two Whittaker expression at the
translate of the selected modulus of `C`. -/
theorem hasSum_fibre [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    (A : ArithData (D₀) P) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hμO : ∀ v ∉ S, vol μ v 0 = 1) (e : FinitePlace K → ℤ)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (hψS : ∀ v ∈ S, ∀ x ∈ FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v),
      localAddChar ψ v (-x) = 1)
    (hX : ∀ v ∉ S, v.valuation K ((t 0 : K) / (t 1 : K)) ≤ 1)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (wInf : ∀ w : InfinitePlace K, ((D₀).localCocycle (.inr w)).Extension)
    (hwInf : ∀ w, projection ((D₀).localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (KTheory.placeCompletion K (.inr w)) Fin.revPerm)
    (W : ℂˣ) (hW : (W : ℂ) = ∏ w : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (wInf w * y t (.inr w) * (wInf w)⁻¹) *
        ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ))
    (hω : letI := (D₀).adelicTopology; Continuous P.ωStar)
    (hω' : ∀ (t : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus (D₀) S),
      (h : (D₀).cocycle.Extension) = σ₀ (diagonalMatrixUnits K t) → P.ωStar h = 1)
    (hS : IsPrincipalIdealRing R[K, S]) (X : R[K, S]) (hXdef : (X : K) = (t 0 : K) / (t 1 : K))
    (T : KPGaussRepresentativeFamily ψ S n X) (C : KPGaussModulusClass K S n) :
    HasSum (fun C' : fibreMap hζ hc ρ hJ s hs hcoeff hTor t ⁻¹'
        {fibreMap hζ hc ρ hJ s hs hcoeff hTor t C} =>
      expansionConstant (S := S) μ e W * kpGaussDirichletTerm hζ P.ε⁻¹ ψ X A.φ T C'.1)
      (theta (D₀) P ψ μ y t (translate t C.out.val)) := by
  classical
  set c₀ := C.out
  set γ₀ := translate t c₀.val
  obtain ⟨S₀, -, hzero, hprod⟩ := hasProd_jacquetFactor_translate hζ hc ρ hJ s hs hcoeff hTor P ψ
    μ y t A hψ hHaar hμO hy hs' c₀
  set h := localPiece (D₀) P ψ μ y t γ₀
  set Fb := fibreMap hζ hc ρ hJ s hs hcoeff hTor t ⁻¹' {fibreMap hζ hc ρ hJ s hs hcoeff hTor t C}
  set dv : Fb → (FinitePlace K →₀ ℤ) := fun C' => modulusDivisor C'.1.out
  have hinj : Injective dv := fun a b hab =>
    Subtype.ext (KPRankTwoGaussSummability.modulusDivisor_out_injective hab)
  have hsupp : support (coefficient S₀ h) ⊆ Set.range dv := by
    intro d hd
    obtain ⟨C', hC', hdiv⟩ := exists_fibre_of_coefficient_ne_zero hζ hc ρ hJ s hs hcoeff hTor P ψ
      μ y t hy hs' hS C S₀ hzero d hd
    exact ⟨⟨C', hC'⟩, hdiv⟩
  have hsum : Summable fun d => ‖coefficient S₀ h d‖ :=
    DivisorEulerProduct.summable_norm_coefficient S₀ h
      (summable_pieces_translate hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO hy hs' c₀)
  have hsF : Summable fun C' : Fb => coefficient S₀ h (dv C') :=
    (hsum.comp_injective hinj).of_norm
  have htsum : ∑' C' : Fb, coefficient S₀ h (dv C') = ∑' d, coefficient S₀ h d :=
    hinj.tsum_eq hsupp
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff
    hTor
  have hterm : ∀ C' : Fb, infWeight (D₀) P y γ₀ * coefficient S₀ h (dv C') =
      expansionConstant (S := S) μ e W * kpGaussDirichletTerm hζ P.ε⁻¹ ψ X A.φ T C'.1 := by
    intro C'
    set c'' := C'.1.out
    have hfib : fibreMap hζ hc ρ hJ s hs hcoeff hTor t C'.1 =
        fibreMap hζ hc ρ hJ s hs hcoeff hTor t C := C'.2
    have hq : γ₀⁻¹ * translate t c''.val ∈ rationalTorus (D₀) S σ₀ := QuotientGroup.eq.mp hfib.symm
    have hγ : γ₀ * (γ₀⁻¹ * translate t c''.val) = translate t c''.val := mul_inv_cancel_left _ _
    have hscale := infWeight_mul_finprod_mul (D₀) P ψ μ y t hy hω hω' hσ hq γ₀ S₀ hzero
      (modulusDivisor c'')
    rw [hγ] at hscale
    have hI2 := coefficient_identity hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO e hjac
      hψS hX hy hs' wInf hwInf W hW c''
    rw [coefficient_eq_finprod S₀ h hzero, ← hscale, hI2]
    unfold expansionConstant kpGaussDirichletTerm
    rw [KPRankTwoGaussPrime.kpRestrictedGaussSum_eq_gaussProd hζ (fun v hv => P.L.tameAway v hv)
      P.ε⁻¹ hψ X c''.toSInteger c''.toSInteger_ne_zero (T C'.1).val (T C'.1).property,
      KPRankTwoGaussSummability.unitOf_toSInteger, hXdef]
  have hθ : theta (D₀) P ψ μ y t γ₀ =
      infWeight (D₀) P y γ₀ * ∑' C' : Fb, coefficient S₀ h (dv C') := by
    unfold theta
    rw [hprod.tprod_eq, htsum]
  rw [hθ]
  have hmul := hsF.hasSum.mul_left (infWeight (D₀) P y γ₀)
  convert hmul using 1
  funext C'
  exact (hterm C').symm

end Fibre

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
