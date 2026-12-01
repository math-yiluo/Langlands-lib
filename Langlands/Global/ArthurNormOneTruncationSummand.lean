import Langlands.Global.ArthurNormOneParabolicPairing
import Langlands.Global.ArthurTruncationCutoffMajorant
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurTruncationLocalBoundedness
import Langlands.Global.AdelicParabolicConstantTermAutomorphy

/-! # Integrating a proper summand of Arthur truncation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj ENNReal ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth
open AdelicSubgroupPoints (adelicPoints RationalQuotient)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "R" => rationalSubgroup F G
local notation "μQ" => normOneRationalQuotientHaarMeasure F G

include hν in
/-- The kernel for the whole-group parabolic periodizes to the original rational-invariant
function. -/
theorem tsum_cutoffKernel_full_eq (Tp : V T) {ψ : A → ℂ}
    (hψ : ∀ a ∈ R, ∀ x, ψ (a * x) = ψ x) (x : A) :
    let J := simpleRelativeRoots i ν
    (∑' c : ParabolicRationalCosets F (Standard.parabolicHom i ν J),
      Idempotence.cutoffKernel hG hi D hK hρ J Tp ψ ((c.out : R).val * x)) = ψ x := by
  intro J
  have hχ (y : A) : chamberCutoff hG hi D hK hρ J Tp y = 1 := by
    unfold chamberCutoff
    rw [ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
    simp [J]
  let p := Standard.parabolicHom i ν J
  change (∑' c : ParabolicRationalCosets F p,
    constantTerm F i ν J ψ ((c.out : R).val * x) *
      chamberCutoff hG hi D hK hρ J Tp ((c.out : R).val * x)) = ψ x
  let c₀ : ParabolicRationalCosets F p := Quotient.mk _ 1
  have hc₀ (c : ParabolicRationalCosets F p) : c = c₀ := by
    induction c using Quotient.inductionOn with
    | h c =>
      apply Quotient.sound
      change QuotientGroup.rightRel (parabolicRationalSubgroup F p) c 1
      rw [QuotientGroup.rightRel_apply, parabolicRationalSubgroup_full_eq_top hG hi hν]
      trivial
  have hct : constantTerm F i ν J ψ = ψ := constantTerm_full_eq ψ
  calc
    _ = ∑' _ : ParabolicRationalCosets F p, ψ x := by
      apply tsum_congr
      intro c
      rw [hχ, mul_one, hct, hψ _ c.out.property]
    _ = ψ x := tsum_eq_single (f := fun _ : ParabolicRationalCosets F p => ψ x) c₀
      (fun c hn => (hn (hc₀ c)).elim)

set_option maxHeartbeats 1300000 in
include hν in
/-- If a rational-invariant test decays against every power of the matrix height on a family
of norm-one quotient representatives and has zero constant term wherever the parabolic cutoff
is nonzero, its pairing with that summand is integrable and has zero integral. -/
theorem integrable_cutoffSummand_and_integral_eq_zero {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (Tp : V T) {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho) {ψ test : A → ℂ}
    (hψ : IsLocallyBoundedInvariant R ψ) (hg : HasModerateGrowthFunction F G rho ψ)
    (htest : IsLocallyBoundedInvariant R test) (hμ : IsFiniteMeasure μQ)
    (hDecay : ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, 0 ≤ B ∧ ∀ q : NormOneRationalQuotient F G,
      ∃ x : H, LeftCosetSpace.mk Γ x = q ∧ ‖test x.val‖ * adelicHeight F G rho x.val ^ r ≤ B)
    (hzero : ∀ x, chamberCutoff hG hi D hK hρ J Tp x ≠ 0 → constantTerm F i ν J test x = 0) :
    let pair (q : NormOneRationalQuotient F G) := test q.out.val *
      conj (∑' c : ParabolicRationalCosets F (Standard.parabolicHom i ν J),
        Idempotence.cutoffKernel hG hi D hK hρ J Tp ψ ((c.out : R).val * q.out.val))
    Integrable pair μQ ∧ ∫ q, pair q ∂μQ = 0 := by
  intro pair
  let p := Standard.parabolicHom i ν J
  let j := Standard.unipotentToParabolic i ν J
  let u := Standard.unipotentHom i ν J
  let l := Standard.leviToParabolic i ν J
  let U := SubgroupFunctor.range u
  let V := adelicPoints F G U
  let Δ := rationalImage F p
  let P := Standard.parabolicScheme i ν J
  let chi := chamberCutoff hG hi D hK hρ J Tp
  let ct := constantTerm F i ν J ψ
  let f := Idempotence.cutoffKernel hG hi D hK hρ J Tp ψ
  let W : A → ℂ := fun x => test x * conj (f x)
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffineHom (Standard.unipotentScheme i ν J).X.hom :=
    (Standard.isClosedSubgroup_unipotentHom i ν J).isAffineHom_source
  let : IsAffine (Standard.unipotentScheme i ν J).X.left :=
    isAffine_of_isAffineHom (Standard.unipotentScheme i ν J).X.hom
  have hju : j ≫ p = u := Standard.unipotentToParabolic_comp i ν J
  have hU := (Standard.parabolicStructure i ν hG hi hν J hJ).2.2.1.1
  let : IsClosed (V : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G u
  let : CompactSpace (RationalQuotient F G U) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u
      hU.smooth hU.connectedSpace hU.isUnipotent
  have hΔ : Δ ≤ R := rationalImage_le_rationalSubgroup p
  have huP : rationalImage F u ≤ Δ := by
    rw [← hju]
    exact rationalImage_comp_le j p
  have hrV (v : V) (hv : v ∈ AdelicSubgroupPoints.rationalSubgroup F G U) : v.val ∈ Δ :=
    huP ((mem_rationalSubgroup_range_iff u v).mp hv)
  have hconjRat : ∀ a ∈ Δ, ∀ v ∈ AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (j ≫ p)),
      ∃ v' ∈ AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (j ≫ p)),
        (v' : A) = a * v * a⁻¹ := by
    rintro a ⟨z, rfl⟩ v hv
    let e := EisensteinConstantTerm.conjAdelic p j hU.isNormal (rational F P z)
    exact ⟨e v, (EisensteinConstantTerm.conjAdelic_mem_rationalSubgroup_iff p j hU.isNormal z v).mpr hv, rfl⟩
  have hconj : ∀ a ∈ Δ, ∀ v ∈ adelicPoints F G (SubgroupFunctor.range (j ≫ p)),
      a * v * a⁻¹ ∈ adelicPoints F G (SubgroupFunctor.range (j ≫ p)) := by
    rintro a ⟨z, rfl⟩ v hv
    exact conj_mem_adelicPoints_range p j hU.isNormal (rational F P z) hv
  rw [hju] at hconjRat hconj
  have hctP (a : A) (ha : a ∈ Δ) (x : A) : ct (a * x) = ct x :=
    Idempotence.constantTerm_parabolicRational_mul hG hi hν hJ ψ hψ.2.2
      ((Idempotence.mem_parabolicRationalImage_iff J a).mpr ha) x
  have hctU (v : V) (x : A) : ct (v.val * x) = ct x :=
    ConstantTermComposition.average_subgroup_mul (U := U)
      (φ := ψ) (fun v hv => hψ.2.2 _ (hΔ (hrV v hv))) v x
  have hctInv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p j l) ct := by
    apply IsLeftInvariantUnder.sup (F := F) (G := G)
    · intro a ha x
      change a ∈ (map F _ G (j ≫ p)).toMonoidHom.range at ha
      rw [hju] at ha
      exact hctU ⟨a, ha⟩ x
    · rintro a ⟨z, rfl⟩ x
      apply hctP
      exact rationalImage_comp_le l p ⟨z, rfl⟩
  have hctGrowth : HasModerateGrowthFunction F G rho ct :=
    HasModerateGrowthFunction.subgroupConstantTerm u hU.smooth hU.connectedSpace hU.isUnipotent
      hg (fun _ ha => hψ.2.2 _ (hΔ (huP ha)))
  obtain ⟨_, _, hchiP, hchiU⟩ := chamberCutoff_properties hG hi hν D hK hρ hJ Tp
  have hfP (a : A) (ha : a ∈ Δ) (x : A) : f (a * x) = f x := by
    change ct (a * x) * chi (a * x) = ct x * chi x
    rw [hctP a ha, show chi (a * x) = chi x from hchiP a ha x]
  have hfU (v : V) (x : A) : f (v.val * x) = f x := by
    change ct (v.val * x) * chi (v.val * x) = ct x * chi x
    rw [hctU v, show chi (v.val * x) = chi x from hchiU v x]
  have hWm : Measurable W := htest.1.mul
    (Complex.continuous_conj.measurable.comp (Idempotence.cutoffKernel_measurable hG hi hν D hK hρ J Tp ψ hψ))
  have hWInv (a : A) (ha : a ∈ Δ) (x : A) : W (a * x) = W x := by
    dsimp only [W]
    rw [htest.2.2 a (hΔ ha), hfP a ha]
  obtain ⟨b, r, hbs, hb, hr, hmaj⟩ :=
    exists_chamberCutoff_cosetMajorant hG hi hν D hK hρ hJ Tp rho hN hClosed ct hctInv hctGrowth
  obtain ⟨B, hB, hdec⟩ := hDecay r hr
  have hcosets : (rationalImage F p).subgroupOf R = parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  have hBound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ q : NormOneRationalQuotient F G,
      ∃ x : H, LeftCosetSpace.mk Γ x = q ∧
        (∑' c : EisensteinConstantTerm.AmbientCosets R Δ, ‖W ((c.out : R).val * x.val)‖ₑ) ≤ C := by
    refine ⟨ENNReal.ofReal ((∑' c, b c) * B), ENNReal.ofReal_ne_top, fun q => ?_⟩
    obtain ⟨x, hx, hBx⟩ := hdec q
    refine ⟨x, hx, ?_⟩
    unfold EisensteinConstantTerm.AmbientCosets
    change (∑' c : Quotient (QuotientGroup.rightRel ((rationalImage F p).subgroupOf R)), _) ≤ _
    rw [hcosets]
    calc
      _ ≤ ∑' c, ENNReal.ofReal (b c * B) := by
        apply ENNReal.tsum_le_tsum
        intro c
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        let y : A := (c.out : R).val * x.val
        change ‖test y * conj (f y)‖ ≤ _
        rw [norm_mul, Complex.norm_conj, htest.2.2 _ c.out.property]
        calc
          _ ≤ ‖test x.val‖ * (b c * adelicHeight F G rho x.val ^ r) :=
            mul_le_mul_of_nonneg_left (hmaj x.val c) (norm_nonneg _)
          _ = b c * (‖test x.val‖ * adelicHeight F G rho x.val ^ r) := by ring
          _ ≤ b c * B := mul_le_mul_of_nonneg_left hBx (hb c)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (hb c) hB) (hbs.mul_right B),
          tsum_mul_right]
  have hWZero (x : H) : ConstantTermComposition.average U W x.val = 0 := by
    change subgroupConstantTerm F u (fun y => test y * conj (f y)) x.val = 0
    rw [EisensteinConstantTerm.subgroupConstantTerm_mul_invariant u test (fun y => conj (f y))
      (fun a ha z => congrArg conj (hfU ⟨a, ha⟩ z))]
    change constantTerm F i ν J test x.val * conj (ct x.val * chi x.val) = 0
    by_cases h : chi x.val = 0
    · rw [h, mul_zero, map_zero, mul_zero]
    · rw [hzero _ h, zero_mul]
  have hW := integrable_periodize_normOne_and_integral_eq_zero U
    (unipotentPoints_le_normOne hG hi hν hJ) Δ hΔ ⟨hrV, hconjRat⟩ hconj hWm hWInv hμ hBound hWZero
  have hpair (q : NormOneRationalQuotient F G) : periodize R Δ W q.out.val = pair q := by
    change (∑' c : Quotient (QuotientGroup.rightRel ((rationalImage F p).subgroupOf R)),
      W ((c.out : R).val * q.out.val)) = _
    rw [hcosets]
    change (∑' c : ParabolicRationalCosets F p,
      test ((c.out : R).val * q.out.val) * conj (f ((c.out : R).val * q.out.val))) = _
    simp_rw [htest.2.2 _ (Subtype.property _)]
    rw [tsum_mul_left]
    congr 1
    exact Complex.conjLIE.toContinuousLinearEquiv.map_tsum.symm
  dsimp only at hW
  simpa only [hpair] using hW

end Langlands.Global.ArthurTruncation
