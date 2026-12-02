import Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyStatement
import Langlands.Global.AdelicNestedParabolicIntrinsicPresentation
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicEisensteinConvolutionIdentity
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
import Langlands.Global.AdelicNormalizedLeviSliceBasis
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicNormalizedNestedLeviAutomorphy
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicNormalizedLeviSliceConstantTerm
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Constant terms of continued relative Eisenstein series: proof

This module proves `RelativeEisensteinConstantTermMeromorphyStatement`. The normalized slices
of a continued relative Eisenstein series on `M_J` are continued Eisenstein series of `M_J`.
Left invariance under `U_J(𝔸)` and the finite slice expansion extend from the convergent region
to the domain of holomorphy by the identity theorem. Automorphy of the slices
(`eisensteinHolomorphyAutomorphy`) then gives continuity and left invariance under
`U_J(𝔸) M_J(F)`. The constant term along `P_R ⊆ P_J` at `g = u m k` is a constant multiple of
the constant term along `P_R ∩ M_J` at `m` of the slice through `k`, which is meromorphic with
the same domain of holomorphy by the Fréchet-valued meromorphic continuation of Eisenstein series
of `M_J` (`UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm_of_frechet`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
open ParabolicSliceAutomorphy
  (exists_map_eq_radical_mul_leviProjection exists_map_mul_radical_eq
    exists_radical_levi_compact exists_levi_mul_radical_eq)
open InducedInnerProductIntegrable (parameterPower_mul parameterPower_of_characterLog_eq_zero)

/-- Two scalar functions, meromorphic in linear coordinates, that agree wherever a linear
image of the parameter lies in a set which is open and nonempty in every chart, agree on the
intersection of their domains of holomorphy. -/
private theorem eq_of_eq_of_mem_chartOpen {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (eqv : X ≃ₗ[ℂ] Y) (O : Set Y)
    (hO : ∀ {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] Y), IsOpen (e ⁻¹' O) ∧ (e ⁻¹' O).Nonempty)
    {a b : X → ℂ} {S T : Set X} (ha : IsMeromorphicInCoordinatesOn a S)
    (hb : IsMeromorphicInCoordinatesOn b T) (hab : ∀ x, eqv x ∈ O → a x = b x)
    (x : X) (hxS : x ∈ S) (hxT : x ∈ T) : a x = b x := by
  have : FiniteDimensional ℂ X := ha.1
  have : FiniteDimensional ℂ Y := LinearEquiv.finiteDimensional eqv
  let e₀ : (Fin (Module.finrank ℂ Y) → ℂ) ≃ₗ[ℂ] Y := (Module.finBasis ℂ Y).equivFun.symm
  let e : (Fin (Module.finrank ℂ Y) → ℂ) ≃ₗ[ℂ] X := e₀.trans eqv.symm
  obtain ⟨hOo, hOne⟩ := hO e₀
  refine ha.eqOn_of_eqOn_open hb e hOo hOne (fun z hz => hab _ ?_) ⟨hxS, hxT⟩
  simpa [e] using hz.1

section StandardDecomposition

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

/-- A function on `G(𝔸)` that is left invariant under `U_J(𝔸)` and whose normalized slices are
left invariant under `M_J(F)` is left invariant under `U_J(𝔸) M_J(F)`. -/
private theorem isLeftInvariantUnder_parabolicQuotient_of_slices
    {K : Subgroup (AdelicGroupPoints F G)} (hKJ : IsIwasawaCompact (fam.p J) K)
    {f : AdelicGroupPoints F G → ℂ}
    (hU : ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = f g)
    (hM : ∀ k : K, IsLeftInvariantUnder F (fam.M J) (rationalSubgroup F (fam.M J))
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) f m k.val)) :
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)) f := by
  apply isLeftInvariantUnder_sup
  · rintro _ ⟨u, rfl⟩ g
    exact hU u g
  · rintro _ ⟨y₀, rfl⟩ g
    obtain ⟨u, m, k, rfl⟩ := exists_radical_levi_compact fam J hKJ g
    let x := map F (fam.M J) (fam.P J) (fam.l J) (rational F (fam.M J) y₀)
    have hx : ((map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom.comp (rational F (fam.M J))) y₀ =
        map F (fam.P J) G (fam.p J) x :=
      map_comp_apply_of_hom (fam.l J) (rational F (fam.M J) y₀)
    have hm : map F (fam.M J) G (fam.l J ≫ fam.p J) m =
        map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) m) :=
      map_comp_apply_of_hom (fam.l J) m
    obtain ⟨v, hv⟩ := exists_map_mul_radical_eq fam J x u
    rw [hx, ← mul_assoc, hv, mul_assoc, hU, hU, hm]
    have hx1 : parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J)) x = 1 :=
      parameterPower_of_characterLog_eq_zero _ (by
        simp only [x, map_rational_eq_rational, characterLog_rational])
    have h := hM k (rational F (fam.M J) y₀) ⟨y₀, rfl⟩ m
    simp only [normalizedLeviValue, map_mul, parameterPower_mul, mul_assoc] at h
    rw [hx1, one_mul] at h
    exact mul_left_cancel₀ (parameterPower_ne_zero _ _) h

/-- Continuity of a left `U_J(𝔸)`-invariant function follows from a finite expansion of its
normalized Levi slices with continuous coefficients and continuous slices. -/
private theorem continuous_of_slices {K : Subgroup (AdelicGroupPoints F G)}
    (hKJ : IsIwasawaCompact (fam.p J) K) {f : AdelicGroupPoints F G → ℂ}
    (hU : ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      f (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = f g)
    {n : ℕ} (k₀ : Fin n → K) (c : K → Fin n → ℂ) (hc : ∀ i, Continuous fun k => c k i)
    (hfc : ∀ (k : K) m, normalizedLeviValue (fam.p J) (fam.l J) f m k.val =
      ∑ i, c k i * normalizedLeviValue (fam.p J) (fam.l J) f m (k₀ i).val)
    (hcont : ∀ i, Continuous fun m => normalizedLeviValue (fam.p J) (fam.l J) f m (k₀ i).val) :
    Continuous f := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let Φ : AdelicGroupPoints F (fam.P J) × K → AdelicGroupPoints F G :=
    fun x => map F (fam.P J) G (fam.p J) x.1 * (x.2 : AdelicGroupPoints F G)
  have hΦc : Continuous Φ :=
    ((map F (fam.P J) G (fam.p J)).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  have hΦs : Function.Surjective Φ := by
    intro g
    obtain ⟨q, k, hk, rfl⟩ := hKJ.exists_eq g
    exact ⟨(q, ⟨k, hk⟩), rfl⟩
  have hΦ := hKJ.isClosedMap_mul.isQuotientMap hΦc hΦs
  refine hΦ.continuous_iff.mpr ?_
  let π := fun x : AdelicGroupPoints F (fam.P J) × K => fam.leviProjection J x.1
  let w := fun m : AdelicGroupPoints F (fam.M J) =>
    parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
      (map F (fam.M J) (fam.P J) (fam.l J) m)
  have heq : f ∘ Φ = fun x => (w (π x))⁻¹ *
      ∑ i, c x.2 i * normalizedLeviValue (fam.p J) (fam.l J) f (π x) (k₀ i).val := by
    funext x
    obtain ⟨u, hu⟩ := exists_map_eq_radical_mul_leviProjection fam J x.1
    change f (map F (fam.P J) G (fam.p J) x.1 * x.2.val) = _
    rw [← hfc x.2, hu, mul_assoc, hU]
    simp only [w, π, normalizedLeviValue, map_comp_apply_of_hom]
    rw [inv_mul_cancel_left₀ (parameterPower_ne_zero _ _)]
  rw [heq]
  have hπ : Continuous π := (fam.leviProjection J).continuous.comp continuous_fst
  have hw : Continuous w := (continuous_parameterPower_univ _).comp
    (map F (fam.M J) (fam.P J) (fam.l J)).continuous
  exact ((hw.comp hπ).inv₀ fun _ => parameterPower_ne_zero _ _).mul
    (continuous_finsetSum _ fun i _ => ((hc i).comp continuous_snd).mul ((hcont i).comp hπ))

end StandardDecomposition

section Twist

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {L J : StandardIndex F G fam.i fam.ν}
  [IsClosedImmersion (fam.p L).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hKL : IsIwasawaCompact (fam.p L) K)
  {ψ : AdelicGroupPoints F G → ℂ}

/-- For `L ≤ J`, left translation by `U_J(𝔸)` after a point of `P_J(F)` does not change the
twist `ψ_μ` of a function `ψ` on `U_L(𝔸) M_L(F) \ G(𝔸)`. -/
private theorem parameterTwist_rational_radical_mul (hLJ : L ≤ J)
    (hψ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) ψ)
    (mu : ComplexCharacterParameter F (fam.P L)) {y : AdelicGroupPoints F G}
    (hy : y ∈ rationalImage F (fam.p J)) (u : AdelicGroupPoints F (fam.U J))
    (x : AdelicGroupPoints F G) :
    hKL.parameterTwist ψ mu (y * (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x)) =
      hKL.parameterTwist ψ mu (y * x) := by
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨v, hv⟩ := exists_map_mul_radical_eq fam J (rational F (fam.P J) q) u
  have hinv := hKL.isLeftInvariantUnder_parameterTwist (fam.iU L) (fam.l L)
    (fam.isUnipotentRadical L).1.isUnipotent hψ mu
  change hKL.parameterTwist ψ mu (map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) *
      (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x)) =
    hKL.parameterTwist ψ mu (map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) * x)
  rw [← mul_assoc, hv, mul_assoc]
  exact hinv _ (Subgroup.mem_sup_left (fam.radical_le_of_le hLJ _ ⟨v, rfl⟩)) _

end Twist

/-- A closed matrix embedding of rank zero leaves `G(𝔸)` with a single point. -/
private theorem subsingleton_adelicGroupPoints_of_rank_eq_zero {F : Type} [Field F]
    [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hrho : IsClosedSubgroup rho) (hN : N = 0) :
    Subsingleton (AdelicGroupPoints F G) := by
  subst hN
  exact subsingleton_adelicGroupPoints_of_rank_zero rho hrho

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

set_option maxHeartbeats 4000000 in
/-- **Constant terms of continued relative Eisenstein series** (Bernstein–Lapid 2024,
Theorem 2.3, applied to the Levi `M_J`). -/
theorem relativeEisensteinConstantTermMeromorphy :
    RelativeEisensteinConstantTermMeromorphyStatement := by
  intro F _ _ G _ _ _ fam L J hLJ t K hKL hKbot hKmax hKlevi N d rho hsmooth hrho ψ hψ
    E D hE hreg
  -- Iwasawa coverage of the ambient and inherited compact subgroups.
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot :=
    Subtype.ext (Langlands.Aubert.General.RationalPointFamily.rootSet_empty fam.i fam.ν)
  have hKbot' : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKbot
  have hKJ : IsIwasawaCompact (fam.p J) K := fam.isIwasawaCompact_of_bot hKbot' J
  have hKMmax := hKlevi J
  -- The intrinsic presentation of `P_L ∩ M_J` and its instances.
  let t' := t.intrinsicPresentation hLJ
  have : IsAffine t'.P.X.left :=
    (fam.intrinsicStandardFamily J).affineP (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.P.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeP (fam.intrinsicStandardIndex J L hLJ)
  have : IsClosedImmersion t'.p.hom.hom.left :=
    (fam.intrinsicStandardFamily J).isClosedImmersion_p (fam.intrinsicStandardIndex J L hLJ)
  have : IsAffine t'.M.X.left :=
    (fam.intrinsicStandardFamily J).affineM (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.M.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeM (fam.intrinsicStandardIndex J L hLJ)
  have : IsClosedImmersion (t'.inclusion ≫ fam.p J).hom.hom.left := by
    rw [t.intrinsicPresentation_inclusion, t.inclusion_comp]
    exact fam.isClosedImmersion_p L
  have : IsClosedImmersion (fam.p L).hom.hom.left := fam.isClosedImmersion_p L
  have : IsClosedImmersion ((fam.intrinsicStandardFamily J).p
      (fam.intrinsicStandardIndex J L hLJ)).hom.hom.left :=
    (fam.intrinsicStandardFamily J).isClosedImmersion_p (fam.intrinsicStandardIndex J L hLJ)
  have hKM : IsIwasawaCompact t'.p
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) :=
    t.intrinsicPresentation_isIwasawaCompact hLJ hKbot' hKMmax
  have hK' : IsIwasawaCompact (t'.inclusion ≫ fam.p J) K := by
    rw [t.intrinsicPresentation_inclusion, t.inclusion_comp]
    exact hKL
  have htwist : ∀ lam, hK'.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
    have key : ∀ (q : fam.P L ⟶ G), q = fam.p L → ∀ (h₁ : IsIwasawaCompact q K) lam,
        h₁.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
      intro q hq h₁ lam
      subst hq
      rfl
    exact key _ t.inclusion_comp hK'
  have hρM : IsClosedSubgroup (rho.restrict (fam.l J ≫ fam.p J)) :=
    (fam.isClosedSubgroup_levi J).comp hrho
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    intro x hx g
    have hx' : x ∈ rationalImage F (fam.p L) := by
      rw [← t.inclusion_comp]
      exact hx
    exact hψ.1.1 x (fam.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hx') g
  -- The restriction along the ambient parabolic is the intrinsic parameter equivalence.
  have hamb : t'.ambientParabolicHom = fam.intrinsicNestedParabolicHom hLJ := by
    have := fam.isClosedImmersion_p L
    apply cancel_mono_of_left (fam.p L)
    rw [fam.intrinsicNestedParabolicHom_comp hLJ, ← t.inclusion_comp]
    exact t'.ambientParabolicHom_comp =≫ fam.p J
  have hπ : ∀ lam, parameterRestrict (F := F) t'.ambientParabolicHom lam =
      fam.intrinsicNestedParameterEquiv hLJ lam := by
    intro lam
    rw [hamb, ← fam.intrinsicNestedParameterEquiv_toLinearMap hLJ]
    rfl
  -- Data of the Levi `M_J` and its parabolic `P_L ∩ M_J`.
  have hA := ((fam.intrinsicStandardFamily J).isCompatible
    (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
  have hT := fam.maximalSplit.isSplitSubtorus.1
  have hGM : IsConnectedReductive (fam.M J) := (fam.intrinsicStandardFamily J).connectedReductive
  have hUR := (fam.intrinsicStandardFamily J).isUnipotentRadical
    (fam.intrinsicStandardIndex J L hLJ)
  obtain ⟨R₀, hR₀⟩ := hreg
  have hO : ∀ (R : ℝ) {n : ℕ}
      (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F t'.P),
      IsOpen (e ⁻¹' {nu | (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R nu}) ∧
      (e ⁻¹' {nu | (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R nu}).Nonempty :=
    fun R _ e => ⟨ParabolicRootPresentation.isOpen_regularParameter_inCoordinates
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT R e,
      ParabolicRootPresentation.nonempty_regularParameter_inCoordinates
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT R e⟩
  have : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P L)) := (hE 1).1
  have : FiniteDimensional ℂ (ComplexCharacterParameter F t'.P) :=
    LinearEquiv.finiteDimensional (fam.intrinsicNestedParameterEquiv hLJ)
  -- Normalized slices of `ψ` are automorphic for the parabolic `P_L ∩ M_J` of `M_J`.
  have hsliceψ : ∀ κ : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
      (parabolicQuotientSubgroup F t'.p t'.iU t'.l)
      ((K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom).comap
        (ofInfinite F (fam.M J)).toMonoidHom)
      (rho.restrict (fam.l J ≫ fam.p J))
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m κ.val) :=
    fun κ => t'.normalizedNestedLeviAutomorphy rho hsmooth (fam.leviSmooth J)
      (KM := K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) hLJ hKmax hKbot'
      hKlevi hrho (fun _ hm => hm) ψ κ hψ.1
  -- Summability thresholds of the Eisenstein series of these slices.
  have hsum : ∀ κ : K, ∃ R : ℝ, ∀ lam, (root[fam.intrinsicStandardFamily J,
      fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R lam →
      ∀ m, Summable (hKM.eisensteinTerm
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m κ.val) lam m) :=
    fun κ => eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm
      root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT hGM hUR hKM
      (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)) hKMmax hρM
      (hsliceψ κ)
  choose Rs hRs using hsum
  -- The normalized slices of `E`, as functions of the parameter of `P_L ∩ M_J`, are
  -- meromorphic with domain `D` and are the Eisenstein series of the slices of `ψ` on a
  -- regular cone.
  let E' (κ : K) (nu : ComplexCharacterParameter F t'.P) (m : AdelicGroupPoints F (fam.M J)) :=
    normalizedLeviValue (fam.p J) (fam.l J)
      (E ((fam.intrinsicNestedParameterEquiv hLJ).symm nu)) m κ.val
  let D' := (fam.intrinsicNestedParameterEquiv hLJ).symm ⁻¹' D
  have hE' : ∀ (κ : K) m, IsMeromorphicInCoordinatesOn (fun nu => E' κ nu m) D' := by
    intro κ m
    have h := (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const
      (X := ComplexCharacterParameter F t'.P)
      (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) m))).mul
      ((hE (map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) m) *
        κ.val)).comp_linearEquiv (fam.intrinsicNestedParameterEquiv hLJ).symm)
    rw [Set.univ_inter] at h
    exact h
  have hreg' : ∀ (κ : K) nu, (root[fam.intrinsicStandardFamily J,
      fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R₀ nu →
      E' κ nu = hKM.eisensteinSeries
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m κ.val) nu := by
    intro k nu hnu
    funext m
    have hmu : (root[fam.intrinsicStandardFamily J,
        fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter hA hT R₀
        (fam.intrinsicNestedParameterEquiv hLJ
          ((fam.intrinsicNestedParameterEquiv hLJ).symm nu)) := by
      rwa [LinearEquiv.apply_symm_apply]
    have hcmp := (t'.relativeEisensteinLeviComparison hK' hKM (fun _ hm => hm) ψ hrat
      ((fam.intrinsicNestedParameterEquiv hLJ).symm nu) m k).1
    simp only [htwist, hπ, LinearEquiv.apply_symm_apply] at hcmp
    simp only [E', normalizedLeviValue]
    rw [(hR₀ _ hmu).2, ← map_comp_apply_of_hom]
    change parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) m) *
      t'.relativeEisensteinSeries (hKL.parameterTwist ψ
        ((fam.intrinsicNestedParameterEquiv hLJ).symm nu))
        (map F (fam.M J) G (fam.l J ≫ fam.p J) m * k.val) = _
    rw [hcmp, parameterPower_neg, ← mul_assoc, inv_mul_cancel₀ (parameterPower_ne_zero _ _),
      one_mul]
    rfl
  -- Left invariance under `U_J(𝔸)` on the domain of holomorphy.
  have hUf : ∀ mu₀ ∈ D, ∀ (u : AdelicGroupPoints F (fam.U J)) g,
      E mu₀ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = E mu₀ g := by
    intro mu₀ hmu₀ u g
    refine eq_of_eq_of_mem_chartOpen (fam.intrinsicNestedParameterEquiv hLJ) _ (hO R₀) (hE _)
      (hE g) (fun mu hmu => ?_) mu₀ hmu₀ hmu₀
    rw [(hR₀ mu hmu).2]
    unfold StandardParabolicFamily.NestedLeviParabolic.relativeEisensteinSeries
    exact tsum_congr fun c => parameterTwist_rational_radical_mul fam hKL hLJ hψ.1.1 mu
      (c.out : rationalImage F (fam.p J)).2 u g
  -- The finite expansion of the normalized slices of `ψ` passes to their
  -- continued Eisenstein series.
  obtain ⟨n, k₀, c, hc, hcψ⟩ :=
    normalizedLeviSliceBasis (fam.p J) (fam.l J) hKmax ψ hψ.1.2.1 hψ.1.2.2.1
  let R := |R₀| + ∑ i, |Rs (k₀ i)|
  have hR0 : R₀ ≤ R := (le_abs_self R₀).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _))
  have hRi : ∀ i, Rs (k₀ i) ≤ R := fun i => (le_abs_self _).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (Rs (k₀ j))) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  have hcf : ∀ mu₀ ∈ D, ∀ (k : K) m,
      normalizedLeviValue (fam.p J) (fam.l J) (E mu₀) m k.val =
      ∑ i, c k i * normalizedLeviValue (fam.p J) (fam.l J) (E mu₀) m (k₀ i).val := by
    intro mu₀ hmu₀ k m
    have hb : IsMeromorphicInCoordinatesOn (fun nu => ∑ i, c k i * E' (k₀ i) nu m) D' := by
      have h := IsMeromorphicInCoordinatesOn.sum Finset.univ
        (h := fun i nu => c k i * E' (k₀ i) nu m) (hE' k m).isOpenDenseInCoordinates fun i _ => by
          have h' := (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const
            (X := ComplexCharacterParameter F t'.P) (c k i)).mul (hE' (k₀ i) m)
          rw [Set.univ_inter] at h'
          exact h'
      convert h using 1
      funext nu
      simp only [Finset.sum_apply]
    have hd : fam.intrinsicNestedParameterEquiv hLJ mu₀ ∈ D' := by
      simpa only [D', Set.mem_preimage, LinearEquiv.symm_apply_apply] using hmu₀
    have h := eq_of_eq_of_mem_chartOpen (LinearEquiv.refl ℂ (ComplexCharacterParameter F t'.P))
      _ (hO R) (hE' k m) hb (fun nu hnu => ?_) _ hd hd
    · simpa only [E', LinearEquiv.symm_apply_apply] using h
    · have hnu₀ := ParabolicRootPresentation.IsRegularParameter.mono _ hA hT hR0 hnu
      simp_rw [show ∀ κ : K, E' κ nu m = _ from fun κ => congrFun (hreg' κ nu hnu₀) m]
      rw [show (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val) = _ from funext (hcψ k)]
      exact hKM.eisensteinSeries_sum_mul _ _ nu m fun i => hRs (k₀ i) nu
        (ParabolicRootPresentation.IsRegularParameter.mono _ hA hT (hRi i) hnu) m
  -- Continuity and left invariance under `U_J(𝔸) M_J(F)` on the domain of holomorphy.
  have hpart1 : ∀ mu₀ ∈ D, Continuous (E mu₀) ∧
      IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J))
        (E mu₀) := by
    intro mu₀ hmu₀
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · -- `N = 0`: `G(𝔸)` has one point.
      have := subsingleton_adelicGroupPoints_of_rank_eq_zero rho hrho hN0
      exact ⟨continuous_of_const fun x y => congrArg _ (Subsingleton.elim x y),
        fun y _ g => congrArg _ (Subsingleton.elim _ _)⟩
    -- Normalized slices of `E(μ₀)` are automorphic on `M_J(F) \ M_J(𝔸)`.
    have hsliceF : ∀ k : K, IsAutomorphicFunctionOn F (fam.M J) (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
        (rationalSubgroup F (fam.M J))
        ((K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom).comap
          (ofInfinite F (fam.M J)).toMonoidHom)
        (rho.restrict (fam.l J ≫ fam.p J))
        (fun m => normalizedLeviValue (fam.p J) (fam.l J) (E mu₀) m k.val) := by
      intro k
      have h := eisensteinHolomorphyAutomorphy t'.iU
        root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT hKM
        (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
        eisensteinMeromorphicContinuation hGM hUR hKMmax hN hρM _ (hsliceψ k) _ _ (hE' k)
        ⟨R₀, hreg' k⟩ (fam.intrinsicNestedParameterEquiv hLJ mu₀)
        (by rw [Set.mem_preimage, LinearEquiv.symm_apply_apply]; exact hmu₀)
      simpa only [E', LinearEquiv.symm_apply_apply] using h
    exact ⟨continuous_of_slices fam J hKJ (hUf mu₀ hmu₀) k₀ c hc (hcf mu₀ hmu₀)
        (fun i => (hsliceF (k₀ i)).2.1.1),
      isLeftInvariantUnder_parabolicQuotient_of_slices fam J hKJ (hUf mu₀ hmu₀)
        (fun k => (hsliceF k).1)⟩
  refine ⟨hpart1, fun R hRJ g => ?_⟩
  -- Constant terms: reduce to the constant term on `M_J` of the slice through the
  -- `K`-component of `g`.
  obtain ⟨u, m₀, κ, hg⟩ := exists_radical_levi_compact fam J hKJ g
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F (fam.M J)
      (SubgroupFunctor.range ((fam.intrinsicStandardFamily J).iU
        (fam.intrinsicStandardIndex J R hRJ) ≫
        (fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J R hRJ)))) :=
    (fam.intrinsicStandardFamily J).compactSpace_radicalRationalQuotient
      (fam.intrinsicStandardIndex J R hRJ)
  have hCT := UnitaryExponent.isMeromorphicInCoordinatesOn_subgroupConstantTerm_of_frechet
    root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ] hA hT
    eisensteinMeromorphicContinuation hGM hUR hKM (rho.restrict (fam.l J ≫ fam.p J))
    (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
    hKMmax hρM (hsliceψ κ) (hE' κ) ⟨R₀, hreg' κ⟩
    ((fam.intrinsicStandardFamily J).iU (fam.intrinsicStandardIndex J R hRJ) ≫
      (fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J R hRJ)) m₀
  have h2 := (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const
    (X := ComplexCharacterParameter F (fam.P L))
    (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
      (map F (fam.M J) (fam.P J) (fam.l J) m₀))⁻¹).mul
    (hCT.comp_linearEquiv (fam.intrinsicNestedParameterEquiv hLJ))
  refine h2.congr_mono (hE g).isOpenDenseInCoordinates
    (fun mu hmu => ⟨Set.mem_univ _, by simpa only [D', Set.mem_preimage,
      LinearEquiv.symm_apply_apply] using hmu⟩) (fun mu hmu => ?_)
  obtain ⟨hcont, hinv⟩ := hpart1 mu hmu
  simp only [Pi.mul_apply, Function.comp_apply, E', LinearEquiv.symm_apply_apply]
  -- The slice through `g` is a constant multiple of the right translate by `m₀` of the slice
  -- through `κ`.
  have hpt : ∀ x : AdelicGroupPoints F (fam.M J),
      normalizedLeviValue (fam.p J) (fam.l J) (E mu) x g =
        (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
          (map F (fam.M J) (fam.P J) (fam.l J) m₀))⁻¹ *
        normalizedLeviValue (fam.p J) (fam.l J) (E mu) (x * m₀) κ.val := by
    intro x
    obtain ⟨v, hv⟩ := exists_levi_mul_radical_eq (fam := fam) (J := J) x u
    simp only [normalizedLeviValue, ← map_comp_apply_of_hom]
    rw [hg, ← mul_assoc, hv, mul_assoc, hUf mu hmu, map_mul (map F (fam.M J) (fam.P J) (fam.l J)),
      parameterPower_mul, map_mul (map F (fam.M J) G (fam.l J ≫ fam.p J)),
      mul_assoc (map F (fam.M J) G (fam.l J ≫ fam.p J) x),
      mul_comm (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) x)) (parameterPower F (fam.P J)
          (-halfModulusParameter F (fam.P J)) (map F (fam.M J) (fam.P J) (fam.l J) m₀)),
      mul_assoc (parameterPower F (fam.P J) (-halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) m₀)),
      inv_mul_cancel_left₀ (parameterPower_ne_zero _ _)]
  have hA1 := fam.constantTerm_normalizedLeviSlice J R hRJ hcont hinv g 1
  simp only [normalizedLeviValue, map_one, one_mul,
    parameterPower_of_characterLog_eq_zero _ (characterLog_one _ _)]
    at hA1
  rw [← hA1]
  change subgroupConstantTerm F ((fam.intrinsicStandardFamily J).iU
      (fam.intrinsicStandardIndex J R hRJ) ≫
      (fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J R hRJ))
      (fun x => normalizedLeviValue (fam.p J) (fam.l J) (E mu) x g) 1 = _
  unfold subgroupConstantTerm
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [mul_one]
  exact hpt _

end Langlands.Global
