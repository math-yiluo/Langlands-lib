import Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof

/-! # Values of the Levi integral from values of `I_Q`

Lapid 2011, §7 (p.324), evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of
`J_1(T, ω)`, for pairs of constant-term contributions of Eisenstein series and `T ∈ 𝔞_0^G`, as an
explicit factor without the sign times the Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`.
For `I_Q` itself and an arbitrary `T ∈ 𝔞_0`, the Library derives the signed factor `coneFactor`,
with exponent `ex_ω(T − T_G)`, in the module
`Langlands.Global.AdelicSplitComponentConeWeight`. The module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof` uses the identity of
integrals `twistedTruncatedInnerProduct_eq_coneFactor_mul` to pass from the continuation of the
Levi integral to the continuation of `I_Q`. This module goes the other way: if the Levi integral
converges absolutely on some nonempty set open in linear coordinates, then every value `u` at
`ω₀` of the continuation of `I_Q` gives the value `coneFactor(ω₀)⁻¹ · u` at `ω₀` of the
continuation of the Levi integral.

The reciprocal of `coneFactor`,
`ω ↦ ∏_α ex_ω(α^∨) · e^{−ex_ω(T − T_G)} / ((−1)^{|Δ_0 ∖ Δ_0^Q|} vol)`, is entire, and with Lean's
convention `0⁻¹ = 0` it equals `(coneFactor ω)⁻¹` at every `ω`, also where some `ex_ω(α^∨)`
vanishes (`isMeromorphicInCoordinatesOn_inv_coneFactor`). On the translate by a suitable linear
form `ξ` on `𝔞_Q` of the region where the Levi integral converges, intersected with the half
space `Re ex_ω(α^∨) < 0`, both integrals converge and the Levi integral is `coneFactor(ω)⁻¹`
times `I_Q`; `HasContinuationValue.mul_factor`, applied with the roles of the two integrals
exchanged, gives the statement. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct Classical CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

variable {m n : ℕ}

/-- `ex_ω(H)` is an affine function of `ω`, so it is differentiable in linear coordinates. -/
theorem differentiable_coneExponent_comp (SQ : Finset Roots) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (H : V T) {N : ℕ}
    (e' : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) :
    Differentiable ℂ (fun z => coneExponent hG hi D SQ J x x' (e' z) H) := by
  have h : (fun z => coneExponent hG hi D SQ J x x' (e' z) H) = fun z =>
      complexParameterPairing F _ (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
          (toCharacterDual F i ν J H) +
        ((evalAt (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)).comp
          e'.toLinearMap).toContinuousLinearMap z := by
    funext z
    rw [coneExponent_apply]
    rfl
  rw [h]
  exact (differentiable_const _).add (ContinuousLinearMap.differentiable _)

/-- **The reciprocal of the factor is entire.** `(coneFactor ω)⁻¹` is
`vol⁻¹ · ∏_α ex_ω(α^∨) / ((−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex_ω(T^G)})` for every `ω` (with `0⁻¹ = 0`,
also where some `ex_ω(α^∨)` vanishes), a holomorphic function of `ω`; so it is meromorphic in
linear coordinates with domain of holomorphy the whole space. -/
theorem isMeromorphicInCoordinatesOn_inv_coneFactor [FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ)]
    (SQ : Finset Roots) (J : Set Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (c : Fin m → V T)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (Tp : V T) :
    IsMeromorphicInCoordinatesOn (fun ω => (coneFactor hG hi D SQ J e c x x' Tp ω)⁻¹) univ := by
  refine isMeromorphicInCoordinatesOn_univ fun N e' => ?_
  unfold coneFactor
  simp only [Function.comp_def, mul_inv, inv_div]
  refine (differentiable_const _).mul ?_
  simp only [div_eq_mul_inv]
  have hP : Differentiable ℂ (fun z => ∏ α ∈ Δf \ SQ,
      coneExponent hG hi D SQ J x x' (e' z) (corootVector D α)) := fun z =>
    (HasFDerivAt.finsetProd fun α _ =>
      (differentiable_coneExponent_comp hG hi D SQ J x x' (corootVector D α) e'
        z).hasFDerivAt).differentiableAt
  refine hP.mul
    (Differentiable.fun_inv ((differentiable_const _).mul
      (differentiable_coneExponent_comp hG hi D SQ J x x' _ e').cexp) fun z => ?_)
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Complex.exp_ne_zero _)

include hν in
/-- **Values of the continuation of the Levi integral from values of the continuation of
`I_Q`.** With the objects and normalizations of
`RegularizedTruncatedInnerProductFactorizationStatement` (the Haar measure `μ₁` on `G(𝔸)¹` with
the section `s`, the Haar measure `μ_M` on `M_Q(𝔸)` compatible with the Iwasawa decomposition),
except that the weight `β` is only assumed measurable of integral `1`, suppose that the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` converges absolutely for all `ω` in a nonempty set `W`
open in linear coordinates. If `u` is a value at `ω₀` of the meromorphic continuation of
`I_Q(φ, ψ, τ̂_Q, T, ω)` (`HasRegularizedTruncatedInnerProduct` with `Δ_0^P = Δ_0^Q`), then
`coneFactor(ω₀)⁻¹ · u` is a value at `ω₀` of the meromorphic continuation of the Levi integral.
No condition on `ω₀` is needed: `ω ↦ coneFactor(ω)⁻¹` is entire
(`isMeromorphicInCoordinatesOn_inv_coneFactor`). -/
theorem hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct
    {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) (Tp : V T)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        φ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        ψ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            ψ g)
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hcspan : Submodule.span ℝ (Set.range c) = relativeCentralDirections i)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • c r))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    (hμMh : μM.IsHaarMeasure)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact
      (Standard.parabolicHom i ν (SQ : Set Roots))
      (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) μM)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (N : ℕ) (e' : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e' ⁻¹' W))
    (hWne : W.Nonempty)
    (hW : ∀ ω ∈ W,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω)
    {ω₀ : V T →ₗ[ℝ] ℂ} {u : ℂ}
    (hu : HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SQ Tp φ ψ ω₀ u) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀
      ((coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω₀)⁻¹ * u) := by
  have hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots) := by
    rw [coe_simpleFinset hG hi, hcspan, ← ArthurRelative.aSpace_simpleRelativeRoots hG hi hν]
  have hu' := (hasRegularizedTruncatedInnerProduct_iff hG hi D hK hρ μ₁ SQ Tp φ ψ ω₀ u).mp hu
  obtain ⟨I', U', W', hI', -⟩ := id hu'
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := hI'.1
  obtain ⟨ω₁, hω₁⟩ := hWne
  obtain ⟨ξ, hξ, hneg⟩ := exists_shift_coneExponent_re_neg hG hi hν D hSQ (SQ : Set Roots) x x' ω₁
  let Z : Set (V T →ₗ[ℝ] ℂ) := {ω | ∀ α : ↥(Δf \ SQ),
    (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1)).re < 0}
  have hinv : ∀ ω ∈ Z, (coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω)⁻¹ *
      coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω = 1 := by
    intro ω hω
    refine inv_mul_cancel₀ (coneFactor_ne_zero hG hi hν D hSQ (SQ : Set Roots) rfl e hc hspan
      x x' Tp ω fun α hα h0 => ?_)
    have h := hω ⟨α, hα⟩
    rw [h0, Complex.zero_re] at h
    exact lt_irrefl _ h
  refine (hasRegularizedLeviTruncatedInnerProduct_iff hG hi D hK hρ μM Tp e β x x' φ ψ ω₀
    _).mpr ?_
  refine HasContinuationValue.mul_factor
    (isConvexHolomorphicOn_twistedTruncatedInnerProduct hG hi hν D hK hρ μ₁ hSQ Tp φ ψ)
    (isMeromorphicInCoordinatesOn_inv_coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp)
    (W := {ω | ω - ξ ∈ W} ∩ Z) (fun N e' => ?_) ⟨ω₁ + ξ, by simpa using hω₁, hneg⟩ ?_
    (mem_univ ω₀) hu'
  · rw [preimage_inter]
    refine IsOpen.inter ?_
      (isOpen_preimage_setOf_coneExponent_re_neg hG hi D SQ (SQ : Set Roots) x x' e')
    have hpre : e' ⁻¹' {ω | ω - ξ ∈ W} = (fun z => z - e'.symm ξ) ⁻¹' (e' ⁻¹' W) := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, map_sub, LinearEquiv.apply_symm_apply]
    rw [hpre]
    exact (hWo N e').preimage (continuous_id.sub continuous_const)
  · rintro ω ⟨hωW, hωZ⟩
    have hL : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ
        ω := by
      have h := isLeviTwistedTruncatedInnerProductConvergent_add hG hi hν D hK hρ hSQ μM Tp e β
        x x' φ ψ hξ (hW _ hωW)
      rwa [sub_add_cancel] at h
    obtain ⟨hG', heq⟩ := twistedTruncatedInnerProduct_eq_coneFactor_mul hG hi hν D hK hρ hSQ Tp ω
      hφc hψc hφinv hψinv x x' hφx hψx hc hcspan μ₁ s hs hCc μM hμMh hμM e hβm hβ1 hωZ hL
    refine ⟨hG', hL, ?_⟩
    show _ = (coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω)⁻¹ * _
    rw [heq, ← mul_assoc, hinv ω hωZ, one_mul]

end Langlands.Global.ArthurTruncation
