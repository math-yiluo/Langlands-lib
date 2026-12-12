import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesRealization
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentreAction

/-! # Equivalence of discrete series in a compact central product -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {P : CompactCentreDerivedProduct R}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (C : P.CartanData 𝔱)

local notation "D" => P.derivedGroup
local notation "T" => centreIdentityComponent G
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup}

include C in
/-- The restriction of the parameter to the Lie centre is the differential of
the torus character acting on the discrete series. -/
theorem exists_parameter_torus_character [ConnectedSpace G] (hR : R.IsInnerType)
    (hExp : CompactCartanExponentialStatement R) (h𝔱 : R.IsCompactCartan 𝔱)
    {π : HilbertRepresentation.{v, w} G} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π) :
    ∃ χ : T →* ℂˣ, Continuous χ ∧
      P.IsCentreCharacterDifferential χ (lam.comp (centreCartanLieInclusion h𝔱)) ∧
      ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x := by
  let hZ := R.center_le_compactCartanSubgroup 𝔱
  obtain ⟨ψ, hψcont, hψ, hact⟩ :=
    discreteSeriesParameterCentreAction R P.target_zeroGroup hR hExp hZ hπ
  exact ⟨restrictCartanCharacterToCentre hZ ψ,
    continuous_restrictCartanCharacterToCentre hZ hψcont,
    C.isCentreCharacterDifferential_of_shiftedCartanCharacter h𝔱 hZ hψ,
    fun z x => hact ⟨z, centreIdentityComponent_le_center z.property⟩ x⟩

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem centreDifferential_eq {χ : T →* ℂˣ} {η η' : 𝔷 →ₗ[ℝ] ℂ}
    (hη : P.IsCentreCharacterDifferential χ η) (hη' : P.IsCentreCharacterDifferential χ η') :
    η = η' := by
  ext X
  have he (t : ℝ) : Complex.exp (t • η X) = Complex.exp (t • η' X) := by
    simpa only [map_smul] using (hη (t • X)).symm.trans (hη' (t • X))
  have hderiv (a : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp
  apply (hderiv _).unique
  rw [funext he]
  exact hderiv _

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem centreCharacter_eq {χ χ' : T →* ℂˣ} {η : 𝔷 →ₗ[ℝ] ℂ}
    (hη : P.IsCentreCharacterDifferential χ η) (hη' : P.IsCentreCharacterDifferential χ' η) :
    χ = χ' := by
  apply MonoidHom.ext
  intro z
  obtain ⟨X, hX, he⟩ := P.exp_center_surjective z
  have hz : P.centreExp ⟨X, hX⟩ = z := Subtype.ext he
  exact Units.ext (hz ▸ (hη ⟨X, hX⟩).trans (hη' ⟨X, hX⟩).symm)

variable [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
  {m : Measure P.derivedGroup.zeroGroup} [m.IsHaarMeasure]
  {τ : Measure (centreIdentityComponent G)} [τ.IsHaarMeasure] [IsProbabilityMeasure τ]

include C in
/-- Two ambient discrete series are equivalent exactly when their parameters
are conjugate under the compact Weyl group. -/
theorem discreteSeries_equivalence [ConnectedSpace G] (hR : R.IsInnerType)
    (hExp : CompactCartanExponentialStatement R) (h𝔱 : R.IsCompactCartan 𝔱)
    (hSemi : SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} D)
    (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    {π π' : HilbertRepresentation.{v, w} G} {lam lam' : 𝔱 →ₗ[ℝ] ℂ}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    (hπ' : R.IsDiscreteSeriesOfParameter 𝔱 lam' μ π') :
    π.IsEquivalent π' ↔ R.IsWeylConjugate 𝔱 lam lam' := by
  obtain ⟨χ, hχ, hη, hact⟩ := C.exists_parameter_torus_character hR hExp h𝔱 hπ
  obtain ⟨χ', hχ', hη', hact'⟩ := C.exists_parameter_torus_character hR hExp h𝔱 hπ'
  have hσ := C.isDiscreteSeriesOfParameter_restrict hμ hχ hact hπ
  have hσ' := C.isDiscreteSeriesOfParameter_restrict hμ hχ' hact' hπ'
  have hD := (hSemi P.derived_connected P.derived_semisimple P.derived_finite_center
    m inferInstance C.cartan C.cartan_compact).2.2.1 _ _ _ _ hσ hσ'
  constructor
  · rintro ⟨e, he⟩
    have hχEq : χ = χ' := by
      let : Nontrivial π.Space := hπ.2.2.2.2.1.1
      obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
      have hx' : e x ≠ 0 := by simpa only [map_zero] using e.injective.ne hx
      apply MonoidHom.ext
      intro z
      have h := he (z : G) x
      rw [hact, hact', map_smul] at h
      exact Units.ext (smul_left_injective ℂ hx' h)
    have hηEq := centreDifferential_eq hη (hχEq.symm ▸ hη')
    obtain ⟨d, hd, hd', hdW⟩ := hD.mp ⟨e, fun d x => he (d : G) x⟩
    let n := C.normalizerInclusion ⟨d, hd⟩
    refine ⟨n, n.property, (C.normalizer_preserves_cartan ⟨d, hd⟩).2, ?_⟩
    calc
      lam' = C.extendCartanForm (lam'.comp C.inclusion)
          (lam'.comp (centreCartanLieInclusion h𝔱)) := (C.extendCartanForm_restrict h𝔱 lam').symm
      _ = C.extendCartanForm ((D).weylAct C.cartan d hd' (lam.comp C.inclusion))
          (lam.comp (centreCartanLieInclusion h𝔱)) := by rw [hdW, hηEq]
      _ = R.weylAct 𝔱 n (C.normalizer_preserves_cartan ⟨d, hd⟩).2 lam := by
        rw [C.extendCartanForm_weylAct ⟨d, hd⟩ hd', C.extendCartanForm_restrict h𝔱 lam]
  · rintro ⟨n, hn, hn', hnW⟩
    have hηEq : lam.comp (centreCartanLieInclusion h𝔱) =
        lam'.comp (centreCartanLieInclusion h𝔱) := by
      ext X
      rw [hnW]
      change lam (centreCartanLieInclusion h𝔱 X) =
        R.weylAct 𝔱 n hn' lam (centreCartanLieInclusion h𝔱 X)
      rw [R.weylAct_apply]
      congr 1
      exact Subtype.ext (P.central_fixed n⁻¹ X X.property).symm
    have hχEq := centreCharacter_eq hη (hηEq.symm ▸ hη')
    obtain ⟨d, z, hdz, _⟩ := C.exists_derivedNormalizer ⟨n, hn⟩
    have hd' := (compactCartanCharacterData D C.cartan C.cartan_compact).2.1 _
      (d⁻¹ : _).property
    have had := C.adjoint_eq_of_derivedNormalizer ⟨n, hn⟩ d z hdz
    have hW : R.weylAct 𝔱 n hn' lam =
        R.weylAct 𝔱 (C.normalizerInclusion d) (C.normalizer_preserves_cartan d).2 lam := by
      ext X
      simp only [RealReductiveGroup.weylAct_apply]
      congr 1
      apply Subtype.ext
      simpa only [map_inv] using
        congrArg (fun f : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra => f⁻¹ X) had
    have hRestrict : lam'.comp C.inclusion =
        (D).weylAct C.cartan (d : commutator G) hd' (lam.comp C.inclusion) := by
      rw [hnW, hW, C.weylAct_restrict d hd']
    obtain ⟨e, he⟩ := hD.mpr ⟨d, d.property, hd', hRestrict⟩
    let e' : π.Space ≃L[ℂ] π'.Space := e
    refine ⟨e', fun g x => ?_⟩
    obtain ⟨⟨d, z⟩, rfl⟩ := P.finiteCentralCover.surjective g
    have h : e' (π.action (d : G) x) = π'.action (d : G) (e' x) := he d x
    rw [action_product hact, action_product hact']
    change e' ((χ z : ℂ) • π.action (d : G) x) =
      (χ' z : ℂ) • π'.action (d : G) (e' x)
    rw [map_smul, h, hχEq]

end Langlands.RealReductive.CompactCentreDerivedProduct.CartanData
