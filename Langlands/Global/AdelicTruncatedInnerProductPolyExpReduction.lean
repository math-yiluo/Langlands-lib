import Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.ArthurRelativeTruncationFull

/-! # Formula (11) on `G` from formula (11) on the Levi subgroups

Lapid 2011, formula (11), printed p. 321, for `G` is the case `Q = G` of the same formula for
the Levi subgroups `M_Q` of the standard parabolics. This module proves the implication
`RelativeTruncatedInnerProductPolyExpStatement → TruncatedInnerProductPolyExpStatement`.

* `StandardParabolicFamily.isIso_leviEmbedding_of_eq_top`: at the full standard index the Levi
  embedding `M_G → P_G → G` is an isomorphism.
* The relative truncation `Λ^{T,G}` is Arthur's truncation `Λ^T`
  (`ArthurTruncation.relativeTruncation_simpleFinset`, module
  `Langlands.Global.ArthurRelativeTruncationFull`).
* `truncatedInnerProductPolyExp_of_relative`: the reduction. The Haar measure on `M_G(𝔸)¹` is
  the pullback of the given Haar measure on `G(𝔸)¹` along the isomorphism, and the quotient
  integral over `M_G(F) \ M_G(𝔸)¹` is transported to `G(F) \ G(𝔸)¹`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

namespace StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

omit [NumberField F] in
/-- At the full standard index the Levi embedding `M_G → P_G → G` is an isomorphism: the
parabolic is all of `G`, and a Levi subgroup of a parabolic equal to `G` is everything. -/
theorem isIso_leviEmbedding_of_eq_top (J : StandardIndex F G fam.i fam.ν) (hJ : J = fam.top) :
    IsIso (fam.l J ≫ fam.p J) := by
  subst hJ
  let p := fam.p fam.top
  let l := fam.l fam.top
  have hp := (fam.isCompatible fam.top).parabolic.isClosedSubgroup
  let : IsClosedImmersion p.hom.hom.left := hp
  have hPt : SubgroupFunctor.range p = ⊤ := by
    rw [(fam.isCompatible fam.top).parabolic_eq]
    exact (standardParabolicEndpoints F G fam.connectedReductive fam.T fam.i fam.maximalSplit
      fam.ν fam.generic).2.2.1
  let : IsIso p := isIso_of_full_range p (Over.mono_of_mono_left _) hPt
  let : IsIso l :=
    (fam.isCompatible fam.top).levi.isIso_of_isIso_parabolic (p := p) fam.connectedReductive
  infer_instance

end StandardParabolicFamily

/-- **Lapid 2011, formula (11), on `G` from the Levi version.** The relative statement at
`Q = G` (`SQ = Δ₀`) and `g = 1` gives the absolute statement. The Levi `M_G` is identified with
`G` by the Levi embedding, which is an isomorphism at the full index. The Haar measure on
`M_G(𝔸)¹` is the pullback of `μ₁`, so the quotient integral over `M_G(F) \ M_G(𝔸)¹` equals the
one over `G(F) \ G(𝔸)¹`. The relative truncation `Λ^{T,G}` equals `Λ^T`. The exponent set of the
relative statement at `J = Δ₀` is the absolute one. -/
theorem truncatedInnerProductPolyExp_of_relative
    (h : RelativeTruncatedInnerProductPolyExpStatement) :
    TruncatedInnerProductPolyExpStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hK hpos N d rho hsmooth hrho μ₁ hμ₁
    Kinf μQ
  obtain ⟨c₀, hc₀⟩ := h F G T i ν hG hi hν D hρ K hKmax hK₀ hK hpos rho hsmooth hrho
  refine ⟨c₀, fun b n => ?_⟩
  obtain ⟨l, hl⟩ := hc₀ b n
  refine ⟨l, fun φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hφc hψc => ?_⟩
  intro A
  -- The full index.
  have hroots : ((simpleFinset ν hG hi : Finset (characterLattice T)) :
      Set (characterLattice T)) = simpleRelativeRoots i ν := by
    ext α
    exact mem_simpleFinset hG hi
  let SQ : Finset (characterLattice T) := simpleFinset ν hG hi
  have hQ : 𝓕.finsetIndex SQ = 𝓕.top := by
    apply Subtype.ext
    change ((simpleFinset ν hG hi : Finset (characterLattice T)) : Set (characterLattice T)) ∩
      simpleRelativeRoots i ν = simpleRelativeRoots i ν
    rw [hroots, Set.inter_self]
  -- Left `G(F)`-invariance of the forms.
  have hφinv : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x :=
    ((𝓕.isAutomorphicOn_top_iff rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      Kinf φ).mp hφ).1
  have hψinv : ∀ r ∈ rationalSubgroup F G, ∀ x, ψ (r * x) = ψ x :=
    ((𝓕.isAutomorphicOn_top_iff rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      Kinf ψ).mp hψ).1
  -- The Levi embedding at the full index and the transported Haar measure.
  let Q := 𝓕.finsetIndex SQ
  have : IsIso (𝓕.l Q ≫ 𝓕.p Q) := 𝓕.isIso_leviEmbedding_of_eq_top Q hQ
  let j₀ : 𝓕.M Q ≅ G := asIso (𝓕.l Q ≫ 𝓕.p Q)
  let e : normOneSubgroup F (𝓕.M Q) ≃ₜ* normOneSubgroup F G := normOnePointsIso j₀
  let μM : Measure (normOneSubgroup F (𝓕.M Q)) := Measure.map e.symm μ₁
  have hμM : μM.IsHaarMeasure := e.symm.isHaarMeasure_map μ₁
  have he : MeasurePreserving e μM μ₁ := by
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (Measure.map e.symm μ₁) = μ₁
    have hmm : Measure.map (⇑e) (Measure.map (⇑e.symm) μ₁) = Measure.map (⇑e ∘ ⇑e.symm) μ₁ :=
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable
    have hid : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
    rw [hmm, hid, Measure.map_id]
  -- The relative statement at `Q = G` and `g = 1`.
  obtain ⟨P, hP, hPeq⟩ := hl SQ (Finset.Subset.refl _) μM hμM φ ψ
    (by rw [hQ]; exact hφ) (by rw [hQ]; exact hψ) k k' hk hk' lam lam' f f'
    (fun S _ j => hf S j) (fun S _ j => hf' S j) (fun S _ => hφc S) (fun S _ => hψc S) 1
  refine ⟨P, hP.mono_exponents ?_, fun Tp hTp => ?_⟩
  · rintro ℓ ⟨S, -, j, j', rfl⟩
    refine ⟨S, j, j', ?_⟩
    change _ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (simpleRelativeRoots i ν) S
      (lam S j) (lam' S j')
    rw [hroots]
  -- Transport of the quotient integral.
  let Γ := rationalNormOneSubgroup F (𝓕.M Q)
  let Γ' := rationalNormOneSubgroup F G
  let E := LeftCosetSpace.measurableEquivOfMulEquiv e Γ Γ' (normOnePointsIso_rational j₀)
  have hmp : MeasurePreserving E
      (LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalNormOneSubgroup F _) μM) μQ :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure e Γ Γ' (normOnePointsIso_rational j₀)
      (isDiscrete_rationalNormOneSubgroup F _) (isDiscrete_rationalNormOneSubgroup F G) μM μ₁ he
  let Φ : AdelicGroupPoints F G → ℂ := fun y =>
    truncation hG hi D hK₀ hρ Tp φ y * (starRingEnd ℂ) (truncation hG hi D hK₀ hρ Tp ψ y)
  have hΦ (r : AdelicGroupPoints F G) (hr : r ∈ rationalSubgroup F G) (y : AdelicGroupPoints F G) :
      Φ (r * y) = Φ y := by
    simp only [Φ, Idempotence.truncation_rational_mul hG hi hν D hK₀ hρ Tp φ hφinv hr y,
      Idempotence.truncation_rational_mul hG hi hν D hK₀ hρ Tp ψ hψinv hr y]
  have hG' : (fun q : NormOneRationalQuotient F G =>
      normOneTruncation hG hi D hK₀ hρ Tp (fun x => φ x) q.out *
        (starRingEnd ℂ) (normOneTruncation hG hi D hK₀ hρ Tp (fun x => ψ x) q.out)) =
      fun q => Φ (q.out : AdelicGroupPoints F G) := by
    funext q
    rw [normOneTruncation_restrict hG hi D hK₀ hρ hν Tp φ q.out,
      normOneTruncation_restrict hG hi D hK₀ hρ hν Tp ψ q.out]
  have hM (q : NormOneRationalQuotient F (𝓕.M Q)) :
      Φ ((E q).out : AdelicGroupPoints F G) =
        relativeTruncation hG hi D hK₀ hρ SQ Tp φ
            (map F (𝓕.M Q) G (𝓕.l Q ≫ 𝓕.p Q)
              (q.out : normOneSubgroup F (𝓕.M Q)) * 1) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK₀ hρ SQ Tp ψ
            (map F (𝓕.M Q) G (𝓕.l Q ≫ 𝓕.p Q)
              (q.out : normOneSubgroup F (𝓕.M Q)) * 1)) := by
    rw [mul_one, relativeTruncation_simpleFinset hG hi hν D hK₀ hρ Tp φ hφinv,
      relativeTruncation_simpleFinset hG hi hν D hK₀ hρ Tp ψ hψinv]
    change Φ ((E q).out : AdelicGroupPoints F G) = Φ (e q.out : AdelicGroupPoints F G)
    have hEq : E q = LeftCosetSpace.mk Γ' (e q.out) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    have hrel : e q.out * ((E q).out)⁻¹ ∈ Γ' := by
      have h1 : LeftCosetSpace.mk Γ' ((E q).out) = LeftCosetSpace.mk Γ' (e q.out) :=
        (Quotient.out_eq (E q)).trans hEq
      exact (LeftCosetSpace.mk_eq_mk_iff Γ' _ _).mp h1
    obtain ⟨r, hr⟩ := hrel
    have hrat : ((e q.out * ((E q).out)⁻¹ : normOneSubgroup F G) : AdelicGroupPoints F G) ∈
        rationalSubgroup F G := by
      rw [← hr]
      exact ⟨r, rfl⟩
    have key : ((e q.out : normOneSubgroup F G) : AdelicGroupPoints F G) =
        ((e q.out * ((E q).out)⁻¹ : normOneSubgroup F G) : AdelicGroupPoints F G) *
          (((E q).out : normOneSubgroup F G) : AdelicGroupPoints F G) := by
      rw [← Subgroup.coe_mul, inv_mul_cancel_right]
    rw [key, hΦ _ hrat]
  calc
    _ = ∫ q, Φ (q.out : AdelicGroupPoints F G) ∂μQ := by rw [hG']
    _ = ∫ q, Φ ((E q).out : AdelicGroupPoints F G)
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalNormOneSubgroup F _) μM) :=
        (hmp.integral_comp' (fun q => Φ (q.out : AdelicGroupPoints F G))).symm
    _ = P Tp := by
      rw [← hPeq Tp hTp]
      exact congrArg _ (funext hM)

end Langlands.Global
