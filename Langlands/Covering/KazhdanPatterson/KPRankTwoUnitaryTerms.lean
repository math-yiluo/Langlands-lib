import Langlands.Covering.KazhdanPatterson.KPRankTwoImaginaryExpansion
import Langlands.Global.AdelicTruncatedInnerProductPolyExpProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingExponents
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.AdelicEisensteinCompactBounds

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "H" => AdelicGroupPoints F G
open scoped Classical

/-- Each standard constant term is a finite sum of functions with purely imaginary
normalized exponents. Degrees and numbers of terms may depend on the form. -/
def UnitaryTerms (fam : StandardParabolicFamily F G) (φ : H → ℂ) : Prop :=
  ∀ S : Langlands.Global.StandardIndex F G fam.i fam.ν,
    ∃ (k : ℕ) (lam : Fin k → ComplexCharacterParameter F (fam.P S)) (v : Fin k → H → ℂ),
      (∀ j, parameterRealPart F (fam.P S) (lam j) = 0) ∧
      (∀ j, fam.HasExponent S (lam j) (v j)) ∧ fam.constantTerm S φ = ∑ j, v j

section
variable {fam : StandardParabolicFamily F G} {φ : AdelicGroupPoints F G → ℂ}
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
attribute [local instance] StandardParabolicFamily.affineP StandardParabolicFamily.finiteTypeP

private theorem UnitaryTerms.bounded (h : UnitaryTerms fam φ) :
    ∃ (b n : ℕ) (k : Idx → ℕ) (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F (fam.P S))
      (f : ∀ S : Idx, Fin (k S) → H → ℂ),
      (∀ S, k S ≤ b) ∧ (∀ S j, parameterRealPart F (fam.P S) (lam S j) = 0) ∧
      (∀ S j, fam.HasPolynomialOrbit S (lam S j + halfModulusParameter F _) n (f S j)) ∧
      (∀ S, fam.constantTerm S φ = ∑ j, f S j) := by
  have : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  unfold UnitaryTerms at h
  choose k lam f hu hex hf using h
  have he (S : Idx) (j : Fin (k S)) : ∃ n, fam.HasPolynomialOrbit S
      (lam S j + halfModulusParameter F _) n (f S j) :=
    (fam.hasExponent_iff S _ _).mp (hex S j)
  choose d hd using he
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  obtain ⟨n, hn⟩ := (Set.finite_range (fun j : Σ S, Fin (k S) => d j.1 j.2)).bddAbove
  exact ⟨b, n, k, lam, f, fun S => hb (Set.mem_range_self S), hu,
    fun S j => fam.hasPolynomialOrbit_of_degree_le S (hn ⟨⟨S,j⟩, rfl⟩) (hd S j), hf⟩
end

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Id₀" => Langlands.Global.StandardIndex F G i ν
attribute [local instance] StandardParabolicFamily.affineP StandardParabolicFamily.finiteTypeP

private theorem unitary_pair (S : Id₀) (x y : ComplexCharacterParameter F ((Fam).P S))
    (hx : parameterRealPart F _ x = 0) (hy : parameterRealPart F _ y = 0) (Y : V T) :
    (truncatedInnerProductExponent F i ν hG hi hν D S
      (x + halfModulusParameter F _) (y + halfModulusParameter F _) Y).re = 0 := by
  let ρ := halfModulusParameter F ((Fam).P S)
  have he : x + ρ + parameterConj F _ (y + ρ) - (2 : ℂ) • ρ = x + parameterConj F _ y := by
    rw [map_add, show parameterConj F _ ρ = ρ from parameterConj_halfModulusParameter,
      two_smul]
    abel
  unfold truncatedInnerProductExponent relativeTruncatedInnerProductExponent
  dsimp only [LinearMap.comp_apply]
  rw [he, map_add, LinearMap.add_apply, complexParameterPairing_parameterConj,
    Complex.add_re, Complex.conj_re, complexParameterPairing_re, complexParameterPairing_re,
    hx, hy, map_zero, LinearMap.zero_apply, zero_add]

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (μ₁ : Measure (normOneSubgroup F G))

include hK in
/-- A common threshold for all pairs with unitary constant terms. The complexity
of the polynomial exponential may vary with the pair. -/
theorem exists_imaginaryExpansion (hk : IsMaximalCompactSubgroup F G K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hr : IsClosedSubgroup rho) (hμ₁ : μ₁.IsHaarMeasure) (Y : V T)
    (hY : ∀ α ∈ simpleRelativeRoots i ν, 0 < RealTorusSpace.eval T α Y) :
    ∃ R₀ : ℝ, ∀ φ ψ : H → ℂ,
      (Fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (Fam).top φ →
      (Fam).IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho (Fam).top ψ →
      UnitaryTerms (Fam) φ → UnitaryTerms (Fam) ψ →
      ImaginaryExpansion R₀ (fun R => ∫ q, normOneTruncation hG hi D hK₀ hρ (R • Y) (fun x => φ x) q.out *
        (starRingEnd ℂ) (normOneTruncation hG hi D hK₀ hρ (R • Y) (fun x => ψ x) q.out)
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁)) := by
  obtain ⟨c, hc⟩ := truncatedInnerProductPolyExp F G T i ν hG hi hν D hρ K hk hK₀ hK hpos rho hs hr μ₁ hμ₁
  obtain ⟨R₀, hR₀⟩ := ((Fam).finite_simpleRoots.image
    (fun α => c / RealTorusSpace.eval T α Y)).bddAbove
  refine ⟨R₀, ?_⟩
  intro φ ψ hφ hψ u v
  obtain ⟨b, n, k, x, f, hkx, hx, hf, he⟩ := u.bounded
  obtain ⟨b', n', k', y, g, hky, hy, hg, he'⟩ := v.bounded
  obtain ⟨l, hl⟩ := hc (max b b') (max n n')
  obtain ⟨p, hp, heq⟩ := hl φ ψ hφ hψ k k' (fun S => le_max_of_le_left (hkx S))
    (fun S => le_max_of_le_right (hky S)) (fun S j => x S j + halfModulusParameter F _)
    (fun S j => y S j + halfModulusParameter F _) f g
    (fun S j => (Fam).hasPolynomialOrbit_of_degree_le S (le_max_left _ _) (hf S j))
    (fun S j => (Fam).hasPolynomialOrbit_of_degree_le S (le_max_right _ _) (hg S j)) he he'
  refine ImaginaryExpansion.of_ray Y hp ?_ fun R hR => heq (R • Y) ?_
  · rintro _ ⟨S, j, j', rfl⟩
    exact unitary_pair hG hi hν D S _ _ (hx S j) (hy S j') Y
  · intro α hα
    rw [map_smul, smul_eq_mul]
    exact (div_lt_iff₀ (hY α hα)).mp ((hR₀ ⟨α, hα, rfl⟩).trans_lt hR)

end Langlands.KazhdanPatterson.RankTwoMoments
