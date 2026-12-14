import Langlands.BaseChange.Unitary.SimilitudeAntidominantPullback
import Langlands.BaseChange.Unitary.PrincipalSeriesTwistedTrace
import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicIntertwiner

/-! # Descent of an antidominant embedding in the presence of a cyclic action -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open _root_.CategoryTheory PrincipalSeries

universe u

namespace PrincipalSeries

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {B : BorelData G} {V : SmoothRep.{0,u,u} ℂ G} {σ : CyclicBorelAction B}
  {T : TorusCoordinates B} {R : RootData T}

/-- Precomposing a Jacquet quotient with the generator twists its character. -/
theorem CyclicBorelAction.Intertwiner.hasInducingWeight (A : σ.Intertwiner V)
    (hc : Continuous σ.automorphism) (η ψ : B.UnramifiedCharacter)
    (hψ : ψ.toMonoidHom = η.toMonoidHom.comp σ.torusAutomorphism.toMonoidHom)
    (hη : B.HasInducingWeight V η) : B.HasInducingWeight V ψ := by
  obtain ⟨f, hf, he⟩ := hη
  have hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s :=
    halfModulus_map (B := B) σ.automorphism hc (continuous_automorphism_symm σ hc)
      σ.preserves_radical σ.preserves_torus
  refine ⟨f.comp A.jacquetAction, ?_, ?_⟩
  · intro h
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective V.representation B.borel.U
      B.trivialRadical.theta v
    obtain ⟨y, rfl⟩ := A.equiv.toLinearEquiv.surjective x
    have ht := LinearMap.congr_fun h (Jacquet.Localization.mk V.representation B.borel.U
      B.trivialRadical.theta y)
    rw [LinearMap.comp_apply, A.isJacquetAction] at ht
    exact ht
  intro t v
  have hJ := LinearMap.congr_fun (A.isJacquetAction.mul_rho t) v
  rw [Module.End.mul_apply, Module.End.mul_apply] at hJ
  rw [LinearMap.comp_apply, hJ, he, LinearMap.comp_apply, MonoidHom.mul_apply, hδ, hψ]
  rfl

/-- For an irreducible representation embedded at an antidominant parameter,
the labels of the separated constituent detect all other embeddings. -/
theorem SphericalWeightSeparation.embedding_labels (hs : SphericalWeightSeparation R)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a) (hirr : V.IsIrreducible)
    (η : B.UnramifiedCharacter) (hη : R.IsAntidominant η)
    (hi : V.IsSubrepresentation (B.principalSeries η)) :
    ∃ S : Finset B.W, η.absoluteStabilizer ⊆ (S : Set B.W) ∧
      ∀ ψ : B.UnramifiedCharacter, V.IsSubrepresentation (B.principalSeries ψ) ↔
        ∃ w ∈ S, η.weylCharacter w = ψ.toMonoidHom := by
  obtain ⟨W, S, hW, -, hw, hS, hexcl⟩ := hs η hη
  have h : Nonempty (V ≅ W) := by
    by_contra! h
    obtain ⟨L, hL, hn⟩ := hexcl V hirr hi.isSubquotient h
    obtain ⟨w, hwL, he⟩ := (BorelData.isSubrepresentation_iff_exists_label hirr hL hcomm η).mp hi
    exact hn L hL w hwL he
  obtain ⟨e⟩ := h
  refine ⟨S, hS, fun ψ => ?_⟩
  have he : V.IsSubrepresentation (B.principalSeries ψ) ↔
      W.IsSubrepresentation (B.principalSeries ψ) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.inv ≫ i, hi.comp (SmoothRep.equivOfIso e).symm.toLinearEquiv.injective⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.hom ≫ i, hi.comp (SmoothRep.equivOfIso e).toLinearEquiv.injective⟩
  exact he.trans (BorelData.isSubrepresentation_iff_exists_label hW.1 hw hcomm ψ)

end PrincipalSeries

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {T₀ : TorusCoordinates D.base.principalSeriesBorel} {T : TorusCoordinates D.upper.principalSeriesBorel}

/-- The upper representation embeds at the pullback of a base antidominant character,
with the pullback also antidominant. -/
def HasPullbackEmbedding (R₀ : RootData T₀) (R : RootData T) (V : SmoothRep.{0,_,_} ℂ D.upper.G) : Prop :=
  ∃ χ, R₀.IsAntidominant χ ∧ R.IsAntidominant (D.normComparison.pullback χ) ∧
    V.IsSubrepresentation (D.upper.principalSeriesBorel.principalSeries (D.normComparison.pullback χ))

/-- The cyclic action makes the orbit stable. After descent, the absolute stabilizer
keeps the resulting parameter among the actual inducing weights of the representation. -/
theorem hasPullbackEmbedding {R₀ : RootData T₀} {R : RootData T}
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (hs : SphericalWeightSeparation R) (hc : Continuous D.action)
    {V : SmoothRep.{0,_,_} ℂ D.upper.G} (A : D.cyclicBorelAction.Intertwiner V)
    (hirr : V.IsIrreducible) (hi : BorelData.HasAntidominantEmbedding R V) :
    D.HasPullbackEmbedding R₀ R V := by
  have h2 : IsUnit (2 : D.extension.L) := by
    have h := (two_ne_zero (α := F)).isUnit.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  have hcomm (a b : D.upper.principalSeriesBorel.borel.M) : a * b = b * a :=
    Subtype.ext (D.upper.torus_commute a b).eq
  obtain ⟨η, hη, hi⟩ := hi
  obtain ⟨S, hS, he⟩ := hs.embedding_labels hcomm hirr η hη hi
  have hw := (BorelData.isSubrepresentation_iff_hasInducingWeight hirr η).mp hi
  have hw' := A.hasInducingWeight hc η (D.cyclicTranslate η) rfl hw
  obtain ⟨x, -, hx⟩ := (he _).mp
    ((BorelData.isSubrepresentation_iff_hasInducingWeight hirr _).mpr hw')
  obtain ⟨χ, hχ, hχ', w, hw⟩ := D.exists_antidominant_pullback hR₀ hR η x hx.symm
  obtain ⟨τ, hτ⟩ := (D.upper.fullMatrixChart h2).exists_regularPositive hR
  have ha := (D.upper.hasReflectionDescent h2 hR).absoluteStabilizer_of_antidominant hτ hη hχ' hw
  exact ⟨χ, hχ, hχ', (he _).mpr ⟨w, hS ha, hw⟩⟩

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
