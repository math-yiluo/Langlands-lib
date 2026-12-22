import Langlands.Representation.Jacquet.OpenContraction
import Langlands.Representation.Exponents.LeviJacquetContragredientDynamic
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Stable Jacquet duality from an open rational subgroup -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open BruhatTits.DynamicUnipotentContainment
universe u g v

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance openDynamicTopology : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

include hG in
/-- Keep the contracting element on the specified cocharacter. This lets us
check centrality on components outside the rational subgroup. -/
theorem exists_unit_oppositeBasis :
    ∃ t : kˣ, Jacquet.HasOppositeIwahoriContractionBasis
      ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)))
      (cocharPoint χ t) := by
  have := hG.smooth
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := k)
  refine ⟨t, Jacquet.hasOppositeIwahoriContractionBasis_of_contraction
    (isClosed_unipotentPoints (Dynamic.inverseCocharacter χ))
    (isClosed_unipotentPoints χ) (cocharPoint_mem_centralizer χ t)
    (fun m hm => (commute_cocharPoint χ hm t).eq) ?_ ?_
    (dynamic_opposite_factorization_unique χ) ?_
    (eventually_cocharPoint_pow_conj_mem_ambient χ t ht) ?_⟩
  · rw [← Dynamic.centralizer_inverseCocharacter χ]
    exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · have htop : (pointTopology : TopologicalSpace (rationalPoints G)) =
        rationalSchemeTopology k G.X := rationalPointTopology_eq_rationalSchemeTopology k G.X
    have hcell := Dynamic.opposite_cell_mem_nhds_one k G χ
    rw [← htop] at hcell
    exact hcell
  · intro C hC hCO W hW
    simpa only [cocharPoint_inverseCocharacter, inv_pow, inv_inv] using
      eventually_cocharPoint_pow_conj_mem_ambient (Dynamic.inverseCocharacter χ) t ht C hC hCO W hW

variable {Γ : Type g} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
  [NonarchimedeanGroup Γ] (e : rationalPoints G →* Γ) (he : IsOpenEmbedding e)
  (U M O : Subgroup Γ)
  (hu : U.comap e = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
  (hm : M.comap e = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
  (ho : O.comap e = (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)))
  (hUe : U ≤ e.range) (hOe : O ≤ e.range)

/-- An opposite pair on the full group obtained from a dynamic pair on an
open subgroup. The radicals are contained in the open subgroup, while the
Levi can have additional components centralizing the cocharacter. -/
structure OpenDynamic : Prop where
  reductive : IsConnectedReductive G
  embedding : IsOpenEmbedding e
  upper : U.comap e = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))
  levi : M.comap e = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))
  lower : O.comap e = (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _))
  upper_range : U ≤ e.range
  lower_range : O ≤ e.range
  central : ∀ t : kˣ, ∀ m ∈ M, Commute m (e (cocharPoint χ t))

omit [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  [LocallyCompactSpace Γ] [NonarchimedeanGroup Γ] [T2Space k] [IsNonarchimedeanLocalField k] [ValuativeRel k] in
theorem OpenDynamic.opposite (B : OpenDynamic χ e U M O) :
    OpenDynamic (Dynamic.inverseCocharacter χ) e O M U := by
  refine ⟨B.reductive, B.embedding, B.lower, ?_, ?_, B.lower_range, B.upper_range, ?_⟩
  · rw [Dynamic.centralizer_inverseCocharacter, B.levi]
  · rw [Dynamic.inverseCocharacter_inverseCocharacter, B.upper]
  · intro t m hm
    rw [cocharPoint_inverseCocharacter, map_inv]
    exact (B.central t m hm).inv_right

include hG he hu hm ho hUe hOe in
omit [LocallyCompactSpace Γ] in
/-- Compression in the full group splits at any adapted compact level. -/
theorem compactCompressionSplits_of_openDynamic
    (hMO : M ≤ Subgroup.normalizer O) (a : rationalPoints G)
    (hc : ∀ m ∈ M, m * e a = e a * m)
    (A : SmoothRep.{0,g,v} ℂ Γ) (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (hI : Jacquet.IsIwahoriContraction K U M O (e a)) :
    Jacquet.CompactCompressionSplits A.representation A.isSmooth K hK (e a) := by
  refine Jacquet.compactCompressionSplits_of_openEmbedding e he A.representation A.isSmooth
    hUe hOe hMO hc ?_ K hK hI
  intro L hL hI'
  rw [hu,hm,ho] at hI'
  have ha : ∀ x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)), x * a = a * x := by
    rw [← hm]
    intro x hx
    apply he.injective
    rw [map_mul, map_mul]
    exact hc (e x) hx
  obtain ⟨_, hs⟩ := uniformCompressionStabilization.{u,v} k G hG χ L hL a ha hI'
  exact (hs A (A.representation.comp e) (isSmooth_comp e he.continuous A.isSmooth)).2

/-- A natural stable-lift isomorphism for the two full-group Jacquet functors.
The cocharacter must commute with the whole Levi and the actual moduli must
be reciprocal there. Neither the ambient group nor the Levi needs to be connected. -/
theorem exists_isStableLiftDuality_of_openDynamic (B : OpenDynamic χ e U M O)
    (hU : IsClosed (U : Set Γ)) (hO : IsClosed (O : Set Γ))
    (hMU : M ≤ Subgroup.normalizer U) (hMO : M ≤ Subgroup.normalizer O)
    (hrec : ∀ x : M, HaarModulus.closedRestrictCharacter U hU M hMU x *
      HaarModulus.closedRestrictCharacter O hO M hMO x = 1) :
    ∃ a : Γ, Jacquet.HasOppositeIwahoriContractionBasis U M O a ∧
      ∃ Ψ : SmoothRep.contragredientFunctor.{0,g,v} ⋙ normalizedJacquetFunctor.{g,v} U M hU hMU ≅
        (normalizedJacquetFunctor.{g,v} O M hO hMO).op ⋙ SmoothRep.contragredientFunctor.{0,g,v},
        IsStableLiftDuality.{g,v} U M O hU hO hMU hMO a Ψ := by
  obtain ⟨hG, he, hu, hm, ho, hUe, hOe, hc⟩ := B
  obtain ⟨t, ht⟩ := exists_unit_oppositeBasis hG χ
  rw [← hu, ← hm, ← ho] at ht
  have hb := Jacquet.HasOppositeIwahoriContractionBasis.map_of_radicals e he hUe hOe ht
  refine ⟨_, hb, exists_isStableLiftDuality_of_splits U M O hU hO hMU hMO _
    (fun m h => (hc t m h).eq) hb
    (fun x => closedInverseHalfCharacter_mul_eq_one_of_closedRestrictCharacter
      _ _ _ hU hO hMU hMO x (hrec x))
    (compactCompressionSplits_of_openDynamic hG χ e he U M O hu hm ho hUe hOe hMO _
      (fun m h => (hc t m h).eq)) ?_⟩
  rw [← map_inv]
  refine compactCompressionSplits_of_openDynamic hG (Dynamic.inverseCocharacter χ)
    e he O M U ho ?_ ?_ hOe hUe hMU _ ?_
  · rwa [Dynamic.centralizer_inverseCocharacter]
  · rwa [Dynamic.inverseCocharacter_inverseCocharacter]
  · intro m h
    rw [map_inv]
    exact (hc t m h).inv_right.eq

end Langlands.Aubert.General.RationalPointFamily
