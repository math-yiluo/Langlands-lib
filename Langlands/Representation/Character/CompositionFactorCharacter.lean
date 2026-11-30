import Langlands.Representation.CompactCoefficient.CompactProjectionDistributionConstruction
import Langlands.Representation.Character.ExactAdditivityProof
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Smooth.Admissibility.ExactProof
import Langlands.Representation.Filtration.LengthCriterionProof
import Langlands.JacquetLanglands.LocalCharacter

/-! # Characters of finite-length admissible representations

The distribution character of an admissible smooth representation of finite length of a
locally compact, totally disconnected group is the sum of the distribution characters of
finitely many irreducible admissible subquotients. Consequently, if each of these has a local
character value at a point, their sum is the local character value of the representation.
See the paired Markdown.
-/

noncomputable section

open CategoryTheory MeasureTheory Langlands.JacquetLanglands

namespace Langlands.Character

universe uG uV

section Lattice

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- The invariant subspace `S`, pulled back to the subrepresentation `T`. -/
def restrictSubrep (J : SmoothRep.{0, uG, uV} ℂ G) (T S : Subrepresentation J.representation) :
    Subrepresentation (SmoothRep.subrepresentation J T).representation where
  toSubmodule := S.toSubmodule.comap T.toSubmodule.subtype
  apply_mem_toSubmodule g _ hv := S.apply_mem_toSubmodule g hv

/-- For `S ≤ T`, the pullback of `S` to `T` is equivalent to `S`. -/
def restrictSubrepEquiv (J : SmoothRep.{0, uG, uV} ℂ G) {T S : Subrepresentation J.representation}
    (hST : S ≤ T) :
    (restrictSubrep J T S).toSubmodule ≃ₗ[ℂ] S.toSubmodule :=
  Submodule.comapSubtypeEquivOfLe hST

/-- Finite length gives well-founded strict orders on the invariant subspaces. -/
theorem wellFoundedLT_and_wellFoundedGT (J : SmoothRep.{0, uG, uV} ℂ G)
    (hJ : J.HasFiniteLength) :
    WellFoundedLT (Subrepresentation J.representation) ∧
      WellFoundedGT (Subrepresentation J.representation) := by
  obtain ⟨hN, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hJ
  have hmono := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := J.representation)).strictMono
  exact ⟨hmono.wellFoundedLT, hmono.wellFoundedGT⟩

end Lattice

section Distribution

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The character is additive on a short exact sequence of admissible representations, for
every Haar measure. -/
theorem distribution_eq_add_of_isShortExact (μ : Measure G) [μ.IsHaarMeasure]
    (A B C : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible) (hB : B.IsAdmissible)
    (hC : C.IsAdmissible) (f : A.representation.IntertwiningMap B.representation)
    (g : B.representation.IntertwiningMap C.representation) (h : SmoothRep.IsShortExact f g) :
    distribution μ B.representation hB =
      distribution μ A.representation hA + distribution μ C.representation hC := by
  ext φ
  change FiniteRankEnd.trace (finiteRankIntegratedAction μ B.representation hB φ) =
    FiniteRankEnd.trace (finiteRankIntegratedAction μ A.representation hA φ) +
      FiniteRankEnd.trace (finiteRankIntegratedAction μ C.representation hC φ)
  apply FiniteRankEnd.trace_shortExact f.toLinearMap g.toLinearMap h.1 h.2.1 h.2.2
  · ext a
    exact (Hecke.integratedAction_intertwiner μ hA.1 hB.1 f φ a).symm
  · ext b
    exact Hecke.integratedAction_intertwiner μ hB.1 hC.1 g φ b

/-- The character of a representation on the zero space vanishes. -/
theorem distribution_eq_zero_of_subsingleton (μ : Measure G) [μ.IsHaarMeasure]
    (A : SmoothRep.{0, uG, uV} ℂ G) [Subsingleton A] (hA : A.IsAdmissible) :
    distribution μ A.representation hA = 0 := by
  have h := distribution_eq_add_of_isShortExact μ A A A hA hA hA 0 0
    ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩
  simpa using h

/-- **Composition factors.** An admissible smooth representation of finite length has finitely
many irreducible admissible subquotients whose characters add up to its character, for every
Haar measure. -/
theorem exists_irreducible_subquotients_distribution_sum (J : SmoothRep.{0, uG, uV} ℂ G)
    (hJ : J.IsAdmissible) (hfl : J.HasFiniteLength) :
    ∃ (r : ℕ) (σ : Fin r → SmoothRep.{0, uG, uV} ℂ G) (hσ : ∀ j, (σ j).IsAdmissible),
      (∀ j, (σ j).IsIrreducible) ∧ (∀ j, SmoothRep.IsSubquotient (σ j) J) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure],
        distribution μ J.representation hJ =
          ∑ j, distribution μ (σ j).representation (hσ j) := by
  classical
  have hcof := Langlands.Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal (G := G)
  obtain ⟨hLT, hGT⟩ := wellFoundedLT_and_wellFoundedGT J hfl
  -- Admissibility of every subrepresentation.
  have hsub : ∀ T : Subrepresentation J.representation,
      (SmoothRep.subrepresentation J T).IsAdmissible := fun T =>
    ((isAdmissible_iff_of_shortExact hcof (SmoothRep.hom (SmoothRep.subtype J T))
      (SmoothRep.hom (SmoothRep.mkQ J T)) (SmoothRep.subtype_injective J T)
      (SmoothRep.mkQ_surjective J T)
      (by
        change LinearMap.range (Submodule.subtype _) = LinearMap.ker (Submodule.mkQ _)
        rw [Submodule.range_subtype, Submodule.ker_mkQ])
      J.isSmooth).mp hJ).1
  -- The statement for every subrepresentation, by well-founded induction.
  have key : ∀ T : Subrepresentation J.representation,
      ∃ (r : ℕ) (σ : Fin r → SmoothRep.{0, uG, uV} ℂ G) (hσ : ∀ j, (σ j).IsAdmissible),
        (∀ j, (σ j).IsIrreducible) ∧ (∀ j, SmoothRep.IsSubquotient (σ j) J) ∧
        ∀ (μ : Measure G) [μ.IsHaarMeasure],
          distribution μ (SmoothRep.subrepresentation J T).representation (hsub T) =
            ∑ j, distribution μ (σ j).representation (hσ j) := by
    intro T
    induction T using WellFoundedLT.induction with
    | _ T ih =>
    by_cases hT : T = ⊥
    · subst hT
      refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun μ _ => ?_⟩
      have : Subsingleton (SmoothRep.subrepresentation J ⊥) :=
        Submodule.subsingleton_iff_eq_bot.mpr rfl
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact distribution_eq_zero_of_subsingleton μ _ _
    · have hmin : ¬ IsMin T := fun h => hT (h.eq_bot)
      obtain ⟨S, hST⟩ := exists_covBy_of_wellFoundedGT hmin
      obtain ⟨r, σ, hσ, hirr, hsq, hsum⟩ := ih S hST.lt
      let T' := SmoothRep.subrepresentation J T
      let S' := restrictSubrep J T S
      let Q := SmoothRep.quotient T' S'
      have hex : LinearMap.range (SmoothRep.hom (SmoothRep.subtype T' S')).toLinearMap =
          LinearMap.ker (SmoothRep.hom (SmoothRep.mkQ T' S')).toLinearMap := by
        change LinearMap.range (Submodule.subtype _) = LinearMap.ker (Submodule.mkQ _)
        rw [Submodule.range_subtype, Submodule.ker_mkQ]
      have hadm := (isAdmissible_iff_of_shortExact hcof
        (SmoothRep.hom (SmoothRep.subtype T' S')) (SmoothRep.hom (SmoothRep.mkQ T' S'))
        (SmoothRep.subtype_injective T' S') (SmoothRep.mkQ_surjective T' S') hex
        T'.isSmooth).mp (hsub T)
      have hQirr : Q.IsIrreducible :=
        (LengthCriterionProof.isIrreducible_quotientRep_iff hST.le).mpr hST
      let τ : Fin (r + 1) → SmoothRep.{0, uG, uV} ℂ G := Fin.cons Q σ
      refine ⟨r + 1, τ, Fin.cases (motive := fun j => (τ j).IsAdmissible) hadm.2 hσ, ?_, ?_, ?_⟩
      · exact Fin.cases (motive := fun j => (τ j).IsIrreducible) hQirr hirr
      · exact Fin.cases (motive := fun j => SmoothRep.IsSubquotient (τ j) J)
          ⟨T, S', ⟨Iso.refl _⟩⟩ hsq
      · intro μ _
        have hadd := distribution_eq_add_of_isShortExact μ (SmoothRep.subrepresentation T' S')
          T' Q hadm.1 (hsub T) hadm.2 (SmoothRep.hom (SmoothRep.subtype T' S'))
          (SmoothRep.hom (SmoothRep.mkQ T' S'))
          ⟨SmoothRep.subtype_injective T' S', SmoothRep.mkQ_surjective T' S', hex⟩
        have hS : distribution μ (SmoothRep.subrepresentation T' S').representation hadm.1 =
            distribution μ (SmoothRep.subrepresentation J S).representation (hsub S) :=
          distribution_eq_of_equivariant μ _ hadm.1 _ (hsub S) (restrictSubrepEquiv J hST.le)
            (fun _ _ => rfl)
        rw [Fin.sum_univ_succ]
        change _ = distribution μ Q.representation hadm.2 +
          ∑ j : Fin r, distribution μ (σ j).representation (hσ j)
        rw [hadd, hS, hsum μ, add_comm]
  obtain ⟨r, σ, hσ, hirr, hsq, hsum⟩ := key ⊤
  refine ⟨r, σ, hσ, hirr, hsq, fun μ _ => ?_⟩
  rw [← hsum μ]
  exact distribution_eq_of_equivariant μ _ hJ _ (hsub ⊤)
    (LinearEquiv.ofTop ⊤ rfl).symm (fun _ _ => rfl)

end Distribution

section Value

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Local values add up under a finite sum of distributions. -/
theorem hasLocalValue_sum {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {r : ℕ} (Θ : Fin r → HarmonicAnalysis.Distribution X) (x : X) (c : Fin r → ℂ)
    (h : ∀ j, HasLocalValue μ (Θ j) x (c j)) :
    HasLocalValue μ (∑ j, Θ j) x (∑ j, c j) := by
  choose U hU hxU hval using h
  refine ⟨⋂ j, U j, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr hxU, fun f hf => ?_⟩
  rw [LinearMap.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => hval j f (hf.trans (Set.iInter_subset _ j))

/-- **Character values of composition factors add up.** An admissible smooth representation
of finite length has finitely many irreducible admissible subquotients such that, whenever each
of them has a character value at `g`, the sum of these values is the character value of the
representation at `g`. -/
theorem exists_irreducible_subquotients_hasCharacterValue (J : SmoothRep.{0, uG, uV} ℂ G)
    (hJ : J.IsAdmissible) (hfl : J.HasFiniteLength) :
    ∃ (r : ℕ) (σ : Fin r → SmoothRep.{0, uG, uV} ℂ G) (hσ : ∀ j, (σ j).IsAdmissible),
      (∀ j, (σ j).IsIrreducible) ∧ (∀ j, SmoothRep.IsSubquotient (σ j) J) ∧
      ∀ (g : G) (c : Fin r → ℂ),
        (∀ j, HasCharacterValue (σ j).representation (hσ j) g (c j)) →
          HasCharacterValue J.representation hJ g (∑ j, c j) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨r, σ, hσ, hirr, hsq, hsum⟩ := exists_irreducible_subquotients_distribution_sum J hJ hfl
  refine ⟨r, σ, hσ, hirr, hsq, fun g c hc μ _ => ?_⟩
  rw [hsum μ]
  exact hasLocalValue_sum μ _ g c fun j => hc j μ

end Value

section Statement

/-- **Characters along composition factors.** For a locally compact, totally disconnected
Hausdorff topological group `G` and an admissible smooth complex representation `J` of `G` of
finite length, there are finitely many irreducible admissible subquotients `σ j` of `J` such
that, at every point `g` where each `σ j` has a character value `c j`, the representation `J`
has the character value `∑ j, c j`. -/
def CompositionFactorCharacterStatement : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (J : SmoothRep.{0, uG, uV} ℂ G)
    (hJ : J.IsAdmissible), J.HasFiniteLength →
    ∃ (r : ℕ) (σ : Fin r → SmoothRep.{0, uG, uV} ℂ G) (hσ : ∀ j, (σ j).IsAdmissible),
      (∀ j, (σ j).IsIrreducible) ∧ (∀ j, SmoothRep.IsSubquotient (σ j) J) ∧
      ∀ (g : G) (c : Fin r → ℂ),
        (∀ j, HasCharacterValue (σ j).representation (hσ j) g (c j)) →
          HasCharacterValue J.representation hJ g (∑ j, c j)

theorem compositionFactorCharacter : CompositionFactorCharacterStatement.{uG, uV} :=
  fun _ _ _ _ _ _ _ J hJ hfl => exists_irreducible_subquotients_hasCharacterValue J hJ hfl

end Statement

end Langlands.Character
