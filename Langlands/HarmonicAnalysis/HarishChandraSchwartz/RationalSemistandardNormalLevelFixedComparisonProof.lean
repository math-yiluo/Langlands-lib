import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardThetaFixedFiniteness
import Langlands.Representation.Induction.NormalLevelNormalizedFixedVectors

/-! # Semistandard induced fixed vectors at a normal compact level -/

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

private theorem inducing_fixedVectors_le_leviLevel (p : SemistandardSpectralIndex i)
    (L : CompactOpenSubgroup (rationalPoints G)) (A : SmoothRep.{0, u, uV} ℂ (levi p)) :
    fixedVectors (inducingRepresentation (decomposition p) (isClosed_radical p) A)
      (L.toSubgroup.comap (parabolic p).subtype) ≤ fixedVectors A.representation (leviLevel p L.toSubgroup) := by
  intro v hv
  rw [mem_fixedVectors_iff] at hv ⊢
  intro m
  let q : parabolic p := ⟨m.val.val, (decomposition p).levi_le m.val.property⟩
  have hq : (q : rationalPoints G) ∈ L.toSubgroup := m.property
  have h := hv ⟨q, hq⟩
  change ((HaarModulus.closedHalfCharacter (radical p) (isClosed_radical p) (parabolic p)
    (decomposition p).le_normalizer q : ℂˣ) : ℂ) •
      A.representation ((decomposition p).projection q) v = v at h
  rw [HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen (radical p) (parabolic p)
    (isClosed_radical p) (decomposition p).le_normalizer (isClosed_parabolic p) L.1 L.2 hq] at h
  simpa only [Units.val_one, one_smul, q, (decomposition p).projection_levi] using h

/-- At a normal level, the `P K` factorization suffices for the forward
implication on fixed vectors for every semistandard index. -/
theorem rationalSemistandardNormalLevelFixedComparison_of_factorization
    (K : OpenSubgroup (rationalPoints G))
    (hfactor : ∀ (p : SemistandardSpectralIndex i) (g : rationalPoints G),
      ∃ x : parabolic p, ∃ k : K, g = (x : rationalPoints G) * (k : rationalPoints G)) :
    RationalSemistandardNormalLevelFixedComparison.{u, uV} (i := i) K := by
  intro p L hLK hn A h
  rw [← Submodule.nontrivial_iff_ne_bot] at h
  rw [normalizedInductionFunctor_obj_representation] at h
  have hN := (Subgroup.normal_subgroupOf_iff_le_normalizer hLK).mp hn
  have hInducing := (Induction.nontrivial_fixedVectors_smoothInduced_iff (parabolic p)
    (inducingRepresentation (decomposition p) (isClosed_radical p) A) L.1 L.2 K.toSubgroup
    hN (hfactor p)).mp h
  exact ne_bot_of_le_ne_bot (Submodule.nontrivial_iff_ne_bot.mp hInducing)
    (inducing_fixedVectors_le_leviLevel p L A)

/-- The forward comparison and the adapted-level equivalence in the
semistandard special-compact fixed-vector statement. -/
theorem rationalSemistandardSpecialCompactFixedComparison (ν : cocharacterLattice S)
    (K : OpenSubgroup (rationalPoints G)) :
    RationalSemistandardSpecialCompactFixedComparisonStatement.{u, uV} (i := i) ν K := by
  intro _ _ _ _ _ hfactor
  refine ⟨rationalSemistandardNormalLevelFixedComparison_of_factorization K hfactor, ?_⟩
  intro p L hLK hn hp A
  have hN := (Subgroup.normal_subgroupOf_iff_le_normalizer hLK).mp hn
  have hproj (q : parabolic p) (hq : (q : rationalPoints G) ∈ L.toSubgroup) :
      ((decomposition p).projection q : rationalPoints G) ∈ L.toSubgroup := by
    have hmem := Subgroup.mem_map_of_mem (decomposition p).projection
      (show q ∈ L.toSubgroup.comap (parabolic p).subtype from hq)
    rwa [hp] at hmem
  simpa only [Submodule.nontrivial_iff_ne_bot, leviLevel] using
    nontrivial_fixedVectors_normalizedInduction_iff (decomposition p) (isClosed_radical p)
      (isClosed_parabolic p) L.1 L.2 hproj K.toSubgroup hN (hfactor p) A

end Langlands.HarishChandraSchwartz
