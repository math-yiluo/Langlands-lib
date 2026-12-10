import Langlands.Representation.Classification.CommonImageThreshold
import Langlands.Representation.Classification.ComposedOppositeJacquetFunctor
import Langlands.Representation.Classification.OppositeJacquetReciprocity
import Langlands.Representation.Classification.RelativePositiveTotalHeadProof

/-!
# Irreducible images of maps from upper to opposite induction

For an irreducible admissible representation `μ` of a block Levi of `GL_n` whose
inner refined opposite Jacquet module and the composed opposite Jacquet module of
its normalized upper induction contain a test representation `τ` the same positive
number of times, the image of every nonzero intertwiner from the normalized upper
induction of `μ` to its normalized opposite induction is irreducible.
-/

noncomputable section

namespace Langlands.RelativeOppositeImage

open CategoryTheory GeneralLinear Geometric RelativeJacquetMultiplicity Representation

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The normalized upper induction of `μ` as a smooth representation. -/
def upper {n : ℕ} (B : BlockShape n) (μ : Rep.{uW} ℂ (B.Levi F.Carrier)) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear n F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  SmoothRep.of (T.normalizedParabolicInduced B μ.ρ) (T.isSmooth_normalizedParabolicInduced B μ.ρ)

/-- The normalized opposite induction of `μ` as a smooth representation. -/
def opposite {n : ℕ} (B : BlockShape n) (μ : Rep.{uW} ℂ (B.Levi F.Carrier)) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear n F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  SmoothRep.of (T.normalizedOppositeParabolicInduced B μ.ρ)
    (T.isSmooth_normalizedOppositeParabolicInduced B μ.ρ)

/-- Equal positive inner and ambient opposite Jacquet counts make the image of every
nonzero intertwiner from upper to opposite induction irreducible. -/
theorem isIrreducible_image
    {n : ℕ} (hn : 0 < n) (B : BlockShape n) (S : BlockRefinement B)
    (τ : Rep.{uV} ℂ (refinedLevi F.Carrier B S))
    (μ : Rep.{uW} ℂ (B.Levi F.Carrier))
    (hμi : Representation.IsIrreducible μ.ρ) (hμa : letI := T.topology; IsAdmissible μ.ρ)
    (m : ℕ) (hm : 0 < m)
    (hinner : HasJordanHolderMultiplicity (innerJacquet T B S μ) τ m)
    (hambient : HasJordanHolderMultiplicity (ambientJacquet T B S μ) τ m)
    (f : letI := T.topology; upper T B μ ⟶ opposite T B μ) (hf : f ≠ 0) :
    letI := T.topology
    (SmoothRep.image f).IsIrreducible := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup B
  let := hμi
  let J := ComposedOppositeJacquet.functor.{uF, max uF uW} T B S
  have hIa : IsAdmissible (CuspidalJacquetMultiplicity.induced T B μ).ρ :=
    Parabolic.normalizedInductionAdmissibility F T B μ μ.ρ hμa
  refine Classification.isIrreducible_image_of_threshold J
    (ComposedOppositeJacquet.functor_range_subtype_eq_ker_mkQ T B S)
    (upper T B μ) (opposite T B μ) τ m hm hambient ?_ ?_ f hf
  · -- nonzero quotients of the upper induction
    intro P q hq hq0 c hc
    have hPa : IsAdmissible P.representation := by
      apply Unramified.SphericalExistence.isAdmissible_of_surjective ?_
        (SmoothRep.hom q) hq hIa
      intro H
      obtain ⟨K, hK, hKH, -⟩ :=
        B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization T
          (H.isOpen.mem_nhds H.one_mem)
      exact ⟨K, hK, hKH⟩
    have hq0' : SmoothRep.hom q ≠ 0 := by
      intro hz
      apply hq0
      exact congrArg (fun k : (upper T B μ).representation.IntertwiningMap
        P.representation => SmoothRep.ofHom k) hz
    obtain ⟨E, -, -⟩ :=
      Parabolic.normalizedSecondAdjointness.{uF, uW, max uF uW}.1 p F T n hn B
    let i := E μ P.obj hμa hPa (SmoothRep.hom q)
    have hi0 : i ≠ 0 := by
      intro hz
      exact hq0' ((E μ P.obj hμa hPa).injective (hz.trans (map_zero _).symm))
    have hi : Function.Injective i :=
      (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right hi0
    let O := CuspidalJacquetMultiplicity.oppositeJacquet T B P.obj
    have hOa : IsAdmissible O.ρ :=
      Parabolic.isAdmissible_standardOppositeJacquet F T B P P.representation hPa
    have hiq : Function.Injective (T.normalizedRefinedOppositeJacquetMap B S i) :=
      T.normalizedRefinedOppositeJacquetMap_injective B S i hOa.1 hi
    obtain ⟨Etrans, -⟩ :=
      Parabolic.normalizedOppositeRefinementTransitivity p F T n B S P.obj
    let j : (innerJacquet T B S μ).ρ.IntertwiningMap (J.obj P).ρ :=
      Etrans.toIntertwiningMap.comp (T.normalizedRefinedOppositeJacquetMap B S i)
    have hj : Function.Injective j := Etrans.toLinearEquiv.injective.comp hiq
    exact jordanHolderInjectiveMonotonicity ℂ (refinedLevi F.Carrier B S)
      (innerJacquet T B S μ) (J.obj P) τ j hj m c hinner hc
  · -- nonzero subrepresentations of the opposite induction
    intro P k hk hk0 c hc
    have hk0' : SmoothRep.hom k ≠ 0 := by
      intro hz
      apply hk0
      exact congrArg (fun l : P.representation.IntertwiningMap
        (opposite T B μ).representation => SmoothRep.ofHom l) hz
    let R := OppositeSupport.reciprocityEquiv T B P.representation μ.ρ P.isSmooth
    let a := R (SmoothRep.hom k)
    have ha0 : a ≠ 0 := by
      intro hz
      exact hk0' (R.injective (hz.trans (map_zero R).symm))
    have ha : Function.Surjective a :=
      (Representation.IsIrreducible.surjective_or_eq_zero a).resolve_right ha0
    have har : Function.Surjective (T.normalizedRefinedOppositeJacquetMap B S a) := by
      change Function.Surjective (Coinvariants.map _ _
        (Jacquet.restrictMap a (refinedOppositeUnipotent F.Carrier B S)))
      exact coinvariants_map_surjective _ ha
    obtain ⟨Etrans, -⟩ :=
      Parabolic.normalizedOppositeRefinementTransitivity p F T n B S P.obj
    let b : (J.obj P).ρ.IntertwiningMap (innerJacquet T B S μ).ρ :=
      (T.normalizedRefinedOppositeJacquetMap B S a).comp Etrans.symm.toIntertwiningMap
    have hb : Function.Surjective b := har.comp Etrans.symm.surjective
    exact jordanHolderSurjectiveMonotonicity ℂ (refinedLevi F.Carrier B S)
      (J.obj P) (innerJacquet T B S μ) τ b hb c m hc hinner

end Langlands.RelativeOppositeImage
