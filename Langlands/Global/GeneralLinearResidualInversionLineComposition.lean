import Langlands.Global.GeneralLinearResidualAdjacentCharts
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction

/-! # Composition of strip estimates on common inversion lines -/
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.ComplexAnalysis BlockShape
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ} {B : BlockShape n} {π : Blocks F B}
  {σ τ : Equiv.Perm (Fin B.length)}
  {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
  {s : ℂ → Fin B.length → ℂ}

/-- A fixed finite list of vectors with scalar coefficients admitting strip quotients. -/
def HasStripQuotientExpansion {V : Type*} [AddCommGroup V] [Module ℂ V] (u : ℂ → V) : Prop :=
  ∃ (d : ℕ) (c : Fin d → ℂ → ℂ) (w : Fin d → V), (∀ i, HasStripQuotientExtension (c i)) ∧
    ∀ z, u z = ∑ i, c i z • w i

/-- Admissibility allows the coefficients of a finite expansion to be taken from the
compact evaluations themselves. -/
theorem HasInversionLineGrowth.exists_sum (hg : HasInversionLineGrowth σ π P)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    (hs : IsCommonInversionLine σ s) (f : inducedKFinite π 0) :
    HasStripQuotientExpansion (fun z => P.flatValue (s z) f) := by
  classical
  let ρ := permutedBlocks σ π
  let C := permutedShape B σ
  let u (z : ℂ) := P.flatValue (s z) f
  obtain ⟨V, hVfin, hV⟩ := exists_finiteDimensional_compactRestriction_family
    (compactPictureParameterIndependenceFor F) inducedAdmissibilityFor π ρ hadm s
    (fun z => permutedParameter σ (s z)) (fun z => P.value (s z)) 0 f
  have hu (z : ℂ) : compactRestriction (u z) ∈ V := by
    simp only [u, MeromorphicFamily.flatValue, LinearMap.comp_apply, compactRestriction_flatTransport]
    exact hV z _ (compactRestriction_flatTransport _ _ _ _ _)
  let e := LinearEquiv.curry ℂ ℂ (unitaryCompact F n) (C.Levi F)
  let R := e.symm.toLinearMap.comp (compactRestriction (π := ρ) (s := 0))
  have hR : Function.Injective R := e.symm.injective.comp (compactRestriction_injective 0)
  obtain ⟨L, hL⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hR)
  let W := V.map e.symm.toLinearMap
  have : FiniteDimensional ℂ W := inferInstance
  obtain ⟨d, p, b, _, _, hb⟩ := exists_evaluationCoordinates W
  refine ⟨d, fun i z => R (u z) (p i), fun i => L (b i),
    fun i => hg s hs f (p i).1 (p i).2, fun z => ?_⟩
  have hw : R (u z) ∈ W := Submodule.mem_map_of_mem (hu z)
  have hexp := congrArg L (hb _ hw)
  have hleft : L (R (u z)) = u z := LinearMap.congr_fun hL _
  rw [hleft, map_sum] at hexp
  simpa only [map_smul] using hexp

/-- A reduced product splits the constraints on the common inversion parameter. -/
theorem IsCommonInversionLine.split (hs : IsCommonInversionLine (τ * σ) s)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    IsCommonInversionLine σ s ∧
      IsCommonInversionLine τ (fun z => permutedParameter (B := B) σ (s z)) := by
  obtain ⟨hinv, _⟩ := permutationInversions_mul_of_length_additive τ σ hlen
  constructor
  · intro z ij hij
    exact hs z ij (hinv.symm ▸ Finset.mem_union_left _ hij)
  · intro z ab hab
    apply hs z (σ⁻¹ ab.1, σ⁻¹ ab.2)
    rw [hinv]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)

variable [MeasurableSpace F] {μ : AdditiveHaarMeasure F}

/-- On a common inversion line the individual convergence conditions have a single bound. -/
theorem IsUnnormalizedPresentation.on_inversionLine (hP : IsUnnormalizedPresentation μ σ π P)
    (hs : IsCommonInversionLine σ s) :
    ∃ a : ℝ, ∀ z : ℂ, a < z.re → P.IsRegularAt (s z) ∧
      IsIntertwiningIntegral μ σ π (s z) (P.value (s z)) := by
  obtain ⟨a, ha⟩ := hP
  refine ⟨a, fun z hz => ha _ fun ij hij => ?_⟩
  rwa [hs z ij hij]

omit [MeasurableSpace F] in
private theorem flatTransport_return (t : Fin B.length → ℂ) (v : inducedKFinite π t) :
    flatTransport (compactPictureParameterIndependenceFor F) π 0 t
      (flatTransport (compactPictureParameterIndependenceFor F) π t 0 v) = v := by
  apply compactRestriction_injective t
  rw [compactRestriction_flatTransport, compactRestriction_flatTransport]

/-- Strip growth for a length-additive product of two standard integrals. -/
theorem HasInversionLineGrowth.comp [BorelSpace F]
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hg : HasInversionLineGrowth σ π P)
    (hq : HasInversionLineGrowth (B := permutedShape B σ) τ (permutedBlocks σ π) Q)
    (hP : IsUnnormalizedPresentation μ σ π P)
    (hQ : IsUnnormalizedPresentation (B := permutedShape B σ) μ τ (permutedBlocks σ π) Q)
    (hR : IsUnnormalizedPresentation μ (τ * σ) π R)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    HasInversionLineGrowth (τ * σ) π R := by
  intro s hs f k m
  obtain ⟨h₁, h₂⟩ := hs.split (B := B) hlen
  obtain ⟨a, ha⟩ := hP.on_inversionLine h₁
  obtain ⟨b, hb⟩ := hQ.on_inversionLine h₂
  obtain ⟨r, hr⟩ := hR.on_inversionLine hs
  obtain ⟨d, c, w, hc, he⟩ := hg.exists_sum hadm h₁ f
  let t := fun z => permutedParameter (B := B) σ (s z)
  let x (i : Fin d) (z : ℂ) := c i z * compactRestriction (Q.flatValue (t z) (w i)) k m
  have hx (i : Fin d) (_ : i ∈ Finset.univ) : HasStripQuotientExtension (x i) :=
    (hc i).mul (hq t h₂ (w i) k m)
  refine (HasStripQuotientExtension.sum _ hx).congr (max (max a b) r) fun z hz => ?_
  obtain ⟨hab, hrz⟩ := max_lt_iff.mp hz
  obtain ⟨haz, hbz⟩ := max_lt_iff.mp hab
  have hRz := (hr z hrz).2
  have hcomp := IsIntertwiningIntegral.compPermuted (σ := σ) (τ := τ) hlen
    (ha z haz).2 (hb z hbz).2 (fun v g => (hRz v g).1)
  have heq : R.flatValue (s z) f = Q.flatValue (t z) (P.flatValue (s z) f) := by
    simp only [MeromorphicFamily.flatValue, LinearMap.comp_apply]
    rw [isIntertwiningIntegral_unique hRz hcomp]
    let v := (P.value (s z)).val (flatTransport (compactPictureParameterIndependenceFor F) π 0 (s z) f)
    let L := flatTransport (compactPictureParameterIndependenceFor F)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (t z)) 0 ∘ₗ (Q.value (t z)).val
    exact congrArg L (flatTransport_return (t z) v).symm
  let E := chartEval (B := permutedShape B (τ * σ)) k m ∘ₗ
    compactRestriction (π := permutedBlocks (τ * σ) π) (s := 0)
  have h := congrArg (E ∘ₗ Q.flatValue (t z)) (he z)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h.symm.trans (congrArg E heq.symm)

open private identityIntegral from
  Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-- The empty inversion set gives a constant compact evaluation even for arbitrary lines. -/
theorem one_inversionLineGrowth
    {P : MeromorphicFamily π (permutedBlocks 1 π) id (permutedParameter 1)}
    (hP : IsUnnormalizedPresentation μ 1 π P) : HasInversionLineGrowth 1 π P := by
  intro s hs f k m
  obtain ⟨a, ha⟩ := hP.on_inversionLine hs
  refine (HasStripQuotientExtension.const (compactRestriction f k m)).congr a fun z hz => ?_
  let v := flatTransport (compactPictureParameterIndependenceFor F) π 0 (s z) f
  have hv : (P.value (s z)).val v = v := by
    apply Subtype.ext
    funext g
    exact ((ha z hz).2 v g).2.symm.trans (identityIntegral (B := B) μ v g).2
  have hflat : P.flatValue (s z) f = f := by
    apply compactRestriction_injective (π := π) 0
    exact (compactRestriction_flatTransport _ (permutedBlocks 1 π) _ _ _).trans
      ((congrArg (compactRestriction (π := π) (s := s z)) hv).trans
        (compactRestriction_flatTransport _ _ _ _ _))
  exact congrArg (fun u : inducedKFinite π 0 => compactRestriction u k m) hflat.symm

/-- Growth for all principal series by induction on the inversion count. -/
theorem singleton_inversionLineGrowth_of_adjacent [BorelSpace F]
    (hex : PrincipalSeriesPresentationExistenceFor F)
    (hadj : ∀ (π : Blocks F (singletons n)), (∀ a, (π a).IsIrreducibleAdmissible) →
      ∀ i j : Fin n, j.val = i.val + 1 → ∀ P, IsUnnormalizedPresentation μ (Equiv.swap i j) π P →
        HasInversionLineGrowth (Equiv.swap i j) π P)
    (σ : Equiv.Perm (Fin n)) (π : Blocks F (singletons n))
    (hπ : ∀ a, (π a).IsIrreducibleAdmissible) :
    ∀ P, IsUnnormalizedPresentation μ σ π P → HasInversionLineGrowth σ π P := by
  suffices h : ∀ k (σ : Equiv.Perm (Fin n)), permutationInversionCount n σ = k →
      ∀ π : Blocks F (singletons n), (∀ a, (π a).IsIrreducibleAdmissible) →
      ∀ P, IsUnnormalizedPresentation μ σ π P → HasInversionLineGrowth σ π P from h _ σ rfl π hπ
  clear σ π hπ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ hk π hπ
    by_cases hσ : σ = 1
    · subst σ
      exact fun _ hP => one_inversionLineGrowth hP
    have hd : ∃ i j : Fin n, i.val + 1 = j.val ∧ σ j < σ i := by
      cases n with
      | zero => exact (hσ (Subsingleton.elim _ _)).elim
      | succ _ => exact PositiveSpherical.exists_descent hσ
    obtain ⟨i, j, hij, hd⟩ := hd
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount n (σ * τ) + 1 = permutationInversionCount n σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount n ((σ * τ) * τ) =
        permutationInversionCount n (σ * τ) + permutationInversionCount n τ := by
      rw [hprod, show permutationInversionCount n τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    let ρ : Blocks F (singletons n) := fun a => π (τ⁻¹ a)
    have hρ : ∀ a, (ρ a).IsIrreducibleAdmissible := fun a => hπ (τ⁻¹ a)
    obtain ⟨P, hP⟩ := hex μ n (singletons n) (fun _ => rfl) π hπ τ
    obtain ⟨Q, hQ⟩ := hex μ n (singletons n) (fun _ => rfl) ρ hρ (σ * τ)
    have hg := hadj π hπ i j hij.symm P hP
    have hq := ih _ (by omega) (σ * τ) rfl ρ hρ Q hQ
    rw [← hprod]
    intro R hR
    exact HasInversionLineGrowth.comp (π := π) (B := singletons n) (μ := μ) (σ := τ)
      (τ := σ * τ) (P := P) (Q := Q) (R := R) hg hq hP hQ hR (fun a => (hρ a).2) hlen

/-- Real principal series on a common inversion line. -/
theorem real_singleton_inversionLineGrowth {μ : AdditiveHaarMeasure ℝ}
    (σ : Equiv.Perm (Fin n)) (π : Blocks ℝ (singletons n))
    (hπ : ∀ a, (π a).IsIrreducibleAdmissible) :
    ∀ P, IsUnnormalizedPresentation μ σ π P → HasInversionLineGrowth σ π P :=
  singleton_inversionLineGrowth_of_adjacent principalSeriesPresentationExistence_real
    (fun _ h _ _ hij _ => real_adjacent_inversionLineGrowth h hij) σ π hπ

/-- Complex principal series on a common inversion line. -/
theorem complex_singleton_inversionLineGrowth {μ : AdditiveHaarMeasure ℂ}
    (σ : Equiv.Perm (Fin n)) (π : Blocks ℂ (singletons n))
    (hπ : ∀ a, (π a).IsIrreducibleAdmissible) :
    ∀ P, IsUnnormalizedPresentation μ σ π P → HasInversionLineGrowth σ π P :=
  singleton_inversionLineGrowth_of_adjacent principalSeriesPresentationExistence_complex
    (fun _ h _ _ hij _ => complex_adjacent_inversionLineGrowth h hij) σ π hπ

end Langlands.NormalizedIntertwining.Archimedean
