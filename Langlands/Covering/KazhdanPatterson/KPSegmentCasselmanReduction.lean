import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Jacquet.CharacterTwistEquiv

/-! # The Jacquet spectral test for a covered segment cosocle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u v w

section Polynomial

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Module.End ℂ V}

/-- In the zero module the constant polynomial one annihilates every vector. -/
theorem hasStrictLocalSpectrum_of_subsingleton [Subsingleton V] :
    HasStrictLocalSpectrum A := by
  intro v
  refine ⟨1, Polynomial.monic_one, ?_, Subsingleton.elim _ _⟩
  intro a ha
  simp [Polynomial.IsRoot] at ha

/-- A scalar of norm less than one supplies a linear annihilating polynomial. -/
theorem hasStrictLocalSpectrum_of_scalar (a : ℂ) (ha : ‖a‖ < 1)
    (hA : ∀ v, A v = a • v) : HasStrictLocalSpectrum A := by
  intro v
  refine ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C a, ?_, ?_⟩
  · intro b hb
    change (Polynomial.X - Polynomial.C a).eval b = 0 at hb
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hb
    simpa only [sub_eq_zero.mp hb] using ha
  · simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, hA, sub_self]

variable {G : Type*} [Group G]
  {W : Type v} [AddCommGroup W] [Module ℂ W]
  {X : Type w} [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G X}

/-- Strict local spectrum is preserved in an extension: multiply the annihilating
polynomial of the image vector by one for the resulting vector in the kernel. -/
theorem hasStrictLocalSpectrum_of_exact (z : G) (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ)
    (he : f.toLinearMap.range = g.toLinearMap.ker)
    (hρ : HasStrictLocalSpectrum (ρ z)) (hτ : HasStrictLocalSpectrum (τ z)) :
    HasStrictLocalSpectrum (σ z) := by
  intro x
  obtain ⟨q, hq, hqr, hqx⟩ := hτ (g x)
  have hit : Polynomial.aeval (σ z) q x ∈ g.toLinearMap.ker := by
    rw [LinearMap.mem_ker]
    exact (CentralEigenspaceSplitting.intertwining_aeval g z q x).trans hqx
  rw [← he] at hit
  obtain ⟨y, hy⟩ := hit
  obtain ⟨p, hp, hpr, hpy⟩ := hρ y
  refine ⟨p * q, hp.mul hq, ?_, ?_⟩
  · intro a ha
    change (p * q).eval a = 0 at ha
    rw [Polynomial.eval_mul, mul_eq_zero] at ha
    exact ha.elim (hpr a) (hqr a)
  · rw [map_mul, Module.End.mul_apply, ← hy]
    change Polynomial.aeval (σ z) p (f y) = 0
    rw [← CentralEigenspaceSplitting.intertwining_aeval f z p y, hpy, map_zero]

/-- The strict test is unchanged by identifying the representations through an intertwiner. -/
theorem hasStrictLocalSpectrum_of_equiv (e : ρ.Equiv σ) (z : G)
    (hσ : HasStrictLocalSpectrum (σ z)) : HasStrictLocalSpectrum (ρ z) := by
  intro v
  obtain ⟨p, hp, hroot, hzero⟩ := hσ (e v)
  refine ⟨p, hp, hroot, e.toLinearEquiv.injective ?_⟩
  change e.toIntertwiningMap (Polynomial.aeval (ρ z) p v) = e.toIntertwiningMap 0
  rw [CentralEigenspaceSplitting.intertwining_aeval e.toIntertwiningMap z p v, map_zero]
  exact hzero

end Polynomial

section JacquetTwist

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- In the normalized Jacquet module a real determinant twist restricts to
the covered Levi. The radical has determinant one. -/
def kpNormalizedJacquet_realPowerTwistEquiv
    (B : BlockShape r) (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) (s : ℝ) :
    letI := D.topology
    (((kpNormalizedJacquet σ D hn ε B).obj
      ((kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
        (projection_inl σ) ε s).obj π)).obj.representation).Equiv
      (Langlands.twist ((kpRealPowerCharacter (projection σ) s).comp (leviPreimage B σ).subtype)
        ((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  let θ := trivialRadicalCharacter T
  let χ := kpRealPowerCharacter (projection σ) s
  have hχU : T.U ≤ χ.ker := by
    intro x hx
    change χ x = 1
    apply Units.ext
    rw [coe_kpRealPowerCharacter,
      det_projection_eq_one_of_mem_kpRadical σ D hn B hx, Units.val_one, map_one, Real.one_rpow]
    norm_num
  let ρ := π.obj.representation
  change (θ.localizedAction (Langlands.twist χ ρ)).Equiv
    (Langlands.twist (χ.comp T.M.subtype) (θ.localizedAction ρ))
  exact (twistEquiv T.inverseHalfModulus
    (Jacquet.Localization.trivialEquiv (Langlands.twist χ ρ) T.U T.M T.normalizes)).trans
      ((Jacquet.twistActionTwistEquiv ρ T.U T.M T.normalizes χ hχU T.inverseHalfModulus).trans
        (twistEquiv (χ.comp T.M.subtype)
          (twistEquiv T.inverseHalfModulus
            (Jacquet.Localization.trivialEquiv ρ T.U T.M T.normalizes).symm)))

/-- The maximal Jacquet spectral test after each real determinant twist that
has unitary central action. -/
def HasStrictUnitaryKPJacquetSpectra (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  ∀ s : ℝ,
    let πs := (kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection
      (projection_inl σ) ε s).obj π
    Nonempty (UnitaryCentralCharacter πs.obj.representation) →
    HasStrictKPMaximalJacquetSpectra σ D hn ε πs

end JacquetTwist

section Head

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

variable {Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε}
  {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {L : letI := (D Δ.degree).topology
    GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε}

/-- A segment head can be unitarized through its specified central character. -/
theorem IsKPSegmentHead.exists_kpRealPower_unitaryCentralCharacter
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    letI := (D Δ.degree).topology
    ∃ s : ℝ, Nonempty (UnitaryCentralCharacter
      (((kpRealPowerTwist (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) (projection ((K Δ.degree).pointwiseMul (determinantTwist H c)))
        (D Δ.degree).continuous_projection (projection_inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε s).obj L).obj.representation)) := by
  let : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension := (D Δ.degree).isTopologicalGroup
  have hact := IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hL
  obtain ⟨m, τ, hτ, hirr, _⟩ := hL
  let : Representation.IsIrreducible L.obj.representation := hirr
  let : Nontrivial L.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension)
      L.obj.representation.asModule
  exact exists_kpRealPowerCharacter_unitaryCentralCharacter ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
    Δ.degree_pos hn L.obj.representation ω (SmoothRep.HasCentralCharacter.isOpen_ker L.obj hact) hact

/-- Central unitarization and the strict maximal-cut test give the
square-integrability predicate on the actual central quotient. -/
theorem IsKPSegmentHead.essentiallySquareIntegrableModuloCenter_of_maximalJacquet
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hsuff : KPCasselmanSufficiencyStatement.{u, u})
    (hstrict : HasStrictUnitaryKPJacquetSpectra ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε L) :
    letI := (D Δ.degree).topology
    letI := (D Δ.degree).isTopologicalGroup
    let Q := ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension ⧸ Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      L.obj.IsEssentiallySquareIntegrableModuloCenter μ := by
  let σ := (K Δ.degree).pointwiseMul (determinantTwist H c)
  let T := D Δ.degree
  let : TopologicalSpace σ.Extension := T.topology
  let : IsTopologicalGroup σ.Extension := T.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  change ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
    L.obj.IsEssentiallySquareIntegrableModuloCenter μ
  intro μ _
  obtain ⟨s, hs⟩ := IsKPSegmentHead.exists_kpRealPower_unitaryCentralCharacter
    hn hA K H c D ε hL
  let πs := (kpRealPowerTwist (inl σ) (projection σ) T.continuous_projection
    (projection_inl σ) ε s).obj L
  let χ := kpRealPowerCharacter (projection σ) s
  have hχ := isOpen_ker_kpRealPowerCharacter (projection σ) T.continuous_projection s
  exact ⟨χ, hχ, hsuff F Δ.degree n Δ.degree_pos hn σ T ε πs μ hs (hstrict s hs)⟩

end Head

end Langlands.KazhdanPatterson
