import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawa
import Langlands.BaseChange.Unitary.UnramifiedUniformIntertwinerContinuation
import Langlands.BaseChange.Unitary.UnramifiedUniformIntertwinerCocycle
import Langlands.BaseChange.Unitary.UnramifiedUniformCommutingAlgebraSpan
import Langlands.BaseChange.Unitary.UnramifiedUniformRankOneScalarTest
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerExistence
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerProduct
import Langlands.BaseChange.Unitary.UnramifiedCommutingAlgebraSpan
import Langlands.BaseChange.Unitary.UnramifiedRankOneScalarTest

/-! # Normalized self-intertwiners from their uniform normalization -/

noncomputable section

open Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Under the Iwasawa decomposition `G = P K`, a vector of the principal series is determined by
its values on the level. -/
theorem principalSeries_eq_of_eval_level
    (hI : ∀ g : G, ∃ p ∈ B.borel.P, ∃ κ ∈ B.level.subgroup, p * κ = g)
    {χ : B.UnramifiedCharacter} {f f' : B.principalSeries χ}
    (h : ∀ κ : B.level.subgroup, B.eval χ f κ = B.eval χ f' κ) : f = f' := by
  have hall : ∀ g : G, B.eval χ f g = B.eval χ f' g := by
    intro g
    obtain ⟨p, hp, κ, hκ, rfl⟩ := hI g
    have h1 := B.trivialRadical.normalizedInductionFunctor_covariant_P
      χ.smoothCharacter.toSmoothRep f ⟨p, hp⟩ κ
    have h2 := B.trivialRadical.normalizedInductionFunctor_covariant_P
      χ.smoothCharacter.toSmoothRep f' ⟨p, hp⟩ κ
    have h3 : B.eval χ f κ = B.eval χ f' κ := h ⟨κ, hκ⟩
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun v => _ • (SmoothRep.representation χ.smoothCharacter.toSmoothRep
      (B.borel.projection ⟨p, hp⟩)) v) h3
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact hall g

/-- Under the Iwasawa decomposition, a normalized self-intertwiner equals every self-intertwiner
for the same Weyl element that is normalized along every admissible deformation. -/
theorem eq_of_isNormalizedSelfIntertwiner_of_isUniformly
    (hI : ∀ g : G, ∃ p ∈ B.borel.P, ∃ κ ∈ B.level.subgroup, p * κ = g)
    {χ : B.UnramifiedCharacter} {w : B.W} {A A' : Endomorphism χ}
    (hA : IsNormalizedSelfIntertwiner R χ w A)
    (hA' : IsUniformlyNormalizedSelfIntertwiner R χ w A') : A = A' := by
  obtain ⟨n, ν, hn, hν, hA⟩ := hA
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level hI
  intro κ
  obtain ⟨fs, hflat, -, hlim⟩ := hA f
  exact tendsto_nhds_unique (hlim κ) ((hA'.2 n ν hn hν f fs hflat).2 κ)

/-- Under the Iwasawa decomposition and the continuation theorem, every normalized
self-intertwiner for an element of the stabilizer is normalized along every admissible
deformation. -/
theorem isUniformlyNormalized_of_isNormalized {M : RationalBorelModel k B}
    {RM : RationalRootModel M R} (hI : UnramifiedBorelIwasawaDecomposition M)
    (hN : UnramifiedUniformSelfIntertwinerExistence R M RM)
    {χ : B.UnramifiedCharacter} (hχ : χ.IsUnitary) {w : B.W} (hw : w ∈ χ.stabilizer)
    {A : Endomorphism χ} (hA : IsNormalizedSelfIntertwiner R χ w A) :
    IsUniformlyNormalizedSelfIntertwiner R χ w A := by
  obtain ⟨A', hA', -⟩ := hN χ hχ w hw
  rw [eq_of_isNormalizedSelfIntertwiner_of_isUniformly R hI hA hA']
  exact hA'

/-- Existence of normalized self-intertwiners from the continuation theorem. -/
theorem unramifiedNormalizedSelfIntertwinerExistence_of_uniform (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) (hN : UnramifiedUniformSelfIntertwinerExistence R M RM) :
    UnramifiedNormalizedSelfIntertwinerExistence R M RM := by
  intro χ hχ w hw
  obtain ⟨A, hA, hsph⟩ := hN χ hχ w hw
  exact ⟨A, hA.1, hsph⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The stabilizer of an unramified character is closed under multiplication. -/
theorem mul_mem_stabilizer {χ : B.UnramifiedCharacter} {w v : B.W} (hw : w ∈ χ.stabilizer)
    (hv : v ∈ χ.stabilizer) : w * v ∈ χ.stabilizer := by
  change χ.weylCharacter (w * v) = χ.toMonoidHom
  change χ.weylCharacter w = χ.toMonoidHom at hw
  change χ.weylCharacter v = χ.toMonoidHom at hv
  refine MonoidHom.ext fun t => ?_
  have hv' := DFunLike.congr_fun hv (Langlands.Group.RelativeWeyl.torusAction B.borel.M w⁻¹ t)
  have hw' := DFunLike.congr_fun hw t
  simp only [BorelData.UnramifiedCharacter.weylCharacter, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at hv' hw' ⊢
  rw [mul_inv_rev, map_mul, MulAut.mul_apply, hv', hw']

/-- The projective multiplication law, with multiplier one, from the Iwasawa decomposition,
the continuation theorem and the cocycle relation. -/
theorem unramifiedNormalizedSelfIntertwinerProduct_of_uniform (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hN : UnramifiedUniformSelfIntertwinerExistence R M RM)
    (hC : UnramifiedUniformSelfIntertwinerCocycle R M RM) :
    UnramifiedNormalizedSelfIntertwinerProduct R M RM := by
  intro χ hχ w hw v hv A A' A'' hA hA' hA''
  refine ⟨1, ?_⟩
  rw [Units.val_one, one_smul]
  exact hC χ hχ w hw v hv A A' A''
    (isUniformlyNormalized_of_isNormalized R hI hN hχ hw hA)
    (isUniformlyNormalized_of_isNormalized R hI hN hχ hv hA')
    (isUniformlyNormalized_of_isNormalized R hI hN hχ (mul_mem_stabilizer hw hv) hA'')

/-- Harish-Chandra's spanning theorem for normalized self-intertwiners, from the Iwasawa
decomposition, the continuation theorem and the spanning theorem for uniformly normalized
self-intertwiners. -/
theorem unramifiedUnitaryCommutingAlgebraSpan_of_uniform (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hN : UnramifiedUniformSelfIntertwinerExistence R M RM)
    (hH : UnramifiedUniformCommutingAlgebraSpan R M RM) :
    UnramifiedUnitaryCommutingAlgebraSpan R M RM := by
  intro χ hχ A hA
  exact hH χ hχ A fun w hw => isUniformlyNormalized_of_isNormalized R hI hN hχ hw (hA w hw)

/-- The rank-one scalar test for normalized self-intertwiners, from the Iwasawa decomposition,
the continuation theorem and the test for uniformly normalized self-intertwiners. -/
theorem unramifiedRankOneScalarTest_of_uniform (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hN : UnramifiedUniformSelfIntertwinerExistence R M RM)
    (hR : UnramifiedUniformRankOneScalarTest R M RM) :
    UnramifiedRankOneScalarTest R M RM := by
  intro χ hχ i hi A hA
  exact hR χ hχ i hi A (isUniformlyNormalized_of_isNormalized R hI hN hχ hi hA)

end Langlands.BaseChange.Unitary.PrincipalSeries
