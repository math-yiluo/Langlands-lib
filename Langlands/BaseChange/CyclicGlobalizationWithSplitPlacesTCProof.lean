import Langlands.BaseChange.CyclicGlobalizationWithSplitPlacesTCStatement
import Langlands.BaseChange.DistinguishedCompletionGlobalization
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Arithmetic.TotallyComplexGaloisRealization
import Langlands.TraceFormula.CyclicFieldGlobalizationProof

/-! # Totally complex cyclic globalization with two split finite places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain TraceFormula
open scoped NumberField FiniteExtension

universe u v

set_option maxHeartbeats 3000000 in
/-- The totally complex Galois realization gives the distinguished pair, and
identity Frobenius gives the two other split finite places. -/
theorem cyclicGlobalizationWithSplitPlacesTC : CyclicGlobalizationWithSplitPlacesTCStatement.{u, v} := by
  classical
  intro F fF _ topologyF _ _ E fE _ topologyE _ aFE _ σ l hcyc
  have : FiniteDimensional F E := hcyc.1
  have : IsGalois F E := hcyc.isGalois
  let p := CharZeroLocalField.residueChar F
  have : Fact p.Prime := CharZeroLocalField.fact_residueChar_prime F
  let : Algebra (Padic p) F := CharZeroLocalField.padicAlgebra F
  have : FiniteDimensional (Padic p) F := CharZeroLocalField.finiteDimensional F
  let : Algebra (Padic p) E := ((algebraMap F E).comp (algebraMap (Padic p) F)).toAlgebra
  have : IsScalarTower (Padic p) F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (Padic p) E := FiniteDimensional.trans (Padic p) F E
  let Fp := PadicField.ofField (p := p) F
  let Ep := PadicField.ofField (p := p) E
  have : IsModuleTopology (Padic p) F := CharZeroLocalField.isModuleTopology F
  have : T2Space F := HarmonicAnalysis.GeneralLocalField.t2Space F
  let coordinates := (Module.finBasis F E).equivFun
  have : T2Space E := T2Space.of_injective_continuous coordinates.injective
    (IsModuleTopology.continuous_of_linearMap coordinates.toLinearMap)
  have : ContinuousSMul (Padic p) E := continuousSMul_of_algebraMap _ _
    ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)).comp
      (CharZeroLocalField.continuous_padicEmbedding F))
  have : IsModuleTopology (Padic p) E := isModuleTopologyOfFiniteDimensional
  have hFtop : topologyF = Fp.canonicalTopology := eq_moduleTopology (Padic p) F
  have hEtop : topologyE = Ep.canonicalTopology := eq_moduleTopology (Padic p) E
  have realization := @FieldRealization.totallyComplexGaloisRealization p inferInstance Fp Ep
    (inferInstance : Algebra F E) (inferInstance : IsScalarTower (Padic p) F E)
    (inferInstance : IsGalois F E)
  dsimp only [Fp, Ep, PadicField.ofField] at realization
  obtain ⟨K, L, fK, fL, nK, nL, aKL, gKL, complexK, hdegree,
    p₀, q₀, φ, η, θ, hq₀, hunique, hφ, hφinv, hη, hηinv, hbase, haction⟩ := realization
  let : Field K := fK
  let : Field L := fL
  have : NumberField K := nK
  have : NumberField L := nL
  let : Algebra K L := aKL
  have : IsGalois K L := gKL
  have : NumberField.IsTotallyComplex K := complexK
  have : q₀.asIdeal.LiesOver p₀.asIdeal := hq₀
  change p₀.adicCompletion K ≃+* F at φ
  change q₀.adicCompletion L ≃+* E at η
  change (L ≃ₐ[K] L) ≃* (E ≃ₐ[F] E) at θ
  let σ₀ : L ≃ₐ[K] L := θ.symm σ
  have hord : orderOf σ₀ = l :=
    (orderOf_injective θ.symm.toMonoidHom θ.symm.injective σ).trans hcyc.2.2.2.1
  have hdeg : Module.finrank K L = l := hdegree.trans hcyc.2.1
  have hcard : orderOf σ₀ = Nat.card (L ≃ₐ[K] L) := by
    rw [hord, IsGalois.card_aut_eq_finrank, hdeg]
  have hgen : Subgroup.zpowers σ₀ = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers σ₀).trans hcard)
  have hcyc₀ : IsCyclicAlgebra σ₀ l := by
    refine ⟨inferInstance, hdeg, inferInstance, hord, fun x hx => ?_⟩
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro τ
    exact smul_eq_self_of_mem_zpowers (by rw [hgen]; trivial) hx
  have cKL : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_orderOf_eq_card σ₀ hcard
  have hunramified (z : NumberField.InfinitePlace L) : z.IsUnramified K :=
    NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex (z.comap (algebraMap K L))))
  have hφ' : Continuous φ := by
    rw [hFtop]
    exact hφ
  have hφinv' : Continuous φ.symm := by
    rw [hFtop]
    exact hφinv
  have hη' : Continuous η := by
    rw [hEtop]
    exact hη
  have hηinv' : Continuous η.symm := by
    rw [hEtop]
    exact hηinv
  have hσ (x : L) : σ (η (algebraMap L (q₀.adicCompletion L) x)) =
      η (algebraMap L (q₀.adicCompletion L) (σ₀ x)) := by
    have hθ : θ σ₀ = σ := θ.apply_symm_apply σ
    rw [← hθ]
    exact haction σ₀ x
  obtain ⟨ψ, hψbase, hψaction, hψcont⟩ :=
    equivariant_tensor_comparison p₀ q₀ hunique φ η hφ' hη' hηinv' hbase σ₀ σ hσ
  obtain ⟨w, hw, -, b, hb, hbinv, hscalar, haction⟩ :=
    @distinguishedCompletionGlobalization.{u, v} K L fK fL nK nL aKL gKL p₀ σ₀
      F E fF fE aFE topologyF topologyE σ φ ψ hφ' hφinv' hψbase hψaction hψcont
  obtain ⟨v₁, hv₁, -, hs₁⟩ := exists_cyclicShiftSplit_finite σ₀ l hcyc₀ {p₀} 0
  obtain ⟨v₂, hv₂, -, hs₂⟩ := exists_cyclicShiftSplit_finite σ₀ l hcyc₀ {p₀, v₁} 0
  have h₁ : v₁ ≠ p₀ := by simpa only [Finset.mem_singleton] using hv₁
  have h₂ : v₂ ≠ p₀ := fun h => hv₂ (by simp [h])
  have h₁₂ : v₁ ≠ v₂ := fun h => hv₂ (by simp [← h])
  exact ⟨K, L, fK, nK, fL, nL, aKL, gKL, cKL,
    compactSpace_adeleQuotient K, compactSpace_adeleQuotient L, complexK,
    σ₀, hcyc₀, fun z => cyclicShiftSplit_infinite hunramified z σ₀ l hcyc₀,
    p₀, w, hw, φ.symm, b, hφinv', hφ', hb, hbinv, hscalar, haction,
    v₁, v₂, h₁, h₂, h₁₂, hs₁, hs₂⟩

end Langlands.BaseChange
