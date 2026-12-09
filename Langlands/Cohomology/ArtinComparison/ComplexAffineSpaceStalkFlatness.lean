import Langlands.Cohomology.ArtinComparison.ComplexAffineSpacePolynomialRelations
import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization

/-! # Flatness of complex analytification on affine space -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace Langlands.Cohomology.ArtinComparison

/-- Polynomial relations generate relations on the holomorphic stalk, which is flat first over
the global coordinate ring and hence over its localization at the scheme point. -/
theorem complexAnalytification_isFlat_complexAffineSpace
    (hNS : ClosedImmersionVanishingGermsStatement) (n : ℕ) :
    IsFlat (complexAnalytificationMap (complexAffineSpace n)) := by
  intro x
  let e := complexAffineSpacePointEquiv n
  obtain ⟨z, rfl⟩ := e.surjective x
  let X := complexAffineSpace n
  let x := e z
  let xTop : (⊤ : X.left.Opens) := ⟨complexPointToScheme X x, trivial⟩
  let S : Type := Γ(X.left, ⊤)
  let R : Type := X.left.presheaf.stalk xTop.val
  let M : Type := (complexHolomorphicPresheaf X).stalk x
  let h : R →+* M := ((complexAnalytificationMap X).hom.stalkMap x).hom
  change h.Flat
  let : Algebra S R := TopCat.Presheaf.algebra_section_stalk X.left.presheaf xTop
  let : Algebra R M := h.toAlgebra
  let : Algebra S M := Algebra.compHom M (algebraMap S R)
  have : IsScalarTower S R M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p := (isAffineOpen_top X.left).primeIdealOf xTop
  have : IsLocalization p.asIdeal.primeCompl R :=
    (isAffineOpen_top X.left).isLocalization_stalk xTop
  apply (Module.flat_iff_of_isLocalization R p.asIdeal.primeCompl M).mpr
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l a w hr
  let coord : S ≃+* MvPolynomial (Fin n) ℂ := (complexAffineSpaceCoordinates n).toRingEquiv
  let value : S → complexPoints X → ℂ := complexLocalValue X ⊤
  let E : M →+* Germ (𝓝 x) ℂ := complexHolomorphicStalkToGerm x
  let ι := Germ.coeRingHom (R := ℂ) (𝓝 x)
  have hscalar (s : S) (m : M) : E (s • m) = ι (value s) * E m := by
    change E (h ((X.left.presheaf.germ ⊤ xTop.val xTop.property) s) * m) = _
    rw [map_mul]
    have hx : x ∈ complexZariskiOpen X ⊤ := xTop.property
    exact congrArg (· * E m)
      (complexHolomorphicStalkToGerm_analytification x hx s)
  have hval (s : S) (y : complexPoints X) :
      value s y = MvPolynomial.aeval (e.symm y) (coord s) := by
    change complexLocalValue X ⊤ s y =
      MvPolynomial.aeval (e.symm y) (complexAffineSpaceCoordinates n s)
    simpa only [show complexAffineSpacePointEquiv n (e.symm y) = y from e.apply_symm_apply y]
      using complexLocalValue_complexAffineSpace_top (e.symm y) s
  choose F hF hEF using fun i => exists_isComplexAnalyticAt_stalkToGerm (x := x) (w i)
  change ∀ i, E (w i) = ι (F i) at hEF
  let f := fun i u => F i (e u)
  have hf (i : Fin l) : AnalyticAt ℂ (f i) z :=
    isComplexAnalyticAt_complexAffineSpace_iff.mp (hF i)
  have hrelG : (∑ i, value (a i) * F i) =ᶠ[𝓝 x] 0 := by
    apply Germ.coe_eq.mp
    change ι (∑ i, value (a i) * F i) = ι 0
    simpa only [map_sum, map_mul, map_zero, hscalar, hEF] using congrArg E hr
  have hT : Tendsto e (𝓝 z) (𝓝 x) := e.continuous.continuousAt
  have hrel : ∀ᶠ u in 𝓝 z, ∑ i, MvPolynomial.aeval u (coord (a i)) * f i u = 0 := by
    filter_upwards [hT.eventually hrelG] with u hu
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, hval, e.symm_apply_apply, f]
      using hu
  obtain ⟨m, C, g, hC, hg, heq⟩ :=
    exists_polynomial_relations_of_analytic_relation hNS (fun i => coord (a i)) f hf hrel
  let G := fun k y => g k (e.symm y)
  have hG (k : Fin m) : IsComplexAnalyticAt (G k) x := by
    apply isComplexAnalyticAt_complexAffineSpace_iff.mpr
    change AnalyticAt ℂ (fun u => g k (e.symm (e u))) z
    simpa only [e.symm_apply_apply] using hg k
  choose b hb using fun k => (hG k).exists_stalkToGerm
  change ∀ k, E (b k) = ι (G k) at hb
  refine ⟨m, fun i k => coord.symm (C k i), b, ?_, ?_⟩
  · intro i
    have hT' : Tendsto e.symm (𝓝 x) (𝓝 z) := by
      have ht : Tendsto e.symm (𝓝 x) (𝓝 (e.symm x)) := e.symm.continuous.continuousAt
      simpa only [x, e.symm_apply_apply] using ht
    have heq' : F i =ᶠ[𝓝 x] ∑ k, value (coord.symm (C k i)) * G k := by
      filter_upwards [hT'.eventually heq] with y hy
      simp only [Finset.sum_apply, Pi.mul_apply, hval, RingEquiv.apply_symm_apply, G]
      simpa only [f, e.apply_symm_apply, mul_comm] using hy i
    apply complexHolomorphicStalkToGerm_injective x
    change E (w i) = E (∑ k, coord.symm (C k i) • b k)
    have heqG := Germ.coe_eq.mpr heq'
    change ι (F i) = ι (∑ k, value (coord.symm (C k i)) * G k) at heqG
    simpa only [map_sum, hscalar, hEF, hb, map_mul] using heqG
  · intro k
    apply coord.injective
    change coord (∑ i, a i * coord.symm (C k i)) = coord 0
    simpa only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero] using hC k

end Langlands.Cohomology.ArtinComparison
