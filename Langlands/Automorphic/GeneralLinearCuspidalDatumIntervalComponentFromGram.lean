import Langlands.Automorphic.GeneralLinearCuspidalDatumGramClassStatement
import Langlands.Analysis.GramFieldInvariantComponent
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.GeneralLinearResidualIntervalTwistedHecke
import Langlands.Representation.Hecke.FiniteSampling
import Langlands.Representation.Unramified.PrincipalSeriesHecke

/-! # Interval spectral components from the Gram classes of a cuspidal datum of `GL_n`

`generalLinearCuspidalDatumIntervalComponent_of_gramClass` derives
`GeneralLinearCuspidalDatumIntervalComponentStatement` from
`GeneralLinearCuspidalDatumGramClassStatement`. A vector `y` not orthogonal to the packet space
is not orthogonal to the closed span `D` of the family of some class. The invariant Gram
component of that family (`Langlands.Analysis.exists_invariantGramComponent`) is the map `B`:
right translations preserve `Dᗮ`, because they are unitary and preserve `D`; the orthogonal
projection to the vectors fixed by `GL_{r+1}(𝒪_p)` and the standard spherical Hecke operator,
written on fixed vectors as a finite combination of translations
(`Langlands.Hecke.fixedLevelActionSamples_action`), preserve `Dᗮ` as well. The Hecke scalars of
the translated interval parameters are continuous and bounded functions on the interval centre
space (`continuous_standardHeckeScalar_intervalEigenvalues`,
`exists_norm_standardHeckeScalar_intervalEigenvalues_le`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified Langlands.Analysis
open RestrictionSplitCentre Langlands.Global.GeneralLinearResidual

private local instance gramReductionIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance gramReductionLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance gramReductionLocalTopology {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
private local instance gramReductionLocalTopologicalGroup {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance gramReductionLocalMeasurable {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
private local instance gramReductionLocalBorel {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance gramReductionLocalHaar {F : Type} [Field F] [NumberField F]
    (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

section ClosedSpan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator carrying every member of a family into the closed span of the family
carries the whole closed span into itself. -/
theorem map_mem_topologicalClosure_span {α : Type*} (φ : H →L[ℂ] H) (f : α → H)
    (hφ : ∀ n, φ (f n) ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure) {x : H}
    (hx : x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure) :
    φ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
  have hle : (Submodule.span ℂ (Set.range f)).topologicalClosure ≤
      (Submodule.span ℂ (Set.range f)).topologicalClosure.comap (φ : H →ₗ[ℂ] H) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.span ℂ (Set.range f)).isClosed_topologicalClosure.preimage φ.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hφ n
  exact hle hx

end ClosedSpan

section Scalar

variable {k r : ℕ} (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
  (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ)

/-- The Euler polynomial of the translated interval parameters is the product of the factors
`1 - a j q^{-i s_i} X` over all entries `j` of all intervals `i`. -/
theorem eulerPolynomial_intervalEigenvalues (s : IntervalCentreSpace m d) :
    Eigenvalues.eulerPolynomial (intervalEigenvalues m d hsize a q s) =
      ∏ j : (Σ i, Fin (m i * d i)),
        (1 - Polynomial.C ((a j.1 j.2 * intervalPhase m d q s j.1 : ℂˣ) : ℂ) * Polynomial.X) := by
  rw [Eigenvalues.eulerPolynomial, Finset.prod_eq_multiset_prod]
  change ((Finset.univ.val.map _).map _).prod = _
  rw [Multiset.map_map]
  rfl

/-- The signed elementary symmetric coefficients of the translated interval parameters, after
numbering the entries by `e`. -/
theorem elementaryCoefficient_intervalEigenvalues (e : (Σ i, Fin (m i * d i)) ≃ Fin (r + 1))
    (s : IntervalCentreSpace m d) (n : ℕ) :
    elementaryCoefficient (intervalEigenvalues m d hsize a q s) n =
      ∑ S : {S : Finset (Fin (r + 1)) // S.card = n}, ∏ j ∈ S.1,
        ((a (e.symm j).1 (e.symm j).2 : ℂ) * (intervalPhase m d q s (e.symm j).1 : ℂ)) := by
  have h : Eigenvalues.eulerPolynomial (intervalEigenvalues m d hsize a q s) =
      Eigenvalues.eulerPolynomial (Eigenvalues.ofTuple fun j =>
        a (e.symm j).1 (e.symm j).2 * intervalPhase m d q s (e.symm j).1) := by
    rw [eulerPolynomial_intervalEigenvalues, Eigenvalues.eulerPolynomial_ofTuple]
    exact (Equiv.prod_comp e.symm (fun j : (Σ i, Fin (m i * d i)) =>
      (1 - Polynomial.C ((a j.1 j.2 * intervalPhase m d q s j.1 : ℂˣ) : ℂ) *
        Polynomial.X))).symm
  rw [elementaryCoefficient, h, ← elementaryCoefficient, elementaryCoefficient_ofTuple]
  simp only [Units.val_mul]

/-- The `i`-th standard spherical Hecke scalar of the translated interval parameters is a
continuous function on the interval centre space. -/
theorem continuous_standardHeckeScalar_intervalEigenvalues {p : ℕ} [Fact p.Prime]
    (Fp : PadicField p) (i : Fin (r + 2)) :
    Continuous fun s : IntervalCentreSpace m d =>
      standardHeckeScalar Fp (intervalEigenvalues m d hsize a q s) i := by
  classical
  have hcard : Fintype.card (Σ i, Fin (m i * d i)) = r + 1 := by
    simp [Fintype.card_sigma, hsize]
  let e := Fintype.equivFinOfCardEq hcard
  simp only [standardHeckeScalar, elementaryCoefficient_intervalEigenvalues m d hsize a q e]
  refine continuous_const.mul
    (continuous_finsetSum _ fun S _ => continuous_finsetProd _ fun j _ => ?_)
  refine continuous_const.mul ?_
  simp only [coe_intervalPhase]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
    ((continuous_apply _).comp continuous_subtype_val))).mul continuous_const)

/-- The `i`-th standard spherical Hecke scalar of the translated interval parameters is bounded
on the interval centre space: the phases have absolute value one. -/
theorem exists_norm_standardHeckeScalar_intervalEigenvalues_le {p : ℕ} [Fact p.Prime]
    (Fp : PadicField p) (i : Fin (r + 2)) :
    ∃ C : ℝ, ∀ s : IntervalCentreSpace m d,
      ‖standardHeckeScalar Fp (intervalEigenvalues m d hsize a q s) i‖ ≤ C := by
  classical
  have hcard : Fintype.card (Σ i, Fin (m i * d i)) = r + 1 := by
    simp [Fintype.card_sigma, hsize]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨‖(Real.sqrt (Fp.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
      (i.val * (r + 1 - i.val))‖ *
      ∑ S : {S : Finset (Fin (r + 1)) // S.card = i.val}, ∏ j ∈ S.1,
        ‖(a (e.symm j).1 (e.symm j).2 : ℂ)‖, fun s => ?_⟩
  rw [standardHeckeScalar, elementaryCoefficient_intervalEigenvalues m d hsize a q e, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun S _ => le_of_eq ?_)) (norm_nonneg _)
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_mul, coe_intervalPhase, Complex.norm_exp_ofReal_mul_I, mul_one]

end Scalar

section Sampling

variable {F : Type} [Field F] [NumberField F] {p : Langlands.Global.FinitePlace F} {r : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On a vector of the smooth part fixed by `GL_{r+1}(𝒪_p)`, a spherical Hecke operator is the
finite weighted sum of group operators given by `Langlands.Hecke.fixedLevelActionSamples`. -/
theorem coe_smoothSphericalHeckeAction_eq_sum
    (σ : Representation ℂ (FiniteLocalGL F (r + 1) p) V)
    (h : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r)
    (x : Langlands.fixedVectors (Langlands.smoothPart σ)
      (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r)) :
    ((smoothSphericalHeckeAction σ h x : Langlands.smoothVectors σ) : V) =
      ∑ j, (Hecke.fixedLevelActionSamples
          (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
          (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
          (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h)
          (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ h)).coefficients j •
        σ ((Hecke.fixedLevelActionSamples
          (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
          (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
          (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h)
          (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ h)).points j)
          ((x : Langlands.smoothVectors σ) : V) := by
  have hx := Hecke.fixedLevelActionSamples_action
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h)
    (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ h)
    (Langlands.smoothPart σ) (Langlands.isSmooth_smoothPart σ)
    (x : Langlands.smoothVectors σ) x.property
  have hv := congrArg (Langlands.smoothVectors σ).subtype hx
  simp only [map_sum, map_smul] at hv
  exact hv

end Sampling


section SmoothFixed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A vector of the smooth part fixed by `K` is fixed by `K` in the original representation. -/
theorem coe_mem_fixedVectors_of_smoothPart (σ : Representation ℂ G V) (K : Subgroup G)
    (x : Langlands.fixedVectors (Langlands.smoothPart σ) K) :
    ((x : Langlands.smoothVectors σ) : V) ∈ Langlands.fixedVectors σ K :=
  fun k => congrArg Subtype.val (x.property k)

/-- A vector fixed by a subgroup `K` that contains an open subgroup is a vector of the smooth part
fixed by `K`. -/
theorem exists_smoothPart_fixed_eq (σ : Representation ℂ G V) {K : Subgroup G}
    (U : OpenSubgroup G) (hU : U.toSubgroup ≤ K) {v : V} (hv : v ∈ Langlands.fixedVectors σ K) :
    ∃ x : Langlands.fixedVectors (Langlands.smoothPart σ) K,
      ((x : Langlands.smoothVectors σ) : V) = v :=
  ⟨⟨⟨v, U, fun k => hv ⟨k, hU k.2⟩⟩, fun k => Subtype.ext (hv k)⟩, rfl⟩

end SmoothFixed

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If a group acts on `H` by maps preserving norms and inner products, and carries every member
of a family into the closed span `D` of the family, then it preserves `Dᗮ`. -/
theorem map_mem_orthogonal_of_inner_map {G : Type*} [Group G] (R : Representation ℂ G H)
    (hR : ∀ g x y, inner ℂ (R g x) (R g y) = inner ℂ x y) (hRn : ∀ g x, ‖R g x‖ = ‖x‖)
    (f : ℕ → H)
    (hRf : ∀ g n, R g (f n) ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure)
    (g : G) {x : H} (hx : x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) :
    R g x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ := by
  have hRD : ∀ g, ∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure,
      R g x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosure := fun g x hx =>
    map_mem_topologicalClosure_span ((R g).mkContinuous 1 fun x => by rw [one_mul, hRn])
      f (hRf g) hx
  refine map_mem_orthogonal_of_adjoint (R g) (R g⁻¹) (fun x' y' => ?_) (hRD g⁻¹) hx
  conv_lhs => rw [← Representation.self_inv_apply R g y']
  exact hR g x' (R g⁻¹ y')

/-- **Hecke step.** Let `T` be a map with the eigenvector transfer property of
`Langlands.Analysis.exists_invariantGramComponent` for the family `f`. Let `W` be a closed
subspace such that the orthogonal projection of every `f n` to `W` is `f (τ n)`, and let
`U j` be finitely many bounded operators preserving `Dᗮ` such that `∑ a j • U j` carries every
`f (τ n)` to `f (σ n)`, with kernel rows `K z (σ n) j = conj (c z) * K z (τ n) j`. Then every
`x ∈ W` with `∑ a j • U j x = t • x` satisfies `c z • T x z = t • T x z` almost everywhere. -/
theorem ae_smul_eq_of_sum_smul {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {K : Z → PositiveKernel ℕ} [CompleteSpace H] (f : ℕ → H)
    (T : H →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 ν)
    (hTeig : ∀ (A A₀ : H →L[ℂ] H) (σ τ : ℕ → ℕ) (c : Z → ℂ), AEStronglyMeasurable c ν →
        (∃ C : ℝ, ∀ᵐ z ∂ν, ‖c z‖ ≤ C) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A₀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ n, A (f n) = f (σ n)) → (∀ n, A₀ (f n) = f (τ n)) →
        (∀ n, ∀ᵐ z ∂ν, ∀ j, K z (σ n) j = conj (c z) * K z (τ n) j) →
        ∀ (x : H) (t : ℂ), A₀ x = x → A x = t • x → ∀ᵐ z ∂ν, c z • T x z = t • T x z)
    (W : Submodule ℂ H) (hW : IsClosed (W : Set H)) (τ : ℕ → ℕ) (hτW : ∀ n, f (τ n) ∈ W)
    (hτo : ∀ n, ∀ w ∈ W, inner ℂ (f n - f (τ n)) w = 0)
    {J : Type*} [Fintype J] (a : J → ℂ) (U : J → H →L[ℂ] H)
    (hU : ∀ j, ∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
      U j x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ)
    (σ : ℕ → ℕ) (hσ : ∀ n, ∑ j, a j • U j (f (τ n)) = f (σ n))
    (c : Z → ℂ) (hc : AEStronglyMeasurable c ν) (C : ℝ) (hC : ∀ z, ‖c z‖ ≤ C)
    (hrow : ∀ n, ∀ᵐ z ∂ν, ∀ j, K z (σ n) j = conj (c z) * K z (τ n) j)
    {x : H} (hx : x ∈ W) {t : ℂ} (hxt : ∑ j, a j • U j x = t • x) :
    ∀ᵐ z ∂ν, c z • T x z = t • T x z := by
  have : CompleteSpace W := hW.completeSpace_coe
  have hPτ : ∀ n, W.starProjection (f n) = f (τ n) := fun n =>
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hτW n) (hτo n)
  have hPperp : ∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
      W.starProjection x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ := by
    intro x hx
    refine map_mem_orthogonal_of_adjoint _ _
      (fun x' y' => Submodule.inner_starProjection_left_eq_right W x' y') (fun y' hy' => ?_) hx
    refine map_mem_topologicalClosure_span W.starProjection f (fun n => ?_) hy'
    rw [hPτ]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨τ n, rfl⟩)
  have hA' : ∀ v, (∑ j, a j • U j) v = ∑ j, a j • U j v := by
    intro v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply]
  have hAperp : ∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
      ((∑ j, a j • U j).comp W.starProjection) x ∈
        (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ := by
    intro x hx
    rw [ContinuousLinearMap.comp_apply, hA']
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hU j _ (hPperp x hx))
  have hAf : ∀ n, ((∑ j, a j • U j).comp W.starProjection) (f n) = f (σ n) := by
    intro n
    rw [ContinuousLinearMap.comp_apply, hPτ, hA', hσ]
  have hPx : W.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
  have hAx : ((∑ j, a j • U j).comp W.starProjection) x = t • x := by
    rw [ContinuousLinearMap.comp_apply, hPx, hA', hxt]
  exact hTeig _ W.starProjection σ τ c hc ⟨C, ae_of_all _ hC⟩ hAperp hPperp hAf hPτ hrow x t
    hPx hAx

end Abstract

section LocalAction

variable (F : Type) [Field F] [NumberField F] (r : ℕ) (p : Global.FinitePlace F)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)

/-- The local action of `g ∈ GL_{r+1}(F_p)` is the right translation by the adelic point equal to
`g` at `p` and to `1` elsewhere. -/
theorem canonicalL2LocalAction_apply_eq (g : FiniteLocalGL F (r + 1) p)
    (x : Lp ℂ 2 (canonicalMeasure F GLG)) :
    canonicalL2LocalAction F r p g x =
      canonicalL2RightAction F GLG centralSplitTorusCharacter
        (isConnectedReductive_generalLinear F (Fin (r + 1)))
        (AdelicGroupPoints.ofPlace F GLG (.inr p)
          ((GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
            (placeCompletion F (.inr p))).symm g)) x :=
  rfl

/-- The local action of `g ∈ GL_{r+1}(F_p)` is a bounded operator. -/
theorem exists_continuousLinearMap_canonicalL2LocalAction (g : FiniteLocalGL F (r + 1) p) :
    ∃ U : Lp ℂ 2 (canonicalMeasure F GLG) →L[ℂ] Lp ℂ 2 (canonicalMeasure F GLG),
      ∀ x : Lp ℂ 2 (canonicalMeasure F GLG), U x = canonicalL2LocalAction F r p g x := by
  refine ⟨LinearMap.mkContinuous (canonicalL2LocalAction F r p g) 1 fun x => ?_,
    LinearMap.mkContinuous_apply _ _ _⟩
  rw [one_mul, canonicalL2LocalAction_apply_eq]
  exact (norm_canonicalL2RightAction (isConnectedReductive_generalLinear F (Fin (r + 1))) _
    x).le

/-- The vectors fixed by a subgroup of `GL_{r+1}(F_p)` form a closed subspace. -/
theorem isClosed_fixedVectors_canonicalL2LocalAction (K : Subgroup (FiniteLocalGL F (r + 1) p)) :
    IsClosed (Langlands.fixedVectors (canonicalL2LocalAction F r p) K :
      Set (Lp ℂ 2 (canonicalMeasure F GLG))) := by
  choose U hU using exists_continuousLinearMap_canonicalL2LocalAction F r p
  have hW : (Langlands.fixedVectors (canonicalL2LocalAction F r p) K :
      Set (Lp ℂ 2 (canonicalMeasure F GLG))) = ⋂ k : K, {v | U k v = v} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, hU]
    exact Iff.rfl
  rw [hW]
  exact isClosed_iInter fun k => isClosed_eq (U k).continuous continuous_id

/-- Right translations preserve the orthogonal complement of the closed span of a family whose
right translates lie in its closed span. -/
theorem canonicalL2RightAction_mem_orthogonal (f : ℕ → Lp ℂ 2 (canonicalMeasure F GLG))
    (hRf : ∀ g n, canonicalL2RightAction F GLG centralSplitTorusCharacter
      (isConnectedReductive_generalLinear F (Fin (r + 1))) g (f n) ∈
        (Submodule.span ℂ (Set.range f)).topologicalClosure)
    (g : AdelicGroupPoints F GLG) {x : Lp ℂ 2 (canonicalMeasure F GLG)}
    (hx : x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) :
    canonicalL2RightAction F GLG centralSplitTorusCharacter
      (isConnectedReductive_generalLinear F (Fin (r + 1))) g x ∈
        (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ :=
  map_mem_orthogonal_of_inner_map _
    (inner_canonicalL2RightAction (isConnectedReductive_generalLinear F (Fin (r + 1))))
    (norm_canonicalL2RightAction (isConnectedReductive_generalLinear F (Fin (r + 1)))) f hRf g hx

/-- **Hecke step at one place.** Let `T` have the eigenvector transfer property of
`Langlands.Analysis.exists_invariantGramComponent` for a family `f` whose right translates lie in
its closed span and which is closed under the orthogonal projection to the vectors fixed by
`GL_{r+1}(𝒪_p)`. Suppose the standard spherical Hecke operator `T_i` carries every fixed `f n` to
some `f n'` whose kernel row is the row of `f n` times `conj (c z)`, with `c` bounded and
measurable. Then every fixed eigenvector `x` of `T_i` with eigenvalue `t` satisfies
`c z • T x z = t • T x z` almost everywhere. -/
theorem ae_smul_eq_of_standardHeckeElement {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {K : Z → PositiveKernel ℕ} (f : ℕ → Lp ℂ 2 (canonicalMeasure F GLG))
    (T : Lp ℂ 2 (canonicalMeasure F GLG) →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 ν)
    (hTeig : ∀ (A A₀ : Lp ℂ 2 (canonicalMeasure F GLG) →L[ℂ] Lp ℂ 2 (canonicalMeasure F GLG))
        (σ τ : ℕ → ℕ) (c : Z → ℂ), AEStronglyMeasurable c ν →
        (∃ C : ℝ, ∀ᵐ z ∂ν, ‖c z‖ ≤ C) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ,
          A₀ x ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ) →
        (∀ n, A (f n) = f (σ n)) → (∀ n, A₀ (f n) = f (τ n)) →
        (∀ n, ∀ᵐ z ∂ν, ∀ j, K z (σ n) j = conj (c z) * K z (τ n) j) →
        ∀ (x : Lp ℂ 2 (canonicalMeasure F GLG)) (t : ℂ), A₀ x = x → A x = t • x →
          ∀ᵐ z ∂ν, c z • T x z = t • T x z)
    (hRf : ∀ g n, canonicalL2RightAction F GLG centralSplitTorusCharacter
      (isConnectedReductive_generalLinear F (Fin (r + 1))) g (f n) ∈
        (Submodule.span ℂ (Set.range f)).topologicalClosure)
    (hproj : ∀ n : ℕ, ∃ n₀ : ℕ,
      f n₀ ∈ Langlands.fixedVectors (canonicalL2LocalAction F r p)
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r) ∧
      ∀ w ∈ Langlands.fixedVectors (canonicalL2LocalAction F r p)
          (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r),
        inner ℂ (f n - f n₀) w = 0)
    (i : Fin (r + 2)) (c : Z → ℂ) (hc : AEStronglyMeasurable c ν) (C : ℝ) (hC : ∀ z, ‖c z‖ ≤ C)
    (hH : ∀ (x : Langlands.fixedVectors (Langlands.smoothPart (canonicalL2LocalAction F r p))
          (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r)) (n : ℕ),
        ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
          Lp ℂ 2 (canonicalMeasure F GLG)) = f n →
        ∃ n' : ℕ,
          ((smoothSphericalHeckeAction (canonicalL2LocalAction F r p)
              (standardHeckeElement (CompletionPadic.padicField p) r i) x :
              Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
            Lp ℂ 2 (canonicalMeasure F GLG)) = f n' ∧
          ∀ᵐ z ∂ν, ∀ j, K z n' j = conj (c z) * K z n j)
    (x : Langlands.fixedVectors (Langlands.smoothPart (canonicalL2LocalAction F r p))
      (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r)) (t : ℂ)
    (hxt : smoothSphericalHeckeAction (canonicalL2LocalAction F r p)
      (standardHeckeElement (CompletionPadic.padicField p) r i) x = t • x) :
    ∀ᵐ z ∂ν, c z • T ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
        Lp ℂ 2 (canonicalMeasure F GLG)) z =
      t • T ((x : Langlands.smoothVectors (canonicalL2LocalAction F r p)) :
        Lp ℂ 2 (canonicalMeasure F GLG)) z := by
  choose τ hτW hτo using hproj
  choose U hU using exists_continuousLinearMap_canonicalL2LocalAction F r p
  choose x' hx' using fun n => exists_smoothPart_fixed_eq (canonicalL2LocalAction F r p)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r) le_rfl (hτW n)
  choose σ' hσ'eq hσ'row using fun n => hH (x' n) (τ n) (hx' n)
  refine ae_smul_eq_of_sum_smul f T hTeig _
    (isClosed_fixedVectors_canonicalL2LocalAction F r p _) τ hτW hτo
    (Hecke.fixedLevelActionSamples
      (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
      (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _
        (standardHeckeElement (CompletionPadic.padicField p) r i))
      (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _
        (standardHeckeElement (CompletionPadic.padicField p) r i))).coefficients
    (fun j => U ((Hecke.fixedLevelActionSamples
      (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
      (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _
        (standardHeckeElement (CompletionPadic.padicField p) r i))
      (Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _
        (standardHeckeElement (CompletionPadic.padicField p) r i))).points j))
    (fun j y hy => ?_) σ' (fun n => ?_) c hc C hC hσ'row
    (coe_mem_fixedVectors_of_smoothPart _ _ x) ?_
  · rw [hU, canonicalL2LocalAction_apply_eq]
    exact canonicalL2RightAction_mem_orthogonal F r f hRf _ hy
  · have h1 := coe_smoothSphericalHeckeAction_eq_sum (canonicalL2LocalAction F r p)
      (standardHeckeElement (CompletionPadic.padicField p) r i) (x' n)
    rw [hσ'eq n, hx' n] at h1
    simp only [hU]
    exact h1.symm
  · have h1 := coe_smoothSphericalHeckeAction_eq_sum (canonicalL2LocalAction F r p)
      (standardHeckeElement (CompletionPadic.padicField p) r i) x
    rw [hxt, Submodule.coe_smul, Submodule.coe_smul] at h1
    simp only [hU]
    exact h1.symm

end LocalAction

/-- **Reduction.** `GeneralLinearCuspidalDatumGramClassStatement` implies
`GeneralLinearCuspidalDatumIntervalComponentStatement`. -/
theorem generalLinearCuspidalDatumIntervalComponent_of_gramClass
    (hGram : GeneralLinearCuspidalDatumGramClassStatement) :
    GeneralLinearCuspidalDatumIntervalComponentStatement := by
  intro F _ _ _ r k d hd S hS y hy
  refine (hGram F r k d hd S hS).elim fun Ω hΩ => hΩ.elim fun f hf => ?_
  have hle := hf.1
  rw [Submodule.span_iUnion] at hle
  refine (exists_mem_inner_ne_zero_of_le_closure_iSup
    (fun w => Submodule.span ℂ (Set.range (f w))) hle hy).elim fun w hw => ?_
  have hy' : ∃ v ∈ (Submodule.span ℂ (Set.range (f w))).topologicalClosure, inner ℂ v y ≠ 0 :=
    hw.imp fun v hv => ⟨Submodule.le_topologicalClosure _ hv.1, hv.2⟩
  have hRf := (hf.2 w).1
  have hproj := (hf.2 w).2.1
  refine (hf.2 w).2.2.elim fun l h => h.elim fun m h => h.elim fun c h => h.elim fun e h =>
    h.elim fun hsize h => h.elim fun Q h => h.elim fun dz h => h.elim fun Ker h => ?_
  refine (exists_invariantGramComponent dz Ker h.2.2.2.1 h.2.2.2.2.1 (f w)
    h.2.2.2.2.2.1).elim fun T hT => ?_
  refine ⟨l, m, c, e, hsize, Q, dz, T, h.1, h.2.1, h.2.2.1, hT.2.1 y hy',
    fun g x hx => hT.2.2.1 (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1))) g)
      (fun x' hx' => canonicalL2RightAction_mem_orthogonal F r (f w) hRf g hx') x hx,
    fun p hp => ?_⟩
  refine (h.2.2.2.2.2.2 p hp).elim fun a ha => ⟨a, ha.1, fun x t hxt i => ?_⟩
  refine (exists_norm_standardHeckeScalar_intervalEigenvalues_le m
    (fun i => d (c i) + 1) hsize a
    ((CompletionPadic.padicField p).canonicalTopologicalData.residueCardinality : ℝ)
    (CompletionPadic.padicField p) i).elim fun C hC => ?_
  exact ae_smul_eq_of_standardHeckeElement F r p (f w) T hT.2.2.2 hRf (hproj p) i _
    (continuous_standardHeckeScalar_intervalEigenvalues m (fun i => d (c i) + 1) hsize a
      ((CompletionPadic.padicField p).canonicalTopologicalData.residueCardinality : ℝ)
      (CompletionPadic.padicField p) i).aestronglyMeasurable C hC
    (fun x n hx => ha.2 x n hx i) x _ (hxt i)

end Langlands.Automorphic.DiscreteHeckeIsolation
