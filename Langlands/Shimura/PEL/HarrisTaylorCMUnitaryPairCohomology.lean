import Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationProof
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Langlands.Representation.Archimedean.RelativeCohomologyMaps

/-!
# Similitude cohomology from the cohomology of the unitary pair

Let `D` be a central simple unitary datum with Harris charts `C` for a CM type, `n` its rank,
and `(𝔤, K_∞) = D.archimedeanPair C` the archimedean pair of its similitude group `GG`. In the
matrix coordinates of `C`, `K_∞` is `harrisKInfinity n I d` (`I = E →+* ℝ`, `d` the
distinguished real place), and the unitary pair `harrisUnitaryPair n I d` has group the
block-diagonal subgroup `K₀,∞ = harrisUnitaryK n I d` of the unitary group `σ.unitary` and Lie
algebra `∏_I 𝔤𝔩_n(ℂ)`.

This module compares relative cohomology of the two pairs:

* `harrisUnitaryKInclusion`, `unitaryKToCentralizer D C`, `unitaryLieToComplex D C`: the
  inclusions of `K₀,∞` in `K_∞` (in matrix coordinates and through the chart of `C`) and of the
  unitary Lie algebra in `𝔤_ℂ`;
* `harrisStabilizerToUnitaryPair`, `harrisUnitaryToStabilizerPair`: the two presentations
  `harrisUnitaryStabilizerPair` and `harrisUnitaryPair` of the pair of the unitary group map to
  each other;
* `harrisUnitaryTensorCohomologyEquiv`: when the positive real scalars and their Lie generator
  act trivially on `V ⊗ W`, the cohomology `H^q(harrisPair; V ⊗ W)` is isomorphic to
  `H^q(harrisUnitaryPair; V ⊗ W)` for the restricted actions;
* `IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion`: the restriction of a Harris
  differential to the unitary Lie algebra is the unitary differential of the restricted
  representation;
* `nontrivial_tensorCohomology_of_linearEquiv`: nonvanishing of `H^q(V ⊗ W)` transfers along an
  isomorphism of `(𝔤, K)`-modules `V₀ ≅ V`;
* `nontrivial_tensorCohomology_of_unitaryRestriction`: a nonzero class of the unitary pair, for a
  `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)`-module isomorphic to the restriction of a `(𝔤, K_∞)`-module
  `(ρ_∞, π_∞)` and for the restriction of the coefficient system of an algebraic representation
  `ρ`, gives a nonzero class of `D.archimedeanPair C` in the same degree with coefficients `ρ`.

See `HarrisTaylorCMUnitaryPairCohomology.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Matrix

variable (n : ℕ) (I : Type) [DecidableEq I] (d : I)

/-- The inclusion of the block-diagonal compact subgroup `K₀,∞ ⊆ σ.unitary` in the Harris
centralizer `K_∞ ⊆ σ.similitudes`, `k ↦ (k, 1)`. -/
def harrisUnitaryKInclusion : harrisUnitaryK n I d →* harrisKInfinity n I d :=
  (harrisUnitaryCompactInclusion n I d).comp
    (harrisUnitaryCompactComparison n I d).toMulEquiv.symm.toMonoidHom

@[simp] theorem harrisUnitaryKInclusion_coe (k : harrisUnitaryK n I d) :
    ((harrisUnitaryKInclusion n I d k : harrisKInfinity n I d) : HarrisRealGroup n I d) =
      (harrisArchimedeanInvolution n I d).unitaryInclusion k.1 :=
  rfl

/-- The stabilizer pair `harrisUnitaryStabilizerPair` maps to `harrisUnitaryPair` by the
identification of its group with `harrisUnitaryK` and the identity of the Lie algebra. -/
def harrisStabilizerToUnitaryPair :
    (harrisUnitaryStabilizerPair n I d).RelativePairHom (harrisUnitaryPair n I d) where
  groupHom := (harrisUnitaryCompactComparison n I d).toMulEquiv.toMonoidHom
  lieHom := LieHom.id
  map_kAlgebra X hX := hX
  map_ad k X := by
    change HarrisUnitaryGroup.adjoint n I d k.1 X = harrisUnitaryAd n I d k.1 X
    rw [harrisUnitaryStabilizer_adjoint_eq]

/-- The inverse of `harrisStabilizerToUnitaryPair`. -/
def harrisUnitaryToStabilizerPair :
    (harrisUnitaryPair n I d).RelativePairHom (harrisUnitaryStabilizerPair n I d) where
  groupHom := (harrisUnitaryCompactComparison n I d).toMulEquiv.symm.toMonoidHom
  lieHom := LieHom.id
  map_kAlgebra X hX := hX
  map_ad k X := by
    change harrisUnitaryAd n I d k.1 X = HarrisUnitaryGroup.adjoint n I d k.1 X
    rw [harrisUnitaryStabilizer_adjoint_eq]

variable {n I d}

/-- **Removing the positive scalars.** For a `harrisPair`-module `(ρ, π)` on `V` and a
representation `τ` of the similitude group `G(ℝ)` with a Lie action `σ` on `W`, if every positive
real scalar acts trivially on `V ⊗ W` and its Lie generator acts by `0`, then
`H^q(harrisPair; V ⊗ W)` is isomorphic to `H^q(harrisUnitaryPair; V ⊗ W)` for the actions
restricted along `K₀,∞ → K_∞` and `∏_I 𝔤𝔩_n(ℂ) → 𝔤`. -/
def harrisUnitaryTensorCohomologyEquiv (hn : 0 < n)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (harrisKInfinity n I d) V)
    (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : Representation ℂ (HarrisRealGroup n I d) W)
    (σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : ∀ r : ℝˣ, 0 < (r : ℝ) →
      ρ.tprod (τ.comp (harrisKInfinity n I d).subtype)
        ⟨harrisSplitCentralScalar n I d r, harrisSplitCentralScalar_mem n I d r⟩ = 1)
    (hπ : lieTensorRepresentation π σ (harrisSplitCentralLieGenerator n I) = 0) (q : ℕ) :
    harrisTensorCohomology ρ π τ σ q ≃ₗ[ℂ]
      harrisUnitaryTensorCohomology (ρ.comp (harrisUnitaryKInclusion n I d))
        (π.comp (harrisUnitaryLieInclusion n I))
        (τ.comp (harrisArchimedeanInvolution n I d).unitaryInclusion)
        (σ.comp (harrisUnitaryLieInclusion n I)) q :=
  (harrisUnitaryRelativeCohomologyEquiv n I d hn _ _ hρ hπ q).trans
    (cohomologyEquivOfSplitProjection (harrisStabilizerToUnitaryPair n I d)
      (fun k => by
        change TensorProduct.map (ρ (harrisUnitaryCompactInclusion n I d k))
            (τ ((harrisUnitaryCompactInclusion n I d k : harrisKInfinity n I d) :
              HarrisRealGroup n I d)) =
          TensorProduct.map (ρ (harrisUnitaryCompactInclusion n I d
              ((harrisUnitaryCompactComparison n I d).toMulEquiv.symm
                ((harrisUnitaryCompactComparison n I d).toMulEquiv k))))
            (τ ((harrisArchimedeanInvolution n I d).unitaryInclusion
              ((harrisUnitaryCompactComparison n I d).toMulEquiv k).1))
        rw [MulEquiv.symm_apply_apply]
        rfl)
      (fun _ => rfl)
      (harrisUnitaryToStabilizerPair n I d)
      (fun k => by
        change TensorProduct.map (ρ (harrisUnitaryCompactInclusion n I d
              ((harrisUnitaryCompactComparison n I d).toMulEquiv.symm k)))
            (τ ((harrisArchimedeanInvolution n I d).unitaryInclusion k.1)) =
          TensorProduct.map (ρ (harrisUnitaryCompactInclusion n I d
              ((harrisUnitaryCompactComparison n I d).toMulEquiv.symm k)))
            (τ ((harrisUnitaryCompactInclusion n I d
              ((harrisUnitaryCompactComparison n I d).toMulEquiv.symm k) :
                harrisKInfinity n I d) : HarrisRealGroup n I d))
        rfl)
      (fun _ => rfl)
      (fun _ => rfl)
      (fun X => by
        change X - X ∈ harrisUnitaryCompactLie n I d
        rw [sub_self]
        exact (harrisUnitaryCompactLie n I d).zero_mem)
      q)

/-- A curve in the unitary group tangent to `X` is, through `σ.unitary → σ.similitudes`, a curve
in the similitude group tangent to `(0, X)`. -/
theorem IsHarrisUnitaryTangent.isHarrisTangent_unitaryInclusion
    {γ : ℝ → (harrisArchimedeanInvolution n I d).unitary} {X : HarrisUnitaryLieAlgebra n I}
    (hγ : IsHarrisUnitaryTangent γ X) :
    IsHarrisTangent n I d (fun t => (harrisArchimedeanInvolution n I d).unitaryInclusion (γ t))
      (harrisUnitaryLieInclusion n I X) := by
  refine ⟨?_, ?_, hγ.2⟩
  · change (harrisArchimedeanInvolution n I d).unitaryInclusion (γ 0) = 1
    rw [hγ.1, map_one]
  · change HasDerivAt (fun _ : ℝ => ((1 : ℝ) : ℂ)) 0 0
    exact hasDerivAt_const _ _

/-- **Restriction of a Harris differential.** If `σ` is the differential of the representation
`τ` of the similitude group, the unitary differential of `τ` restricted to `σ.unitary` is `σ`
restricted to the unitary Lie algebra. -/
theorem IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion [Fintype I] (hn : 0 < n)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (HarrisRealGroup n I d) W}
    {σ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W} (hσ : IsHarrisDifferential τ σ)
    {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hξ : IsHarrisUnitaryDifferential (τ.comp (harrisArchimedeanInvolution n I d).unitaryInclusion)
      ξ) :
    ξ = σ.comp (harrisUnitaryLieInclusion n I) := by
  ext X : 1
  show ξ X = σ (harrisUnitaryLieInclusion n I X)
  refine harrisUnitaryRealForm_induction (d := d) hn (p := fun X =>
    ξ X = σ (harrisUnitaryLieInclusion n I X)) ?_ ?_ ?_ ?_ X
  · intro X hX
    apply LinearMap.ext
    intro w
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub, sub_eq_zero]
    have hγ := isHarrisUnitaryTangent_expCurve X hX
    have hA := hξ _ X hγ w ℓ
    have hB := hσ _ _ hγ.isHarrisTangent_unitaryInclusion w ℓ
    exact hA.unique hB
  · simp only [map_zero]
  · intro X Y hX hY
    simp only [map_add, hX, hY]
  · intro c X hX
    simp only [map_smul, hX]

end Matrix

/-! ### Coefficient isomorphisms -/

section Transport

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)

/-- Relative cohomology of `V₀ ⊗ W` is nonzero if it is nonzero for an isomorphic module `V`. -/
theorem nontrivial_tensorCohomology_of_linearEquiv
    {V₀ V W : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ₀ : Representation ℂ K V₀} {π₀ : L →ₗ⁅ℂ⁆ Module.End ℂ V₀}
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (ξK : Representation ℂ K W) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (e : V₀ ≃ₗ[ℂ] V) (heK : ∀ k v, e (ρ₀ k v) = ρ k (e v)) (heL : ∀ X v, e (π₀ X v) = π X (e v))
    (q : ℕ) (h : Nontrivial (P.tensorCohomology ρ₀ π₀ ξK ξ q)) :
    Nontrivial (P.tensorCohomology ρ π ξK ξ q) := by
  let f : coefficientIntertwiners (ρ₀.tprod ξK) (lieTensorRepresentation π₀ ξ)
      (ρ.tprod ξK) (lieTensorRepresentation π ξ) :=
    ⟨TensorProduct.map e.toLinearMap LinearMap.id, mem_coefficientIntertwiners.mpr
      ⟨fun k x => by
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
          simp [Representation.tprod_apply, heK]
        | add x y hx hy => simp only [map_add, hx, hy],
      fun X x => by
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
          simp [lieTensorRepresentation, heL]
        | add x y hx hy => simp only [map_add, hx, hy]⟩⟩
  let g : coefficientIntertwiners (ρ.tprod ξK) (lieTensorRepresentation π ξ)
      (ρ₀.tprod ξK) (lieTensorRepresentation π₀ ξ) :=
    ⟨TensorProduct.map e.symm.toLinearMap LinearMap.id, mem_coefficientIntertwiners.mpr
      ⟨fun k x => by
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
          have h1 : e.symm (ρ k v) = ρ₀ k (e.symm v) := by
            apply e.injective
            rw [heK, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          simp [Representation.tprod_apply, h1]
        | add x y hx hy => simp only [map_add, hx, hy],
      fun X x => by
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
          have h1 : e.symm (π X v) = π₀ X (e.symm v) := by
            apply e.injective
            rw [heL, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          simp [lieTensorRepresentation, h1]
        | add x y hx hy => simp only [map_add, hx, hy]⟩⟩
  have hgf : g.1.comp f.1 = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    simp [f, g]
  have hinj := P.cohomologyMap_injective_of_retraction f g hgf q
  obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
  exact ⟨⟨P.cohomologyMap f q x, P.cohomologyMap f q y, fun hc => hxy (hinj hc)⟩⟩

end Transport

end Langlands.Shimura

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

/-- The inclusion `K₀,∞ → K_∞` of the block-diagonal compact subgroup of the unitary matrix
group into the archimedean centralizer of `D`, through the chart of `C`. -/
def unitaryKToCentralizer :
    harrisUnitaryK n (E →+* ℝ) C.distinguished →* D.archimedeanCentralizer C :=
  (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
    (harrisUnitaryKInclusion n (E →+* ℝ) C.distinguished)

/-- The inclusion of the unitary Lie algebra `∏_I 𝔤𝔩_n(ℂ)` in `𝔤_ℂ = D.complexLieAlgebra`,
through the chart of `C`. -/
def unitaryLieToComplex :
    HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ D.complexLieAlgebra :=
  (D.complexLieChartEquiv C).symm.toLieHom.comp (harrisUnitaryLieInclusion n (E →+* ℝ))

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- **Similitude cohomology from unitary cohomology.** Let `(ρ_∞, π_∞)` be a
`(𝔤, K_∞)`-module structure on `V` for `D.archimedeanPair C` and `ρ` an algebraic representation
of `GG ×_ℚ K`. Assume that the positive real scalars act trivially on `V ⊗ (ℂ ⊗_K W)` in the
chart coordinates and that their Lie generator acts by `0`. If `(ρ₀, π₀)` on `V₀` is isomorphic
to the restriction of `(ρ_∞, π_∞)` to the unitary pair and `ξ` is the unitary differential of the
restriction of `cmHarrisRealCoefficientRep D C ρ` to `σ.unitary`, then a nonzero class in
`H^q(harrisUnitaryPair; V₀ ⊗ (ℂ ⊗_K W))` gives a nonzero class in
`H^q(𝔤, K_∞; V ⊗ (ℂ ⊗_K W))` with the coefficients `D.coefficientKRepresentation C ρ`,
`D.coefficientLie ρ`. -/
theorem nontrivial_tensorCohomology_of_unitaryRestriction (hn : 0 < n)
    {ξH : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)}
    (hξH : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) ξH)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρinf : Representation ℂ (D.archimedeanCentralizer C) V)
    (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hscalar : ∀ r : ℝˣ, 0 < (r : ℝ) →
      Representation.tprod (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
        ((cmHarrisRealCoefficientRep D C ρ).comp
          (harrisKInfinity n (E →+* ℝ) C.distinguished).subtype)
        ⟨harrisSplitCentralScalar n (E →+* ℝ) C.distinguished r,
          harrisSplitCentralScalar_mem n (E →+* ℝ) C.distinguished r⟩ = 1)
    (hgen : lieTensorRepresentation (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom) ξH
      (harrisSplitCentralLieGenerator n (E →+* ℝ)) = 0)
    {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀]
    (ρ₀ : Representation ℂ (harrisUnitaryK n (E →+* ℝ) C.distinguished) V₀)
    (π₀ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V₀)
    (e : V₀ ≃ₗ[ℂ] V) (heK : ∀ k v, e (ρ₀ k v) = ρinf (unitaryKToCentralizer D C k) (e v))
    (heL : ∀ X v, e (π₀ X v) = πinf (unitaryLieToComplex D C X) (e v))
    {ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)}
    (hξ : IsHarrisUnitaryDifferential ((cmHarrisRealCoefficientRep D C ρ).comp
      (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion) ξ)
    (q : ℕ)
    (h : Nontrivial (harrisUnitaryTensorCohomology ρ₀ π₀ ((cmHarrisRealCoefficientRep D C ρ).comp
      (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion) ξ q)) :
    Nontrivial ((D.archimedeanPair C).tensorCohomology ρinf πinf
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) q) := by
  have hξeq := IsHarrisUnitaryDifferential.eq_comp_harrisUnitaryLieInclusion hn hξH hξ
  subst hξeq
  have h₁ : Nontrivial (harrisUnitaryTensorCohomology
      ((ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom).comp
        (harrisUnitaryKInclusion n (E →+* ℝ) C.distinguished))
      ((πinf.comp (D.complexLieChartEquiv C).symm.toLieHom).comp
        (harrisUnitaryLieInclusion n (E →+* ℝ)))
      ((cmHarrisRealCoefficientRep D C ρ).comp
        (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion)
      (ξH.comp (harrisUnitaryLieInclusion n (E →+* ℝ))) q) :=
    nontrivial_tensorCohomology_of_linearEquiv _ _ _ e heK heL q h
  have := h₁
  have := (harrisUnitaryTensorCohomologyEquiv hn _ _ _ _ hscalar hgen q).toEquiv.nontrivial
  exact (tensorCohomologyChartEquiv D C ρ ρinf πinf hξH q).toEquiv.nontrivial
