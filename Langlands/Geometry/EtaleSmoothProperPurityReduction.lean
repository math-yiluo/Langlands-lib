import Langlands.MathlibBase
import Langlands.Geometry.EtaleSmoothProperPurityInputs

/-!
# The deduction of purity for a lisse reduction system on a smooth proper scheme

The theorem `smoothProperPurityReduction` proves `SmoothProperPurityReductionStatement` (module
`Langlands.Geometry.EtaleSmoothProperPurityInputs`): the comparison, the Weil sheaf of a lisse
reduction system, the independence of the geometric fibre, the transport of pointwise purity, the
pure eigenvalue criterion, the existence of coefficient presentations and purity for lisse Weil
sheaves on smooth proper schemes imply `SmoothProperLisseSystemPurityStatement` (Deligne,
*La conjecture de Weil. II*, Corollaire 3.3.6, printed p. 206). The auxiliary results are:

* linear algebra of eigenvalues: `hasEigenvalue_of_comp_eq`,
  `hasEigenvalue_baseChange_of_comp_eq`, `symm_comp_eq_comp_symm` (conjugate endomorphisms),
  `exists_hasEigenvalue_baseChange_of_hasEigenvalue` (eigenvalues over `ℂ` come from an
  algebraically closed intermediate field), `exists_hasEigenvalue_of_hasEigenvalue_pow`
  (eigenvalues of a power);
* coefficients: `exists_comp_embedding_eq` (complex embeddings of `K` extend to `ℚ̄_ℓ`),
  `exists_hasEigenvalue_extendedLambdaModules` and `isWeilNumber_of_conj_frobenius_pow`
  (Weil numbers from pure Frobenius eigenvalues);
* squares: `exists_specIso_of_isAlgClosure`, `exists_iso_of_isPullback` (two pullback squares of
  `X₀` along algebraic closures of `k` are isomorphic) and `isPointwisePure_of_iso` (pointwise
  purity does not depend on the square).
-/

noncomputable section

namespace Langlands.Geometry.EtaleSmoothProperPurity

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization LambdaAdicWeilSheaf
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped TensorProduct

universe u wX wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Eigenvalues

/-- Endomorphisms conjugate by a linear isomorphism have the same eigenvalues. -/
theorem hasEigenvalue_of_comp_eq {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {f : Module.End R M} {g : Module.End R N}
    (e : M ≃ₗ[R] N) (he : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) {μ : R}
    (h : f.HasEigenvalue μ) : g.HasEigenvalue μ := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e x) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h0 => hx.2 (e.injective (by rw [h0, map_zero]))⟩
  have := LinearMap.congr_fun he x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this
  rw [← this, hx.1, map_smul]

/-- An eigenvalue `z` of the base change of `T` to `ℂ` along `ι` is the image `ι' β` of an
eigenvalue `β` of the base change of `T` to an algebraically closed field `A`, for every
`ι' : A →+* ℂ` extending `ι`. -/
theorem exists_hasEigenvalue_baseChange_of_hasEigenvalue
    {K A : Type*} [Field K] [Field A] [IsAlgClosed A] [Algebra K A]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V)
    (ι : K →+* ℂ) (ι' : A →+* ℂ) (hι : ι'.comp (algebraMap K A) = ι) (z : ℂ)
    (hz : letI := ι.toAlgebra; Module.End.HasEigenvalue (T.baseChange ℂ) z) :
    ∃ β : A, ι' β = z ∧ Module.End.HasEigenvalue (T.baseChange A) β := by
  let := ι.toAlgebra
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at hz
  have hsplit : (T.charpoly.map (algebraMap K A)).Splits := IsAlgClosed.splits _
  have hmap : T.charpoly.map (algebraMap K ℂ) = (T.charpoly.map (algebraMap K A)).map ι' := by
    rw [Polynomial.map_map, hι]; rfl
  have hne : T.charpoly.map (algebraMap K ℂ) ≠ 0 := (T.charpoly_monic.map _).ne_zero
  have hmem : z ∈ (T.charpoly.map (algebraMap K ℂ)).roots := (Polynomial.mem_roots hne).2 hz
  rw [hmap, hsplit.roots_map] at hmem
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hmem
  refine ⟨β, rfl, ?_⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]
  exact Polynomial.isRoot_of_mem_roots hβ

/-- Base changes of endomorphisms conjugate by a linear isomorphism have the same
eigenvalues. -/
theorem hasEigenvalue_baseChange_of_comp_eq {R A M N : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    {f : Module.End R M} {g : Module.End R N} (he : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap)
    {μ : A} (h : Module.End.HasEigenvalue (f.baseChange A) μ) :
    Module.End.HasEigenvalue (g.baseChange A) μ := by
  refine hasEigenvalue_of_comp_eq (e.baseChange R A M N) ?_ h
  rw [LinearEquiv.coe_baseChange, ← LinearMap.baseChange_comp, he, LinearMap.baseChange_comp]

/-- The inverse of a conjugating isomorphism conjugates in the other direction. -/
theorem symm_comp_eq_comp_symm {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {f : Module.End R M}
    {g : Module.End R N} (he : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    e.symm.toLinearMap ∘ₗ g = f ∘ₗ e.symm.toLinearMap := by
  refine LinearMap.ext fun x => e.injective ?_
  have h := LinearMap.congr_fun he (e.symm x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

/-- Every embedding `K →+* ℂ` extends along the coefficient embedding `K →+* ℚ̄_ℓ`. -/
theorem exists_comp_embedding_eq (P : CoefficientPresentation ℓ 𝒪 K) (ι : K →+* ℂ) :
    ∃ ι' : PadicAlgCl ℓ →+* ℂ, ι'.comp P.embedding = ι := by
  let : Algebra P.stage.1 ℂ := (ι.comp P.fieldEquiv.symm.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic P.stage.1 (PadicAlgCl ℓ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[ℓ]) P.stage.1
  let φ : PadicAlgCl ℓ →ₐ[P.stage.1] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom, RingHom.ext fun x => ?_⟩
  change φ (algebraMap P.stage.1 (PadicAlgCl ℓ) (P.fieldEquiv x)) = ι x
  rw [φ.commutes]
  simp [RingHom.algebraMap_toAlgebra]

/-- An eigenvalue of the `K`-linear operator induced by `f` on `K ⊗ lim D`, extended to `ℂ`
along `ι`, is the image under `ι'` of an eigenvalue of the operator on the extension of
scalars to `ℚ̄_ℓ`. -/
theorem exists_hasEigenvalue_extendedLambdaModules (P : CoefficientPresentation ℓ 𝒪 K)
    {D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (f : D ⟶ D) [FiniteDimensional K (lambdaSpace K D)]
    (ι : K →+* ℂ) (ι' : PadicAlgCl ℓ →+* ℂ) (hι : ι'.comp P.embedding = ι) (z : ℂ)
    (hz : letI := ι.toAlgebra;
      Module.End.HasEigenvalue (LinearMap.baseChange ℂ ((limMap f).hom.baseChange K)) z) :
    ∃ β : PadicAlgCl ℓ, ι' β = z ∧
      Module.End.HasEigenvalue ((extendedLambdaModules P).map f).hom β := by
  let : Algebra K (PadicAlgCl ℓ) :=
    ((algebraMap (PadicAlgCl ℓ) (PadicAlgCl ℓ)).comp P.embedding).toAlgebra
  have hι' : ι'.comp (algebraMap K (PadicAlgCl ℓ)) = ι := by
    rw [← hι]
    rfl
  obtain ⟨β, hβ, h⟩ := exists_hasEigenvalue_baseChange_of_hasEigenvalue (A := PadicAlgCl ℓ)
    ((limMap f).hom.baseChange K) ι ι' hι' z hz
  refine ⟨β, hβ, ?_⟩
  exact hasEigenvalue_of_comp_eq (ULift.moduleEquiv (R := PadicAlgCl ℓ)).symm
    (g := ((extendedLambdaModules P).map f).hom) (LinearMap.ext fun _ => rfl) h

/-- On a finite-dimensional space over an algebraically closed field, an eigenvalue of `Φ ^ j`,
`j > 0`, is the `j`-th power of an eigenvalue of `Φ`. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_pow {A V : Type*} [Field A] [IsAlgClosed A]
    [AddCommGroup V] [Module A V] [FiniteDimensional A V] (Φ : Module.End A V) {j : ℕ}
    (hj : 0 < j) {β : A} (h : Module.End.HasEigenvalue (Φ ^ j) β) :
    ∃ α : A, Module.End.HasEigenvalue Φ α ∧ α ^ j = β := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos Φ hj] at h
  obtain ⟨α, hα, rfl⟩ := h
  exact ⟨α, Module.End.hasEigenvalue_iff_mem_spectrum.2 hα, rfl⟩

/-- **From pure Frobenius eigenvalues to Weil numbers.** Let `f` be an endomorphism of a system
`D` of `𝒪`-modules with `K ⊗ lim D` finite-dimensional, and suppose that the operator induced by
`f` on the extension of scalars `(extendedLambdaModules P).obj D`, carried to a `ℚ̄_ℓ`-module `N`
by an isomorphism `c`, corresponds under a linear isomorphism `e` to the `j`-th power of the
Frobenius of a Frobenius module `M` that is `ι'`-pure of weight `w` relative to `q` for every
`ι' : ℚ̄_ℓ →+* ℂ`. Then, given the pure eigenvalue criterion, every eigenvalue of the operator
`f` induces on `K ⊗ lim D`, extended to `ℂ` along any `ι : K →+* ℂ`, is a Weil number of weight
`w` for `q ^ j`. -/
theorem isWeilNumber_of_conj_frobenius_pow (hPEW : PureEigenvalueWeilNumberStatement)
    (P : CoefficientPresentation ℓ 𝒪 K) {D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪} (f : D ⟶ D)
    [FiniteDimensional K (lambdaSpace K D)] {N : ModuleCat.{u + 1} (PadicAlgCl ℓ)}
    (c : N ≅ (extendedLambdaModules P).obj D) (M : FrobeniusModule (PadicAlgCl ℓ))
    (e : N ≃ₗ[PadicAlgCl ℓ] M.carrier) {j : ℕ} (hj : 0 < j)
    (he : e.toLinearMap ∘ₗ (c.hom ≫ (extendedLambdaModules P).map f ≫ c.inv).hom =
      (M.frobeniusEnd ^ j) ∘ₗ e.toLinearMap)
    {q : ℕ} (hq : 1 < q) {w : ℤ} (hpure : ∀ ι' : PadicAlgCl ℓ →+* ℂ, M.IsPureOfWeight ι' q w)
    (ι : K →+* ℂ) (z : ℂ)
    (hz : letI := ι.toAlgebra;
      Module.End.HasEigenvalue (LinearMap.baseChange ℂ ((limMap f).hom.baseChange K)) z) :
    IsWeilNumber (q ^ j) w z := by
  obtain ⟨ι', hι'⟩ := exists_comp_embedding_eq P ι
  obtain ⟨β, rfl, hβ⟩ := exists_hasEigenvalue_extendedLambdaModules P f ι ι' hι' z hz
  let e' : (extendedLambdaModules P).obj D ≃ₗ[PadicAlgCl ℓ] M.carrier :=
    c.symm.toLinearEquiv.trans e
  have he' : e'.toLinearMap ∘ₗ ((extendedLambdaModules P).map f).hom =
      (M.frobeniusEnd ^ j) ∘ₗ e'.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun he (c.inv x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      ModuleCat.hom_comp, Iso.inv_hom_id_apply] at h
    exact h
  obtain ⟨α, hα, rfl⟩ := exists_hasEigenvalue_of_hasEigenvalue_pow M.frobeniusEnd hj
    (hasEigenvalue_of_comp_eq e' he' hβ)
  exact (hPEW ℓ q hq w α fun ι'' => hpure ι'' α hα).2 j ι'

end Eigenvalues

section Squares

variable {k : Type u} [Field k] {Ω Ω' : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
  [Field Ω'] [Algebra k Ω'] [IsAlgClosure k Ω']

/-- The spectra of two algebraic closures of `k` are isomorphic over `Spec k`. -/
theorem exists_specIso_of_isAlgClosure :
    ∃ eΩ : Spec (.of Ω') ≅ Spec (.of Ω),
      eΩ.hom ≫ Spec.algebraMap k Ω = Spec.algebraMap k Ω' := by
  let e : Ω ≃ₐ[k] Ω' := IsAlgClosure.equiv k Ω Ω'
  refine ⟨Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op, ?_⟩
  simp only [Spec.algebraMap, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom, ← Spec.map_comp]
  congr 1
  ext x
  simp

omit [IsAlgClosure k Ω] [IsAlgClosure k Ω'] in
/-- Two pullback squares of `f₀` along the spectra of two algebraic closures of `k` are
isomorphic, compatibly with a given isomorphism of the spectra over `Spec k`. -/
theorem exists_iso_of_isPullback {X₀ X X' : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)}
    {pr : X ⟶ X₀} {s : X ⟶ Spec (.of Ω)} {pr' : X' ⟶ X₀} {s' : X' ⟶ Spec (.of Ω')}
    (hpb : IsPullback pr s f₀ (Spec.algebraMap k Ω))
    (hpb' : IsPullback pr' s' f₀ (Spec.algebraMap k Ω')) (eΩ : Spec (.of Ω') ≅ Spec (.of Ω))
    (heΩ : eΩ.hom ≫ Spec.algebraMap k Ω = Spec.algebraMap k Ω') :
    ∃ g : X' ≅ X, g.hom ≫ pr = pr' ∧ g.hom ≫ s = s' ≫ eΩ.hom := by
  have h2 : IsPullback pr' (s' ≫ eΩ.hom) f₀ (Spec.algebraMap k Ω) :=
    hpb'.of_iso (Iso.refl _) (Iso.refl _) eΩ (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [heΩ])
  exact ⟨h2.isoIsPullback _ _ hpb, h2.isoIsPullback_hom_fst _ _ hpb,
    h2.isoIsPullback_hom_snd _ _ hpb⟩

end Squares

section Purity

universe wY

/-- **Pointwise purity does not depend on the square.** If `(Ω, pr, s)` and `(Ω', pr', s')` are
pullback squares of `f₀` along algebraic closures of `k`, isomorphic through `g : X' ≅ X` over
an isomorphism `eΩ` of the spectra, then a system pointwise pure of weight `w` for the first
square is pointwise pure of weight `w` for the second, given the independence of the geometric
fibre. -/
theorem isPointwisePure_of_iso (hIndep : GeometricFibreIndependenceStatement.{u, wX, wY, wR})
    {k : Type u} [Field k] [Finite k] {Ω Ω' : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosure k Ω']
    {X₀ X X' : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k)}
    {pr : X ⟶ X₀} {s : X ⟶ Spec (.of Ω)} {pr' : X' ⟶ X₀} {s' : X' ⟶ Spec (.of Ω')}
    (hpb : IsPullback pr s f₀ (Spec.algebraMap k Ω))
    (hpb' : IsPullback pr' s' f₀ (Spec.algebraMap k Ω')) (eΩ : Spec (.of Ω') ≅ Spec (.of Ω))
    (heΩ : eΩ.hom ≫ Spec.algebraMap k Ω = Spec.algebraMap k Ω') (g : X' ≅ X)
    (hg₁ : g.hom ≫ pr = pr') (hg₂ : g.hom ≫ s = s' ≫ eΩ.hom)
    {𝒪 : Type u} [CommRing 𝒪] {K : Type u} [Field K] [Algebra 𝒪 K]
    [HasDerivedCategory.{wX} (ModuleSheaf X 𝒪)] [HasDerivedCategory.{wY} (ModuleSheaf X' 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (w : ℤ) (h : IsPointwisePure f₀ pr s L K w) :
    IsPointwisePure f₀ pr' s' L K w := by
  intro j hj Fj' hFj' hFs' S' φ' y' ι z hz
  have hginv : g.inv ≫ pr' = pr := by rw [← hg₁, Iso.inv_hom_id_assoc]
  let Fj : X ⟶ X := g.inv ≫ Fj' ≫ g.hom
  have hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j) := by
    simp only [Fj, Category.assoc]
    rw [hg₁, hFj', ← Category.assoc, hginv]
  have hFs : Fj ≫ s = s := by
    simp only [Fj, Category.assoc]
    rw [hg₂, reassoc_of% hFs', ← hg₂, Iso.inv_hom_id_assoc]
  obtain ⟨-, hloc⟩ := hIndep k Ω Ω' X₀ X X' f₀ pr s pr' s' hpb hpb' 𝒪 K L j hj Fj hFj hFs
    Fj' hFj' hFs'
  have hy₁ : y'.1 ≫ s' = 𝟙 _ := by simpa using y'.2.1
  have hy₂ : y'.1 ≫ Fj' = y'.1 := by simpa using y'.2.2.symm
  let y : fixedPoints s (𝟙 X) (𝟙 X) Fj :=
    ⟨eΩ.inv ≫ y'.1 ≫ g.hom, by
      simp only [Category.id_comp, Category.assoc]
      rw [hg₂, reassoc_of% hy₁, Iso.inv_hom_id], by
      simp only [Fj, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hy₂]⟩
  obtain ⟨e, he⟩ := hloc eΩ heΩ g hg₁ hg₂ y' y (by simp [y])
  let _ : Algebra K ℂ := ι.toAlgebra
  exact h j hj Fj hFj hFs y ι z
    (hasEigenvalue_baseChange_of_comp_eq e.symm (symm_comp_eq_comp_symm e he) hz)

end Purity

/-- **The deduction of purity for a lisse reduction system** (`SmoothProperPurityReductionStatement`).
The seven inputs imply `SmoothProperLisseSystemPurityStatement`. -/
theorem smoothProperPurityReduction : SmoothProperPurityReductionStatement.{u, wX, wR} := by
  intro hComp hWeil hIndep hTransport hPEW hPres hSmooth k _ _ Ω _ _ _ X₀ X f₀ _ _ pr s hpb
    𝒪 _ _ _ _ _ _ K _ _ _ hchar _ _ L w hL hpure j hj Fj hFj hFs S φ ι i z hz
  -- The coefficient prime and the presentation of `K` in `ℚ̄_ℓ`.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ringChar (IsLocalRing.ResidueField 𝒪) := ⟨_, rfl⟩
  have : Fact ℓ.Prime := ⟨hℓ ▸ CharP.char_is_prime (IsLocalRing.ResidueField 𝒪) _⟩
  obtain ⟨P⟩ := hPres 𝒪 K ℓ hℓ
  -- `X₀` as a proper smooth scheme over `Spec k`.
  let : X₀.Over (Spec (.of k)) := ⟨f₀⟩
  have : IsProper (X₀ ↘ Spec (.of k)) := ‹IsProper f₀›
  have : Smooth (X₀ ↘ Spec (.of k)) := ‹Smooth f₀›
  have hℓk : ringChar k ≠ ℓ := fun h => hchar (hℓ ▸ h.symm)
  have : Fact (ringChar k ≠ ℓ) := ⟨hℓk⟩
  have : Fact (ringChar (AlgebraicClosure k)).Prime :=
    ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
    ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ hℓk⟩
  -- Comparison data and Weil sheaf data over `k̄`.
  obtain ⟨D⟩ := hComp k (AlgebraicClosure k) 𝒪 K ℓ hℓ hℓk P
  let L' : LisseSystems 𝒪 X₀ := ⟨L, hL⟩
  obtain ⟨W, -, hW, hC⟩ := hWeil k X₀ 𝒪 K ℓ hℓ P D L'
  let : HasDerivedCategory.{u + 1} (ModuleSheaf (geometricFibre k X₀).base.left 𝒪) :=
    HasDerivedCategory.standard _
  have : IsProper (geometricFibre k X₀).base.hom := by
    dsimp [geometricFibre, Scheme.Hom.geometricFiberToAlgebraicClosure]
    infer_instance
  -- The package's square and its isomorphism with the square of the statement.
  let p := (X₀ ↘ Spec (.of k)).geometricFiberProj
  let a := (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
  have hpb' : IsPullback p a f₀ (Spec.algebraMap k (AlgebraicClosure k)) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨eΩ, heΩ⟩ := exists_specIso_of_isAlgClosure (k := k) (Ω := Ω)
    (Ω' := AlgebraicClosure k)
  obtain ⟨g, hg₁, hg₂⟩ := exists_iso_of_isPullback hpb hpb' eΩ heΩ
  -- Pointwise purity for the package's square, and punctual purity of the Weil sheaf.
  have hpure' := isPointwisePure_of_iso hIndep hpb hpb' eΩ heΩ g hg₁ hg₂ L w hpure
  have hpp := hTransport k X₀ ℓ 𝒪 K P D L' W hW w hpure'
  -- The lift of the Frobenius power to the package's fibre.
  let Fb : (geometricFibre k X₀).base.left ⟶ (geometricFibre k X₀).base.left :=
    g.hom ≫ Fj ≫ g.inv
  have hginv₁ : g.inv ≫ p = pr := by rw [← hg₁, Iso.inv_hom_id_assoc]
  have hginv₂ : g.inv ≫ a = s ≫ eΩ.inv := by
    rw [← cancel_mono eΩ.hom, Category.assoc, Category.assoc, ← hg₂, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hFbj : Fb ≫ p = p ≫ End.asHom (End.of f₀.modelFrobenius ^ j) := by
    simp only [Fb, Category.assoc]
    rw [hginv₁, hFj, ← Category.assoc, hg₁]
  have hFbs : Fb ≫ a = a := by
    simp only [Fb, Category.assoc]
    rw [hginv₂, reassoc_of% hFs, ← Category.assoc, hg₂, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- Conjugate the operator of the statement to the one on the package's fibre.
  obtain ⟨hcoh, -⟩ := hIndep k Ω (AlgebraicClosure k) X₀ X (geometricFibre k X₀).base.left f₀
    pr s p a hpb hpb' 𝒪 K L j hj Fj hFj hFs Fb hFbj hFbs
  obtain ⟨e₁, he₁⟩ := hcoh i
  let _ : Algebra K ℂ := ι.toAlgebra
  have hz' := hasEigenvalue_baseChange_of_comp_eq e₁ he₁ hz
  -- The cohomology compatibility (C) and purity of the Weil sheaf cohomology.
  obtain ⟨e₂, he₂⟩ := hC i j hj (Over.homMk Fb hFbs) hFbj
  have := D.finiteDimensional (geometricFibre k X₀) (fibreSystem X₀ D.realization L') i
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpureM : ∀ ι' : PadicAlgCl ℓ →+* ℂ, (W.weilSheaf.cohomology (i : ℤ)).IsPureOfWeightOver k
      ι' (((i : ℤ) + w : ℤ) : ℝ) := by
    intro ι'
    have h := hSmooth k ℓ X₀ W.weilSheaf W.isLisse ι' w (hpp ι') i
    rwa [show ((((i : ℤ) + w : ℤ)) : ℝ) = (w : ℝ) + ((i : ℤ) : ℝ) by push_cast; ring]
  let fb := frobeniusOperator (S := (fibreSystem X₀ D.realization L').obj) i
    (fibreFrobeniusCoefficient X₀ D.realization L' j (Over.homMk Fb hFbs) hFbj).hom
  have hz'' : Module.End.HasEigenvalue
      (LinearMap.baseChange ℂ ((limMap fb).hom.baseChange K)) z := hz'
  exact isWeilNumber_of_conj_frobenius_pow hPEW P
    (D := (fibreSystem X₀ D.realization L').obj ⋙ cohomology (geometricFibre k X₀).base.left 𝒪 i)
    fb
    ((proEtaleCohomology ℓ (geometricFibre k X₀) i).mapIso W.iso.symm ≪≫
      ((D.cohomologyIso (geometricFibre k X₀) i).app (fibreSystem X₀ D.realization L')).symm)
    _ e₂ hj (by simpa only [fb, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv,
      Category.assoc] using he₂) hq hpureM ι z hz''

end Langlands.Geometry.EtaleSmoothProperPurity
