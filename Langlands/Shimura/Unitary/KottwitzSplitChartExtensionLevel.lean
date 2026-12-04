import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates

/-!
# The extension level of a split chart in factor coordinates

For a test datum `D` of an unramified chart at a prime `p` where every place of `E` above `p`
splits in `K`, this module describes the extension level `D.extensionSubgroup` through the
components `upperFactor D hsplit w δ ∈ GL_n(K_w ⊗[ℚ_p] L)` at the upper places and the
multiplier. A point lies in the level exactly when, for each upper place `w` and each `r`, the
entries of its `w`-component and of the inverse, moved by the `r`-th power of Frobenius and
mapped to `ℚ̄_p` by `k ⊗ l ↦ ι_w(k) e_L(l)`, are integral, and the multiplier and its inverse
are integral. For twisted coordinates of `K_w ⊗[ℚ_p] L` in the factor field, the condition
over all `r` is integrality of the coordinates. See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

section Galois

variable {p : ℕ} [Fact p.Prime]

/-- Automorphisms of `ℚ̄_p` over `ℚ_p` preserve integrality. -/
theorem algEquiv_mem_geometricIntegers_iff (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (y : PadicAlgCl p) : γ y ∈ geometricIntegers p ↔ y ∈ geometricIntegers p := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, padicAlgCl_valuation_algEquiv]

end Galois

section Labels

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

/-- The extension has characteristic zero, which gives it its `ℚ`-algebra structure. -/
local instance padicFieldCharZero (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst

variable (p θ) in
/-- A chosen complex embedding of `K` whose place above `p` is `w`. -/
def placeLabel (w : FinitePlacesAbove K (rationalPrimePlace p)) : K →+* ℂ :=
  (harrisPlace_surjective p θ w).choose

variable (p θ) in
theorem harrisPlace_placeLabel (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    harrisPlace p θ (placeLabel p θ w) = w :=
  (harrisPlace_surjective p θ w).choose_spec

variable (C : GeometricChart c θ)

/-- The place embedding of a label `i`, at a place `w` equal to the place of `i`. -/
def labelAlgHom (hn : 0 < n) (i : K →+* ℂ) {w : FinitePlacesAbove K (rationalPrimePlace p)}
    (h : harrisPlace p θ i = w) : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p :=
  h ▸ placeAlgHom C hn i

theorem labelAlgHom_mem_iff (hn : 0 < n) (i : K →+* ℂ)
    {w : FinitePlacesAbove K (rationalPrimePlace p)} (h : harrisPlace p θ i = w)
    (x : w.1.adicCompletion K) :
    labelAlgHom C hn i h x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K := by
  subst h
  exact C.integers i x

/-- The place embedding at `w` of the chosen label of `w`. -/
def placeLabelAlgHom (hn : 0 < n) (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p :=
  labelAlgHom C hn (placeLabel p θ w) (harrisPlace_placeLabel p θ w)

theorem placeLabelAlgHom_mem_iff (hn : 0 < n) (w : FinitePlacesAbove K (rationalPrimePlace p))
    (x : w.1.adicCompletion K) :
    placeLabelAlgHom C hn w x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K :=
  labelAlgHom_mem_iff C hn _ _ x

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The geometric coordinates of an extension point at a label `i` are the entries of its chart
at the place of `i`, mapped to `ℚ̄_p` by `k ⊗ l ↦ ι_i(k) e_L(l)`. -/
theorem pointMatrices_eq_factorTensorEmbedding (hn : 0 < n) (i : K →+* ℂ)
    {w : FinitePlacesAbove K (rationalPrimePlace p)} (h : harrisPlace p θ i = w)
    (g : D.ExtensionPoints) (a b : Fin n) :
    pointMatrices C (D.extension.embedding.restrictScalars ℚ) g i a b =
      factorTensorEmbedding D w (labelAlgHom C hn i h)
        (extensionChart c D.extension.field.Carrier
          (g.1.1 : D.extension.field.Carrier ⊗[ℚ] A) w a b) := by
  subst h
  change C.coordinatesOver (D.extension.embedding.restrictScalars ℚ)
    (g.1.1 : D.extension.field.Carrier ⊗[ℚ] A) i a b = _
  rw [← extensionChart_map_placeTensorEmbedding C D hn i, Matrix.map_apply]
  rfl

/-- Changing coefficients by Frobenius, then by the embedding of the extension, then by
geometric Frobenius, is changing coefficients by the embedding. -/
theorem changeCoefficients_frobenius_embedding (x : D.extension.field.Carrier ⊗[ℚ] A) :
    AlgebraInvolution.changeCoefficients ((geometricFrobenius p).toAlgHom.restrictScalars ℚ)
        (AlgebraInvolution.changeCoefficients (D.extension.embedding.restrictScalars ℚ)
          (AlgebraInvolution.changeCoefficients
            (D.extension.frobenius.toAlgHom.restrictScalars ℚ) x)) =
      AlgebraInvolution.changeCoefficients (D.extension.embedding.restrictScalars ℚ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    simp only [AlgebraInvolution.changeCoefficients_tmul]
    congr 1
    change geometricFrobenius p (D.extension.embedding (D.extension.frobenius l)) =
      D.extension.embedding l
    rw [D.extension.arithmetic, AlgEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Moving a label by Frobenius corresponds to the Frobenius twist of the point, up to
geometric Frobenius on the coordinates. -/
theorem pointMatrices_frobeniusPerm (hn : 0 < n) (δ : D.ExtensionPoints) (i : K →+* ℂ)
    (a b : Fin n) :
    pointMatrices C (D.extension.embedding.restrictScalars ℚ) δ (frobeniusPerm K p θ i) a b =
      geometricFrobenius p
        (pointMatrices C (D.extension.embedding.restrictScalars ℚ) (D.twist δ) i a b) := by
  have hg := C.coordinates_galois hn (geometricFrobenius p)
    (AlgebraInvolution.changeCoefficients (D.extension.embedding.restrictScalars ℚ)
      ((D.twist δ).1.1 : D.extension.field.Carrier ⊗[ℚ] A)) i a b
  rw [GeometricChart.galoisCMEmbeddingPerm_frobenius] at hg
  have htw : ((D.twist δ).1.1 : D.extension.field.Carrier ⊗[ℚ] A) =
      AlgebraInvolution.changeCoefficients (D.extension.frobenius.toAlgHom.restrictScalars ℚ)
        (δ.1.1 : D.extension.field.Carrier ⊗[ℚ] A) :=
    rfl
  rw [htw, changeCoefficients_frobenius_embedding] at hg
  exact hg

theorem pointMatrices_frobeniusPerm_pow (hn : 0 < n) (r : ℕ) (δ : D.ExtensionPoints)
    (i : K →+* ℂ) (a b : Fin n) :
    pointMatrices C (D.extension.embedding.restrictScalars ℚ) δ
        ((frobeniusPerm K p θ ^ r) i) a b =
      (geometricFrobenius p ^ r)
        (pointMatrices C (D.extension.embedding.restrictScalars ℚ) (D.twist^[r] δ) i a b) := by
  induction r generalizing δ with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ' (frobeniusPerm K p θ), Equiv.Perm.mul_apply, pointMatrices_frobeniusPerm C D hn,
      ih, Function.iterate_succ_apply, pow_succ' (geometricFrobenius p), AlgEquiv.mul_apply]

variable (hsplit : IsSplitAbovePrime E K p)

theorem upperFactor_twist_iterate (w : UpperPlace E K p) (r : ℕ) (δ : D.ExtensionPoints)
    (a b : Fin n) :
    (upperFactor D hsplit w (D.twist^[r] δ) :
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
        a b =
      (factorFrobenius D w.1 ^ r)
        ((upperFactor D hsplit w δ :
          Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
          a b) := by
  induction r generalizing δ with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', upperFactor_twist, entrywiseAut_apply_apply, ih,
      pow_succ' (factorFrobenius D w.1), AlgEquiv.mul_apply]

/-- The Frobenius-moved entries of the component at `w`, mapped to `ℚ̄_p` by the chosen label
and moved back by geometric Frobenius, are the geometric coordinates at a label of `w`. -/
theorem geometricFrobenius_pow_factorTensorEmbedding (hn : 0 < n) (w : UpperPlace E K p)
    (r : ℕ) (δ : D.ExtensionPoints) (a b : Fin n) :
    (geometricFrobenius p ^ r) (factorTensorEmbedding D w.1 (placeLabelAlgHom C hn w.1)
        ((factorFrobenius D w.1 ^ r)
          ((upperFactor D hsplit w δ :
            Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p]
              D.extension.field.Carrier)) a b))) =
      pointMatrices C (D.extension.embedding.restrictScalars ℚ) δ
        ((frobeniusPerm K p θ ^ r) (placeLabel p θ w.1)) a b := by
  rw [pointMatrices_frobeniusPerm_pow C D hn, ← upperFactor_twist_iterate D hsplit,
    upperFactor_val, pointMatrices_eq_factorTensorEmbedding C D hn _
      (harrisPlace_placeLabel p θ w.1)]
  rfl

/-- At a split prime, a point of the test datum's group lies in the extension level if and
only if, at every upper place `w` and for every `r`, the entries of its `w`-component and of
the `w`-component of its inverse, moved by the `r`-th power of Frobenius and mapped to `ℚ̄_p` by
the chosen label of `w`, are integral, and the multiplier and its inverse are integral. -/
theorem mem_extensionSubgroup_iff (hn : 0 < n) (δ : D.ExtensionPoints) :
    δ ∈ D.extensionSubgroup ↔
      (∀ (w : UpperPlace E K p) (r : ℕ) (a b : Fin n),
        factorTensorEmbedding D w.1 (placeLabelAlgHom D.geometric hn w.1)
            ((factorFrobenius D w.1 ^ r)
              ((upperFactor D hsplit w δ :
                Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p]
                  D.extension.field.Carrier)) a b)) ∈ geometricIntegers p ∧
          factorTensorEmbedding D w.1 (placeLabelAlgHom D.geometric hn w.1)
            ((factorFrobenius D w.1 ^ r)
              ((upperFactor D hsplit w δ⁻¹ :
                Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p]
                  D.extension.field.Carrier)) a b)) ∈ geometricIntegers p) ∧
      D.extension.embedding.restrictScalars ℚ
          (AlgebraInvolution.Points.multiplier σ.rationalInvolution
            D.extension.field.Carrier δ : D.extension.field.Carrier) ∈ geometricIntegers p ∧
      D.extension.embedding.restrictScalars ℚ
          (AlgebraInvolution.Points.multiplier σ.rationalInvolution
            D.extension.field.Carrier δ⁻¹ : D.extension.field.Carrier) ∈
        geometricIntegers p := by
  rw [TestDatum.extensionSubgroup,
    mem_integralLevel_iff_upper D.geometric (D.extension.embedding.restrictScalars ℚ) hn hsplit]
  refine and_congr ?_ Iff.rfl
  have hγ : ∀ (r : ℕ) (y : PadicAlgCl p),
      (geometricFrobenius p ^ r) y ∈ geometricIntegers p ↔ y ∈ geometricIntegers p :=
    fun r y => algEquiv_mem_geometricIntegers_iff _ y
  constructor
  · intro h w r a b
    have hi : IsUpperPlace E (harrisPlace p θ ((frobeniusPerm K p θ ^ r) (placeLabel p θ w.1))) := by
      rw [harrisPlace_frobeniusPerm_pow, harrisPlace_placeLabel]
      exact w.2
    obtain ⟨h1, h2⟩ := h _ hi a b
    refine ⟨(hγ r _).mp ?_, (hγ r _).mp ?_⟩
    · rw [geometricFrobenius_pow_factorTensorEmbedding D.geometric D hsplit hn]
      exact h1
    · rw [geometricFrobenius_pow_factorTensorEmbedding D.geometric D hsplit hn]
      exact h2
  · intro h i hi a b
    let w : UpperPlace E K p := ⟨harrisPlace p θ i, hi⟩
    obtain ⟨r, hr⟩ := ((frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ D.cmUnramified
      (placeLabel p θ w.1)).2 i).mp (harrisPlace_placeLabel p θ w.1).symm
    obtain ⟨h1, h2⟩ := h w r a b
    rw [← hγ r, geometricFrobenius_pow_factorTensorEmbedding D.geometric D hsplit hn, hr] at h1 h2
    exact ⟨h1, h2⟩

end Labels

section FactorField

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorFieldAlgebra factorField_isScalarTower factorAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- An element of the extension is integral for its canonical data exactly when its image in
`ℚ̄_p` is integral. -/
theorem extension_mem_integers_iff (l : D.extension.field.Carrier) :
    l ∈ D.extension.field.canonicalTopologicalData.Integers ↔
      D.extension.embedding l ∈ geometricIntegers p := by
  rw [← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    mem_geometricIntegers_iff_norm_le_one, norm_padicAlgHom_eq]

variable (w : FinitePlacesAbove K (rationalPrimePlace p))
  (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)

/-- An element of the factor field is integral for its canonical data exactly when it is
integral in `ℚ̄_p`. -/
theorem factorField_mem_integers_iff (t : (factorField D w e).Carrier) :
    t ∈ (factorField D w e).canonicalTopologicalData.Integers ↔
      factorFieldVal D w e t ∈ geometricIntegers p := by
  rw [← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    mem_geometricIntegers_iff_norm_le_one, norm_padicAlgHom_eq]

/-- Automorphisms of the factor field over `K_w` preserve its integers. -/
theorem factorField_algEquiv_mem_integers_iff
    (τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier)
    (t : (factorField D w e).Carrier) :
    τ t ∈ (factorField D w e).canonicalTopologicalData.Integers ↔
      t ∈ (factorField D w e).canonicalTopologicalData.Integers := by
  rw [← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    ← PadicField.TopologicalData.canonicalNorm_le_one_iff_mem_integers,
    ← norm_padicAlgHom_eq _ (factorFieldVal D w e) (τ t),
    ← norm_padicAlgHom_eq _ ((factorFieldVal D w e).comp (τ.toAlgHom.restrictScalars ℚ_[p])) t]
  rfl

theorem factorFrobeniusOver_pow_apply (r : ℕ)
    (x : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    (factorFrobeniusOver D w ^ r) x = (factorFrobenius D w ^ r) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]
    rfl

/-- For twisted coordinates `cc` of `K_w ⊗ L` in the factor field, with shift and wrap
relations, integrality in `ℚ̄_p` of all Frobenius translates of `z` is integrality of the
coordinates of `z`. -/
theorem forall_factorTensorEmbedding_mem_iff {m : ℕ}
    (cc : (w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) ≃ₐ[(splitPlaceField w).Carrier]
      (Fin (m + 1) → (factorField D w e).Carrier))
    (τ : (factorField D w e).Carrier ≃ₐ[(splitPlaceField w).Carrier] (factorField D w e).Carrier)
    (hcoord : ∀ x (i : Fin (m + 1)),
      cc x i = factorProjection D w e ((factorFrobeniusOver D w ^ (i : ℕ)) x))
    (hshift : ∀ x (i : Fin m), cc (factorFrobeniusOver D w x) i.castSucc = cc x i.succ)
    (hwrap : ∀ x, cc (factorFrobeniusOver D w x) (Fin.last m) = τ (cc x 0))
    (z : w.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :
    (∀ r : ℕ, factorTensorEmbedding D w e ((factorFrobenius D w ^ r) z) ∈ geometricIntegers p) ↔
      ∀ i, cc z i ∈ (factorField D w e).canonicalTopologicalData.Integers := by
  have hproj : ∀ y, factorTensorEmbedding D w e y = factorFieldVal D w e (factorProjection D w e y) :=
    fun _ => rfl
  have key : ∀ r : ℕ, ∃ i : Fin (m + 1), ∀ x,
      factorProjection D w e ((factorFrobenius D w ^ r) x) ∈
          (factorField D w e).canonicalTopologicalData.Integers ↔
        cc x i ∈ (factorField D w e).canonicalTopologicalData.Integers := by
    intro r
    induction r with
    | zero =>
      refine ⟨0, fun x => ?_⟩
      rw [hcoord x 0, Fin.val_zero, pow_zero, pow_zero]
      rfl
    | succ r ih =>
      obtain ⟨i, hi⟩ := ih
      induction i using Fin.lastCases with
      | last =>
        refine ⟨0, fun x => ?_⟩
        rw [pow_succ, AlgEquiv.mul_apply, hi,
          show factorFrobenius D w x = factorFrobeniusOver D w x from rfl, hwrap,
          factorField_algEquiv_mem_integers_iff]
      | cast i' =>
        refine ⟨i'.succ, fun x => ?_⟩
        rw [pow_succ, AlgEquiv.mul_apply, hi,
          show factorFrobenius D w x = factorFrobeniusOver D w x from rfl, hshift]
  constructor
  · intro h i
    rw [factorField_mem_integers_iff, hcoord, factorFrobeniusOver_pow_apply, ← hproj]
    exact h i
  · intro h r
    obtain ⟨i, hi⟩ := key r
    rw [hproj, ← factorField_mem_integers_iff, hi]
    exact h i

end FactorField

end Langlands.Shimura.KottwitzLocal
