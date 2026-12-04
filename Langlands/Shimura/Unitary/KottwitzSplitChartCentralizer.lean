import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Langlands.GroupScheme.AffinePointIso
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-!
# Split ranks of regular centralizers at a split chart

At a prime `p` where every place of `E` above `p` splits in `K`, let `gamma` be regular
semisimple, `x` stably conjugate to `gamma` and `δ` an element of the extension group whose
norm is stably conjugate to `gamma`. For every commutative `ℚ_p`-algebra `R`, the module
builds an isomorphism (`splitCentralizerEquiv`) between the centralizer of `x` in
`G(ℚ_p ⊗ R)` and the Frobenius twisted centralizer of `δ` in `G(L ⊗ R)`, natural in `R`. It
concludes that any connected reductive models of the two centralizers are isomorphic group
schemes, so they have the same split rank (`centralizerSplitRanksAgreeAt_of_split`). See the
paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain CategoryTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula

section Iterate

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (τ : AlgebraInvolution R A) {T : Type*} [CommRing T] [Algebra R T]

/-- Iterating a coefficient map on points is the coefficient map of the iterate. -/
theorem pointsMap_iterate (f : T →ₐ[R] T) (i : ℕ) (g : τ.Points T) :
    (τ.pointsMap f)^[i] g = τ.pointsMap (f ^ i) g := by
  induction i with
  | zero =>
    rw [Function.iterate_zero, id, pow_zero]
    exact (DFunLike.congr_fun (AlgebraInvolution.pointsMap_id τ) g).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, AlgebraInvolution.pointsMap_apply_apply, pow_succ']
    rfl

/-- If `f^[l]` is the identity, so is the `l`-th iterate of its coefficient map. -/
theorem pointsMap_iterate_eq_self (f : T →ₐ[R] T) (l : ℕ) (hf : ∀ t, f^[l] t = t)
    (g : τ.Points T) : (τ.pointsMap f)^[l] g = g := by
  rw [pointsMap_iterate]
  have h : f ^ l = AlgHom.id R T := AlgHom.ext fun t => by rw [AlgHom.coe_pow]; exact hf t
  rw [h]
  exact DFunLike.congr_fun (AlgebraInvolution.pointsMap_id τ) g

end Iterate

section TensorIterate

variable {F L R : Type*} [CommRing F] [CommRing L] [Algebra F L] [CommRing R] [Algebra F R]

theorem map_iterate_tmul (f : L →ₐ[F] L) (i : ℕ) (a : L) (r : R) :
    (Algebra.TensorProduct.map f (AlgHom.id F R))^[i] (a ⊗ₜ r) = f^[i] a ⊗ₜ r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      (Function.iterate_succ_apply' f i a).symm]

/-- If `f^[l]` is the identity on `L`, then `(f ⊗ id)^[l]` is the identity on `L ⊗ R`. -/
theorem map_iterate_eq_self (f : L →ₐ[F] L) (l : ℕ) (hf : ∀ a, f^[l] a = a) (t : L ⊗[F] R) :
    (Algebra.TensorProduct.map f (AlgHom.id F R))^[l] t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a r => rw [map_iterate_tmul, hf]
  | add x y hx hy => rw [iterate_map_add, hx, hy]

end TensorIterate

section IteratedNormMap

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism intertwining two twists carries ordered products to ordered products. -/
theorem map_iteratedNorm (τ : G →* G) (τ' : H →* H) (φ : G →* H)
    (hφ : ∀ g, φ (τ g) = τ' (φ g)) (l : ℕ) (u : G) :
    φ (iteratedNorm τ l u) = iteratedNorm τ' l (φ u) := by
  have hit : ∀ i, φ (τ^[i] u) = τ'^[i] (φ u) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', hφ, ih, (Function.iterate_succ_apply' τ' i (φ u)).symm]
  unfold iteratedNorm
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact hit i

end IteratedNormMap

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

section Commute

variable (c)

/-- The scalar extension of base points to a commutative `ℚ_p`-algebra `S`. -/
abbrev basePointsMap (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra (BaseField p) S]
    [IsScalarTower ℚ (BaseField p) S] :
    LocalPoints σ (rationalPrimePlace p) →* σ.rationalInvolution.Points S :=
  σ.rationalInvolution.pointsMap (IsScalarTower.toAlgHom ℚ (BaseField p) S)

omit [IsScalarTower E K A] in
/-- A coefficient map over `ℚ_p` carries the scalar extension of a base point to its scalar
extension. -/
theorem pointsMap_basePointsMap {S T : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S] [CommRing T] [Algebra ℚ T]
    [Algebra (BaseField p) T] [IsScalarTower ℚ (BaseField p) T] (f : S →ₐ[BaseField p] T)
    (x : LocalPoints σ (rationalPrimePlace p)) :
    σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) (basePointsMap S x) =
      basePointsMap T x := by
  have hc : (f.restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ (BaseField p) S) =
      IsScalarTower.toAlgHom ℚ (BaseField p) T :=
    AlgHom.ext fun s => f.commutes s
  rw [AlgebraInvolution.pointsMap_apply_apply, hc]

omit [IsScalarTower E K A] in
/-- Every algebra map out of `ℚ_p`, viewed over `ℚ`, is the structure map. -/
theorem restrictScalars_eq_toAlgHom {S : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
    (f : BaseField p →ₐ[BaseField p] S) :
    f.restrictScalars ℚ = IsScalarTower.toAlgHom ℚ (BaseField p) S :=
  AlgHom.ext fun s => f.commutes s

omit [IsScalarTower E K A] in
/-- The upper matrix components of the scalar extension of a base point. -/
theorem extensionPointsEquiv_basePointsMap (hsplit : IsSplitAbovePrime E K p) (S : Type*)
    [CommRing S] [Algebra ℚ S] [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
    (x : LocalPoints σ (rationalPrimePlace p))
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    ((extensionPointsEquiv c S hsplit (basePointsMap S x)).1 :
        UpperExtensionMatrices E K n p S) w =
      (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1).map
        (algebraMap (w.1.1.adicCompletion K) (w.1.1.adicCompletion K ⊗[BaseField p] S)) := by
  ext k l
  rw [extensionPointsEquiv_fst_val, Matrix.map_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact extensionChart_baseChange c S (x.1.1 : BaseField p ⊗[ℚ] A) w.1 k l

omit [IsScalarTower E K A] in
/-- **Commutants of a regular base point.** At a split prime, two points over a commutative
`ℚ_p`-algebra `S` that commute with the scalar extension of a base point `x` with separable
chart components commute with each other. -/
theorem commute_of_commute_basePointsMap (hsplit : IsSplitAbovePrime E K p) {S : Type*}
    [CommRing S] [Algebra ℚ S] [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S]
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {g g' : σ.rationalInvolution.Points S} (hg : Commute g (basePointsMap S x))
    (hg' : Commute g' (basePointsMap S x)) : Commute g g' := by
  classical
  have key : ∀ (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w})
      (y : σ.rationalInvolution.Points S), Commute y (basePointsMap S x) →
      Commute (((extensionPointsEquiv c S hsplit y).1 : UpperExtensionMatrices E K n p S) w)
        ((chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1).map
          (algebraMap (w.1.1.adicCompletion K) (w.1.1.adicCompletion K ⊗[BaseField p] S))) := by
    intro w y hy
    rw [← extensionPointsEquiv_basePointsMap c hsplit S x w]
    exact (hy.map (extensionPointsEquiv c S hsplit)).map
      ((Pi.evalMonoidHom (fun w : {w : FinitePlacesAbove K (rationalPrimePlace p) //
          IsUpperPlace E w} =>
          Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] S)) w).comp
        ((Units.coeHom _).comp (MonoidHom.fst _ _)))
  apply (extensionPointsEquiv c S hsplit).injective
  rw [map_mul, map_mul]
  apply Prod.ext
  · apply Units.ext
    funext w
    exact (commute_of_commute_map_of_separable (w.1.1.adicCompletion K ⊗[BaseField p] S)
      (hx w.1) (key w g hg) (key w g' hg')).eq
  · exact mul_comm _ _

end Commute

section Conjugator

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The scalar extension to the unramified extension is the base point map over it. -/
theorem extendPoints_eq_basePointsMap (x : LocalPoints σ (rationalPrimePlace p)) :
    D.extendPoints x = basePointsMap D.extension.field.Carrier x := by
  unfold TestDatum.extendPoints
  congr 1

/-- The `l`-th iterate of the Frobenius twist is the identity. -/
theorem twist_iterate_eq_self (δ : D.ExtensionPoints) :
    D.twist^[localDegree p θ nfun * j] δ = δ := by
  have h : D.twist = σ.rationalInvolution.pointsMap (D.extensionFrobenius.restrictScalars ℚ) :=
    MonoidHom.ext D.twist_eq_pointsMap
  rw [h]
  apply pointsMap_iterate_eq_self
  intro a
  change (⇑D.extension.frobenius)^[localDegree p θ nfun * j] a = a
  rw [← AlgEquiv.coe_pow, D.extension.cyclic.pow_eq_one]
  rfl

/-- The Frobenius twist fixes scalar extensions of base points. -/
theorem twist_extendPoints (x : LocalPoints σ (rationalPrimePlace p)) :
    D.twist (D.extendPoints x) = D.extendPoints x := by
  have hc : (D.extension.frobenius.toAlgHom.restrictScalars ℚ).comp D.extension.baseMap =
      D.extension.baseMap :=
    AlgHom.ext fun s => D.extension.frobenius.commutes (baseFieldEquiv p s)
  unfold TestDatum.twist TestDatum.extendPoints
  rw [AlgebraInvolution.pointsMap_apply_apply, hc]

theorem norm_eq_iteratedNorm (δ : D.ExtensionPoints) :
    D.norm δ = iteratedNorm D.twist (localDegree p θ nfun * j) δ :=
  rfl

/-- **Conjugating the norm to a base point.** At a split prime, if `x` is stably conjugate to
a regular semisimple `gamma` and the norm of `δ` is stably conjugate to `gamma`, then the
norm of `δ` is conjugate in the extension group to the scalar extension of `x`. -/
theorem exists_conj_norm_eq_extendPoints (hsplit : IsSplitAbovePrime E K p)
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hreg : IsRegularSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (hδ : D.IsNormOf gamma δ) :
    ∃ h : D.ExtensionPoints, h⁻¹ * D.norm δ * h = D.extendPoints x := by
  classical
  have hfactor : ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
      ∃ u : GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier),
        ((u⁻¹ * upperFactor D hsplit w (D.norm δ) * u :
            GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :
          Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p]
            D.extension.field.Carrier)) =
          (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1).map
            (algebraMap (w.1.1.adicCompletion K)
              (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) := by
    intro w
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : IsEmpty (Fin n) := by
        rw [hn]
        infer_instance
      exact ⟨1, Matrix.ext fun k => isEmptyElim k⟩
    have hT := isCyclicAlgebra_factorFrobenius D w.1
    obtain ⟨h1, -, -⟩ := cyclicNormLemma (w.1.1.adicCompletion K)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) (factorFrobenius D w.1)
      _ n hT
    obtain ⟨γ₀, hγ₀⟩ := h1 (upperFactor D hsplit w δ)
    have e₀ := charpoly_eq_of_isNormAssociated D hn hsplit hδ w hγ₀
    obtain ⟨z, hz⟩ := Langlands.TraceFormula.exists_units_conj_of_charpoly_separable
      (A := (γ₀ : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)))
      (B := chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1)
      (by rw [e₀, charpoly_chart_of_isStablyConjugate D.geometric hx w.1])
      (by rw [e₀]; exact separable_chart_of_isRegularSemisimple D.geometric hreg w.1)
    obtain ⟨g₁, hg₁⟩ := hγ₀
    refine ⟨g₁ * Langlands.BaseChange.baseChange _ _ n z, ?_⟩
    rw [D.map_norm_of_twist _ (upperFactor D hsplit w) (upperFactor_twist D hsplit w) δ]
    have e1 : (g₁ * Langlands.BaseChange.baseChange _ _ n z)⁻¹ *
        cyclicNorm (factorFrobenius D w.1) (localDegree p θ nfun * j) (upperFactor D hsplit w δ) *
          (g₁ * Langlands.BaseChange.baseChange _ _ n z) =
        Langlands.BaseChange.baseChange _ _ n (z⁻¹ * γ₀ * z) := by
      rw [map_mul, map_mul, map_inv, ← hg₁]
      group
    have e2 : ((z⁻¹ * γ₀ * z : GL (Fin n) (w.1.1.adicCompletion K)) :
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) =
          chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1 := by
      rw [Units.val_mul, Units.val_mul, mul_assoc, hz, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e1]
    ext k l
    rw [Matrix.map_apply, ← e2]
    rfl
  choose u hu using hfactor
  let U : (UpperExtensionMatrices E K n p D.extension.field.Carrier)ˣ :=
    { val := fun w => (u w : Matrix (Fin n) (Fin n) _)
      inv := fun w => ((u w)⁻¹ : GeneralLinear n _)
      val_inv := by
        funext w
        exact Units.mul_inv (u w)
      inv_val := by
        funext w
        exact Units.inv_mul (u w) }
  let h := (extensionPointsEquiv c D.extension.field.Carrier hsplit).symm (U, 1)
  have hhw : ∀ w, upperFactor D hsplit w h = u w := by
    intro w
    apply Units.ext
    change ((extensionPointsEquiv c D.extension.field.Carrier hsplit h).1.val) w = _
    rw [MulEquiv.apply_symm_apply]
  have hh2 : h.1.2 = 1 := by
    have := extensionPointsEquiv_snd c D.extension.field.Carrier hsplit h
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨h, ?_⟩
  apply ext_of_upperFactor D hsplit
  · intro w
    apply Units.ext
    rw [map_mul, map_mul, map_inv, hhw, hu w, extendPoints_eq_basePointsMap]
    exact (extensionPointsEquiv_basePointsMap c hsplit _ x w).symm
  · change h.1.2⁻¹ * (D.norm δ).1.2 * h.1.2 = (D.extendPoints x).1.2
    rw [hh2, inv_one, one_mul, mul_one]
    apply Units.ext
    have h1 := multiplier_norm_eq_of_isNormOf D hδ
    rw [← multiplier_eq_of_isStablyConjugate hx] at h1
    exact D.extension.embedding.injective
      (h1.trans (D.extension.embedding.commutes (baseFieldEquiv p (x.1.2 : BaseField p))).symm)

/-- **A twisted conjugate with base norm.** Under the hypotheses of
`exists_conj_norm_eq_extendPoints`, some twisted conjugate `z = h⁻¹ δ τ(h)` of `δ` has norm
equal to the scalar extension of `x` and commutes with it. -/
theorem exists_twistedConj_norm_eq_extendPoints (hsplit : IsSplitAbovePrime E K p)
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hreg : IsRegularSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (hδ : D.IsNormOf gamma δ) :
    ∃ h : D.ExtensionPoints,
      D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x ∧
        Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x) := by
  obtain ⟨h, hh⟩ := exists_conj_norm_eq_extendPoints D hsplit hreg hx hδ
  have hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x := by
    rw [norm_eq_iteratedNorm, iteratedNorm_twistedConj, twist_iterate_eq_self, ← hh]
    rfl
  refine ⟨h, hN, ?_⟩
  have hc := inv_mul_iteratedNorm_mul D.twist (localDegree p θ nfun * j)
    (h⁻¹ * δ * D.twist h) (twist_iterate_eq_self D _)
  rw [← norm_eq_iteratedNorm, hN, twist_extendPoints] at hc
  have : D.extendPoints x * (h⁻¹ * δ * D.twist h) =
      (h⁻¹ * δ * D.twist h) * D.extendPoints x := by
    calc D.extendPoints x * (h⁻¹ * δ * D.twist h)
        = (h⁻¹ * δ * D.twist h) * ((h⁻¹ * δ * D.twist h)⁻¹ * D.extendPoints x *
            (h⁻¹ * δ * D.twist h)) := by group
      _ = (h⁻¹ * δ * D.twist h) * D.extendPoints x := by rw [hc]
  exact this.symm

end Conjugator

section TestAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The fixed points of the Frobenius of the unramified extension are the scalars. -/
theorem extensionFrobenius_fixed (a : D.extension.field.Carrier) (ha : D.extensionFrobenius a = a) :
    a ∈ Set.range (algebraMap (BaseField p) D.extension.field.Carrier) :=
  RingHom.mem_range.mp (D.isCyclicAlgebra_extensionFrobeniusEquiv.2.2.2.2 a ha)

/-- The `l`-th iterate of the Frobenius of the unramified extension is the identity. -/
theorem extensionFrobenius_iterate (a : D.extension.field.Carrier) :
    (⇑D.extensionFrobenius)^[localDegree p θ nfun * j] a = a := by
  change (⇑D.extension.frobenius)^[localDegree p θ nfun * j] a = a
  rw [← AlgEquiv.coe_pow, D.extension.cyclic.pow_eq_one]
  rfl

variable (R : CommAlgCat (CommRingCat.of (BaseField p)))

/-- The coefficient map `ℚ_p ⊗ R → L ⊗ R` over a test algebra `R`. -/
abbrev testBaseMap :
    BaseField p ⊗[BaseField p] R →ₐ[BaseField p] D.extension.field.Carrier ⊗[BaseField p] R :=
  Algebra.TensorProduct.map (Algebra.ofId (BaseField p) D.extension.field.Carrier)
    (AlgHom.id (BaseField p) R)

/-- The Frobenius of the unramified extension acting on the first factor of `L ⊗ R`. -/
abbrev testFrobenius :
    D.extension.field.Carrier ⊗[BaseField p] R →ₐ[BaseField p]
      D.extension.field.Carrier ⊗[BaseField p] R :=
  Algebra.TensorProduct.map D.extensionFrobenius (AlgHom.id (BaseField p) R)

/-- The inclusion `L → L ⊗ R`. -/
abbrev testInclusion :
    D.extension.field.Carrier →ₐ[BaseField p] D.extension.field.Carrier ⊗[BaseField p] R :=
  Algebra.TensorProduct.includeLeft

theorem testFrobenius_comp_testBaseMap :
    (testFrobenius D R).comp (testBaseMap D R) = testBaseMap D R := by
  apply AlgHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a r =>
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.ofId_apply, AlgHom.commutes]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem testFrobenius_comp_testInclusion :
    (testFrobenius D R).comp (testInclusion D R) =
      (testInclusion D R).comp D.extensionFrobenius :=
  AlgHom.ext fun _ => rfl

theorem testFrobenius_iterate (t : D.extension.field.Carrier ⊗[BaseField p] R) :
    (⇑(testFrobenius D R))^[localDegree p θ nfun * j] t = t :=
  map_iterate_eq_self D.extensionFrobenius _ (extensionFrobenius_iterate D) t

theorem testBaseMap_injective : Function.Injective (testBaseMap D R) :=
  tensorProductMap_id_injective (algebraMap (BaseField p) D.extension.field.Carrier).injective

theorem testFrobenius_fixed (t : D.extension.field.Carrier ⊗[BaseField p] R)
    (ht : testFrobenius D R t = t) : t ∈ Set.range (testBaseMap D R) :=
  tensorProductMap_fixed_mem_range D.extensionFrobenius (extensionFrobenius_fixed D) t ht

/-- A coefficient map on `L ⊗ R` induced by a morphism of test algebras commutes with the
coefficient map from `ℚ_p ⊗ R`. -/
theorem tensorMap_comp_testBaseMap {R R' : CommAlgCat (CommRingCat.of (BaseField p))}
    (f : R ⟶ R') :
    (Algebra.TensorProduct.map (AlgHom.id (BaseField p) D.extension.field.Carrier) f.hom).comp
        (testBaseMap D R) =
      (testBaseMap D R').comp
        (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (BaseField p)) f.hom) := by
  apply AlgHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem tensorMap_comp_testInclusion {R R' : CommAlgCat (CommRingCat.of (BaseField p))}
    (f : R ⟶ R') :
    (Algebra.TensorProduct.map (AlgHom.id (BaseField p) D.extension.field.Carrier) f.hom).comp
        (testInclusion D R) = testInclusion D R' := by
  apply AlgHom.ext
  intro a
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  rfl

omit [IsScalarTower E K A] in
theorem pointsMap_restrictScalars_comp {S T U : Type*} [CommRing S] [Algebra ℚ S]
    [Algebra (BaseField p) S] [IsScalarTower ℚ (BaseField p) S] [CommRing T] [Algebra ℚ T]
    [Algebra (BaseField p) T] [IsScalarTower ℚ (BaseField p) T] [CommRing U] [Algebra ℚ U]
    [Algebra (BaseField p) U] [IsScalarTower ℚ (BaseField p) U]
    (f : S →ₐ[BaseField p] T) (g : T →ₐ[BaseField p] U) (y : σ.rationalInvolution.Points S) :
    σ.rationalInvolution.pointsMap (g.restrictScalars ℚ)
        (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) y) =
      σ.rationalInvolution.pointsMap ((g.comp f).restrictScalars ℚ) y := by
  rw [AlgebraInvolution.pointsMap_apply_apply]
  rfl

variable {D R}

/-- The inclusion `L → L ⊗ R` intertwines the Frobenius twist with the Frobenius of `L ⊗ R`. -/
theorem testInclusion_twist (g : D.ExtensionPoints) :
    σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) (D.twist g) =
      σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ)
        (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) g) := by
  rw [D.twist_eq_pointsMap, pointsMap_restrictScalars_comp, pointsMap_restrictScalars_comp,
    testFrobenius_comp_testInclusion]

theorem testInclusion_norm (z : D.ExtensionPoints) :
    σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) (D.norm z) =
      iteratedNorm (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
        (localDegree p θ nfun * j)
        (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z) := by
  rw [norm_eq_iteratedNorm]
  exact map_iteratedNorm D.twist _ _ testInclusion_twist _ z

/-- **The twisted centralizer of a twisted conjugate with base norm.** Let `z` be an extension
point whose norm is the scalar extension of a base point `x` with separable chart components,
and which commutes with it. Over `L ⊗ R`, the Frobenius twisted centralizer of `z` consists
exactly of the scalar extensions of the points over `ℚ_p ⊗ R` commuting with `x`. -/
theorem mem_twistedCentralizer_testFrobenius_iff (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {z : D.ExtensionPoints} (hN : D.norm z = D.extendPoints x)
    (hC : Commute z (D.extendPoints x))
    (a : σ.rationalInvolution.Points (D.extension.field.Carrier ⊗[BaseField p] R)) :
    a ∈ twistedCentralizer (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
        (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z) ↔
      ∃ s : σ.rationalInvolution.Points (BaseField p ⊗[BaseField p] R),
        Commute s (basePointsMap (BaseField p ⊗[BaseField p] R) x) ∧
          σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s = a := by
  have hinj : Function.Injective ((testBaseMap D R).restrictScalars ℚ) := testBaseMap_injective D R
  have hιx : σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ)
      (basePointsMap (BaseField p ⊗[BaseField p] R) x) =
        basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x :=
    pointsMap_basePointsMap (testBaseMap D R) x
  have hix : σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ)
      (D.extendPoints x) = basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x := by
    rw [extendPoints_eq_basePointsMap]
    exact pointsMap_basePointsMap (testInclusion D R) x
  have hzC : Commute (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z)
      (basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x) := by
    rw [← hix]
    exact hC.map _
  have hNz : iteratedNorm (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
      (localDegree p θ nfun * j)
      (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z) =
        basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x := by
    rw [← testInclusion_norm, hN, hix]
  have hΦι : ∀ s, σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ)
      (σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s) =
        σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s := by
    intro s
    rw [pointsMap_restrictScalars_comp, testFrobenius_comp_testBaseMap]
  constructor
  · intro ha
    rw [mem_twistedCentralizer] at ha
    have hax : Commute a (basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x) := by
      have h1 := iteratedNorm_twistedConj
        (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
        (localDegree p θ nfun * j) a
        (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z)
      rw [ha, hNz, pointsMap_iterate_eq_self σ.rationalInvolution
        ((testFrobenius D R).restrictScalars ℚ) _ (testFrobenius_iterate D R)] at h1
      calc a * basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x
          = a * (a⁻¹ * basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x * a) := by
            rw [← h1]
        _ = basePointsMap (D.extension.field.Carrier ⊗[BaseField p] R) x * a := by group
    have haz := commute_of_commute_basePointsMap c hsplit hx hax hzC
    have hfix : σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ) a = a := by
      have h3 : σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z *
          (a⁻¹ * σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ) a) =
            σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z * 1 := by
        rw [mul_one, ← mul_assoc, ← haz.inv_left.eq]
        exact ha
      have h4 := mul_left_cancel h3
      rw [inv_mul_eq_one] at h4
      exact h4.symm
    obtain ⟨s, rfl⟩ := AlgebraInvolution.exists_pointsMap_eq_of_fixed σ.rationalInvolution hinj
      ((testFrobenius D R).restrictScalars ℚ) (testFrobenius_fixed D R) a hfix
    refine ⟨s, ?_, rfl⟩
    have h2 : σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ)
        (s * basePointsMap (BaseField p ⊗[BaseField p] R) x) =
          σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ)
            (basePointsMap (BaseField p ⊗[BaseField p] R) x * s) := by
      rw [map_mul, map_mul, hιx]
      exact hax.eq
    exact AlgebraInvolution.pointsMap_injective σ.rationalInvolution hinj h2
  · rintro ⟨s, hs, rfl⟩
    rw [mem_twistedCentralizer, hΦι]
    have hsz : Commute (σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s)
        (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) z) := by
      refine commute_of_commute_basePointsMap c hsplit hx ?_ hzC
      rw [← hιx]
      exact hs.map _
    rw [mul_assoc, ← hsz.eq, inv_mul_cancel_left]

variable (R) in
/-- Membership in the ordinary centralizer over a test algebra is commutation with the scalar
extension. -/
theorem mem_centralizerOn_id_iff (x : LocalPoints σ (rationalPrimePlace p))
    (s : σ.rationalInvolution.Points (BaseField p ⊗[BaseField p] R)) :
    s ∈ centralizerOn (p := p) (AlgHom.id (BaseField p) (BaseField p)) x R ↔
      Commute s (basePointsMap (BaseField p ⊗[BaseField p] R) x) := by
  have hid : σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) (BaseField p))
        (AlgHom.id (BaseField p) R)).restrictScalars ℚ) = MonoidHom.id _ := by
    rw [Algebra.TensorProduct.map_id]
    exact AlgebraInvolution.pointsMap_id _
  have hx : σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.includeLeft : BaseField p →ₐ[BaseField p]
        BaseField p ⊗[BaseField p] R).restrictScalars ℚ) x =
          basePointsMap (BaseField p ⊗[BaseField p] R) x := by
    rw [restrictScalars_eq_toAlgHom]
  change s⁻¹ * _ * σ.rationalInvolution.pointsMap _ s = _ ↔ _
  rw [hid, MonoidHom.id_apply, hx]
  constructor
  · intro h
    calc s * basePointsMap (BaseField p ⊗[BaseField p] R) x
        = s * (s⁻¹ * basePointsMap (BaseField p ⊗[BaseField p] R) x * s) := by rw [h]
      _ = basePointsMap (BaseField p ⊗[BaseField p] R) x * s := by group
  · intro h
    rw [mul_assoc, ← h.eq, inv_mul_cancel_left]

variable (D R) in
/-- Scalar extension from `ℚ_p ⊗ R` to `L ⊗ R` followed by conjugation by the image of `h`. -/
def splitCentralizerHom (h : D.ExtensionPoints) :
    σ.rationalInvolution.Points (BaseField p ⊗[BaseField p] R) →*
      σ.rationalInvolution.Points (D.extension.field.Carrier ⊗[BaseField p] R) :=
  (MulAut.conj (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ)
    h)).toMonoidHom.comp
    (σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ))

theorem splitCentralizerHom_apply (h : D.ExtensionPoints)
    (s : σ.rationalInvolution.Points (BaseField p ⊗[BaseField p] R)) :
    splitCentralizerHom D R h s =
      σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) h *
        σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s *
          (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) h)⁻¹ :=
  rfl

theorem splitCentralizerHom_injective (h : D.ExtensionPoints) :
    Function.Injective (splitCentralizerHom D R h) := by
  intro s s' hs
  rw [splitCentralizerHom_apply, splitCentralizerHom_apply, mul_left_inj, mul_right_inj] at hs
  exact AlgebraInvolution.pointsMap_injective σ.rationalInvolution (testBaseMap_injective D R) hs

/-- **The ordinary centralizer maps onto the twisted centralizer.** Under the conclusion of
`exists_twistedConj_norm_eq_extendPoints`, the image of the centralizer of `x` over `ℚ_p ⊗ R`
under `splitCentralizerHom` is the Frobenius twisted centralizer of `δ` over `L ⊗ R`. -/
theorem map_centralizerOn (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) :
    (centralizerOn (p := p) (AlgHom.id (BaseField p) (BaseField p)) x R).map
        (splitCentralizerHom D R h) =
      centralizerOn (p := p) D.extensionFrobenius δ R := by
  ext a
  rw [Subgroup.mem_map]
  have hz : σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ)
      (h⁻¹ * δ * D.twist h) =
        twistedConj (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
          (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) h)
          (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) δ) := by
    rw [map_mul, map_mul, map_inv, testInclusion_twist]
    rfl
  change _ ↔ a ∈ twistedCentralizer
    (σ.rationalInvolution.pointsMap ((testFrobenius D R).restrictScalars ℚ))
    (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) δ)
  rw [← conj_mem_twistedCentralizer_iff, ← hz,
    mem_twistedCentralizer_testFrobenius_iff hsplit hx hN hC]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, (mem_centralizerOn_id_iff R x s).mp hs, ?_⟩
    rw [splitCentralizerHom_apply]
    group
  · rintro ⟨s, hs, hsa⟩
    refine ⟨s, (mem_centralizerOn_id_iff R x s).mpr hs, ?_⟩
    rw [splitCentralizerHom_apply, hsa]
    group

variable (D R) in
/-- **The centralizer isomorphism over a test algebra.** At a split prime, under the conclusion
of `exists_twistedConj_norm_eq_extendPoints`, the centralizer of `x` over `ℚ_p ⊗ R` is
isomorphic to the Frobenius twisted centralizer of `δ` over `L ⊗ R`, through
`splitCentralizerHom`. -/
def splitCentralizerEquiv (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) :
    centralizerOn (p := p) (AlgHom.id (BaseField p) (BaseField p)) x R ≃*
      centralizerOn (p := p) D.extensionFrobenius δ R :=
  ((centralizerOn (p := p) (AlgHom.id (BaseField p) (BaseField p)) x R).equivMapOfInjective
    (splitCentralizerHom D R h) (splitCentralizerHom_injective h)).trans
    (MulEquiv.subgroupCongr (map_centralizerOn hsplit hx hN hC))

theorem splitCentralizerEquiv_apply (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x))
    (s : centralizerOn (p := p) (AlgHom.id (BaseField p) (BaseField p)) x R) :
    (splitCentralizerEquiv D R hsplit hx hN hC s).val = splitCentralizerHom D R h s.val :=
  rfl

/-- `splitCentralizerHom` is natural in the test algebra. -/
theorem splitCentralizerHom_natural {R R' : CommAlgCat (CommRingCat.of (BaseField p))}
    (f : R ⟶ R') (h : D.ExtensionPoints)
    (s : σ.rationalInvolution.Points (BaseField p ⊗[BaseField p] R)) :
    σ.rationalInvolution.pointsMap
        ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) D.extension.field.Carrier)
          f.hom).restrictScalars ℚ) (splitCentralizerHom D R h s) =
      splitCentralizerHom D R' h (σ.rationalInvolution.pointsMap
        ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) (BaseField p))
          f.hom).restrictScalars ℚ) s) := by
  have e1 : σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) D.extension.field.Carrier)
        f.hom).restrictScalars ℚ)
      (σ.rationalInvolution.pointsMap ((testInclusion D R).restrictScalars ℚ) h) =
        σ.rationalInvolution.pointsMap ((testInclusion D R').restrictScalars ℚ) h := by
    rw [pointsMap_restrictScalars_comp, tensorMap_comp_testInclusion]
  have e2 : σ.rationalInvolution.pointsMap
      ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) D.extension.field.Carrier)
        f.hom).restrictScalars ℚ)
      (σ.rationalInvolution.pointsMap ((testBaseMap D R).restrictScalars ℚ) s) =
        σ.rationalInvolution.pointsMap ((testBaseMap D R').restrictScalars ℚ)
          (σ.rationalInvolution.pointsMap
            ((Algebra.TensorProduct.map (AlgHom.id (BaseField p) (BaseField p))
              f.hom).restrictScalars ℚ) s) := by
    rw [pointsMap_restrictScalars_comp, pointsMap_restrictScalars_comp,
      tensorMap_comp_testBaseMap]
  rw [splitCentralizerHom_apply, splitCentralizerHom_apply, map_mul, map_mul, map_inv, e1, e2]

end TestAlgebra

/-- **Part 3 at a split prime.** At a prime `p` where every place of `E` above `p` splits in
`K`, for regular semisimple `gamma`, any connected reductive models of the centralizer of an
element stably conjugate to `gamma` and of the Frobenius twisted centralizer of an element whose
norm is stably conjugate to `gamma` are isomorphic group schemes over `ℚ_p`, so they have the
same split rank. -/
theorem centralizerSplitRanksAgreeAt_of_split (hsplit : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hreg : IsRegularSemisimple D.geometric gamma) : CentralizerSplitRanksAgreeAt D gamma := by
  intro x δ hx hδ IF IU
  obtain ⟨h, hN, hC⟩ := exists_twistedConj_norm_eq_extendPoints D hsplit hreg hx hδ
  have hxs : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable := by
    intro w
    rw [charpoly_chart_of_isStablyConjugate D.geometric hx w]
    exact separable_chart_of_isRegularSemisimple D.geometric hreg w
  have := IF.affine
  have := IU.affine
  apply GroupScheme.splitRank_eq_of_iso
  refine GroupScheme.isoOfAffinePoints (fun R => (IF.points R).trans
    ((splitCentralizerEquiv D R hsplit hxs hN hC).trans (IU.points R).symm)) ?_
  intro R R' f v
  apply (IU.points R').injective
  apply Subtype.ext
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [GroupScheme.affinePointMap_apply IU.group f, IU.naturality, MulEquiv.apply_symm_apply,
    splitCentralizerEquiv_apply, splitCentralizerEquiv_apply,
    GroupScheme.affinePointMap_apply IF.group f, IF.naturality, splitCentralizerHom_natural]

end Langlands.Shimura.KottwitzLocal
