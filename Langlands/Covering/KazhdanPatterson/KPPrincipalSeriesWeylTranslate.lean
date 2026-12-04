import Langlands.Covering.KazhdanPatterson.KPSimpleKernelExplicit
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeylTranslateReduction
import Langlands.Covering.KazhdanPatterson.KPSteinbergCorootDefect
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverCentre

/-! # Weyl-translate genuine principal series are isomorphic -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (ne_of_succ)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Simple

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The root character of the Weyl twist by a lift of the transposition of `k` and `k'`, at the
same pair of positions, is the inverse root character. -/
theorem kpRootPowerCharacter_weylTwist_simple {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) :
    kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg).centralCharacter k k' =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k')⁻¹ := by
  rw [centralCharacter_weylTwist, kpRootPowerCharacter_weylTwist σ H c n hA hσ hg]
  have h1 : (simpleReflection k k').symm k = k' := by
    simp [simpleReflection, Equiv.swap_apply_left]
  have h2 : (simpleReflection k k').symm k' = k := by
    simp [simpleReflection, Equiv.swap_apply_right]
  rw [h1, h2, kpRootPowerCharacter_swap]

include hA hσ in
/-- **The composite of two regularized operators.** Under the hypotheses of
`exists_compositeSimpleScalar_eq_ne_zero`, let `A` be an intertwiner into the Weyl twist with the
scalar values of the regularized operator of `P`, and `B` one out of the Weyl twist with the
scalar values of the regularized operator of the twist for `g⁻¹`. Then the scalar values of
`B ∘ A` are a nonzero multiple `C` of those of the identity. -/
theorem exists_scalarValue_comp_eq_ne_zero [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hP : kpWeylTwist σ hg P.centralCharacter ≠ P.centralCharacter)
    (hD : KPCorootSectionDefect σ (ne_of_succ hk))
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) → ∃ u : Fˣ, u ^ n = a) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n)
    (hχ₁ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠ 1)
    (hχ₂ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      kpAbsoluteValueCharacter F)
    (hχ₃ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      (kpAbsoluteValueCharacter F)⁻¹)
    (A : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hAs : ∀ f x, (P.weylTwist hg).scalarValue hn (A f) x =
      P.regularizedSimpleScalar hn hk hg H c hA hσ μ f x)
    (B : KPPrincipalSeriesIntertwiner hn (P.weylTwist hg)
      ((P.weylTwist hg).weylTwist (projection_inv_of_simpleReflection hg)))
    (hBs : ∀ f x, ((P.weylTwist hg).weylTwist
        (projection_inv_of_simpleReflection hg)).scalarValue hn (B f) x =
      (P.weylTwist hg).regularizedSimpleScalar hn hk (projection_inv_of_simpleReflection hg)
        H c hA hσ μ f x) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ f x, ((P.weylTwist hg).weylTwist
        (projection_inv_of_simpleReflection hg)).scalarValue hn (B (A f)) x =
      C * P.scalarValue hn f x := by
  obtain ⟨C, hC, hCf⟩ := P.exists_compositeSimpleScalar_eq_ne_zero hn hk hg H c hA hσ μ hP hD
    hrad hζ hχ₁ hχ₂ hχ₃
  refine ⟨C, hC, fun f x => ?_⟩
  rw [hBs, regularizedSimpleScalar_of_scalarValue_eq hn P hk hg H c hA hσ μ A hAs f x, hCf]

include hA hσ in
/-- **The rank-one Weyl-translate isomorphism.** Let the symbol `H` be skew with left radical
the `n`-th powers, let the canonical coroot lift at the simple root `(k, k + 1)` have the
cocycle defect of the section, and let `F` contain a primitive `n`-th root of unity. If the
root character `χ_α` of the central character of `P` at `(k, k + 1)` is neither the absolute
value character nor its inverse, the genuine principal series of `P` and of its Weyl twist by
a lift of the transposition are isomorphic. -/
theorem nonempty_principalSeries_iso_weylTwist_simple {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hD : KPCorootSectionDefect σ (ne_of_succ hk)) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (hχ₂ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      kpAbsoluteValueCharacter F)
    (hχ₃ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠
      (kpAbsoluteValueCharacter F)⁻¹) :
    Nonempty ((P.principalSeries hn).obj ≅ ((P.weylTwist hg).principalSeries hn).obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  by_cases hP : kpWeylTwist σ hg P.centralCharacter = P.centralCharacter
  · exact nonempty_principalSeries_iso hn P (P.weylTwist hg)
      (by rw [centralCharacter_weylTwist, hP])
  -- the root character is nontrivial, since otherwise the twist fixes the central character
  have hχ₁ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' ≠ 1 := by
    intro h1
    apply hP
    have hμ : kpCoordinatePowerCharacter σ H c n hA hσ P.centralCharacter k =
        kpCoordinatePowerCharacter σ H c n hA hσ P.centralCharacter k' := by
      refine MonoidHom.ext fun x => ?_
      have hx := kpRootPowerCharacter_apply_eq_div σ H c n hA hσ P.centralCharacter k k' x
      rw [h1, MonoidHom.one_apply] at hx
      exact div_eq_one.mp hx.symm
    refine (kpWeylTwist_eq_self_iff σ H c n hA hσ hn hskew hrad hg _).mpr fun i => ?_
    by_cases hik : i = k
    · subst hik
      simp only [simpleReflection, Equiv.swap_apply_left]
      exact hμ.symm
    by_cases hik' : i = k'
    · subst hik'
      simp only [simpleReflection, Equiv.swap_apply_right]
      exact hμ
    simp only [simpleReflection, Equiv.swap_apply_of_ne_of_ne hik hik']
  have hrad' : ∀ a : Fˣ, (∀ b, H a b = 1) → ∃ u : Fˣ, u ^ n = a := fun a => (hrad a).mp
  -- an additive Haar measure on `F`
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  have hg' := projection_inv_of_simpleReflection hg
  have hPQ : (P.weylTwist hg).weylTwist hg' = P := P.weylTwist_weylTwist_inv hg
  -- the three regularized operators and the identification of the double twist with `P`
  obtain ⟨A, hAs⟩ := P.exists_regularized_simple_intertwiner hn hk hg H c hA hσ μ
  obtain ⟨B, hBs⟩ := (P.weylTwist hg).exists_regularized_simple_intertwiner hn hk hg' H c hA hσ μ
  obtain ⟨A₂, hA₂s⟩ := ((P.weylTwist hg).weylTwist hg').exists_regularized_simple_intertwiner hn
    hk (projection_inv_of_simpleReflection hg') H c hA hσ μ
  obtain ⟨T, hT⟩ := exists_intertwiner_of_eq hn hPQ
  -- the composite for `P` and `g`
  obtain ⟨C, hC, hBA⟩ := P.exists_scalarValue_comp_eq_ne_zero hn hk H c hA hσ μ hg hP hD hrad'
    hζ hχ₁ hχ₂ hχ₃ A hAs B hBs
  -- the composite for the twist and `g⁻¹`
  have hQ : kpWeylTwist σ hg' (P.weylTwist hg).centralCharacter ≠
      (P.weylTwist hg).centralCharacter := by
    intro h
    apply hP
    have e : ((P.weylTwist hg).weylTwist hg').centralCharacter = P.centralCharacter :=
      congrArg centralCharacter hPQ
    rw [centralCharacter_weylTwist, h] at e
    exact e
  have hroot := P.kpRootPowerCharacter_weylTwist_simple H c hA hσ hg
  have hχ₁' : kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg).centralCharacter k k' ≠ 1 := by
    rw [hroot]
    refine fun h => hχ₁ (MonoidHom.ext fun x => ?_)
    have hx := DFunLike.congr_fun h x
    rw [MonoidHom.inv_apply, MonoidHom.one_apply, inv_eq_one] at hx
    rw [MonoidHom.one_apply]
    exact hx
  have hχ₂' : kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg).centralCharacter k k' ≠
      kpAbsoluteValueCharacter F := by
    rw [hroot]
    refine fun h => hχ₃ (MonoidHom.ext fun x => ?_)
    have hx := DFunLike.congr_fun h x
    rw [MonoidHom.inv_apply] at hx
    rw [MonoidHom.inv_apply, ← hx, inv_inv]
  have hχ₃' : kpRootPowerCharacter σ H c n hA hσ (P.weylTwist hg).centralCharacter k k' ≠
      (kpAbsoluteValueCharacter F)⁻¹ := by
    rw [hroot]
    refine fun h => hχ₂ (MonoidHom.ext fun x => ?_)
    have hx := DFunLike.congr_fun h x
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply] at hx
    exact inv_inj.mp hx
  obtain ⟨C', hC', hAB⟩ := (P.weylTwist hg).exists_scalarValue_comp_eq_ne_zero hn hk H c hA hσ μ
    hg' hQ hD hrad' hζ hχ₁' hχ₂' hχ₃' B hBs A₂ hA₂s
  -- `B` is bijective
  have hBinj : Function.Injective B := by
    intro h h' e
    apply (P.weylTwist hg).scalarValue_injective hn
    funext x
    have e₁ := hAB h x
    have e₂ := hAB h' x
    rw [e] at e₁
    exact mul_left_cancel₀ hC' (e₁.symm.trans e₂)
  have hBsurj : Function.Surjective B := by
    intro v
    refine ⟨C⁻¹ • A (T v), ?_⟩
    apply ((P.weylTwist hg).weylTwist hg').scalarValue_injective hn
    funext x
    rw [map_smul, scalarValue_smul, Pi.smul_apply, smul_eq_mul, hBA, hT, ← mul_assoc,
      inv_mul_cancel₀ hC, one_mul]
  obtain ⟨e⟩ := nonempty_principalSeries_iso hn ((P.weylTwist hg).weylTwist hg') P
    (congrArg centralCharacter hPQ)
  exact ⟨e.symm ≪≫ (SmoothRep.mkIso (B.ofBijective ⟨hBinj, hBsurj⟩)).symm⟩

end KPPrincipalSeriesCharacter

end Simple

section Steinberg

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- The Hilbert symbol and its inverse are skew. -/
theorem skew_of_hilbert (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h := inverseHilbertPairing_mul_swap hζ H hH a b
  simp only [MonoidHom.inv_apply] at h
  rw [inv_mul_eq_one.mp h, inv_inv]

include hH in
/-- The left radical of the Hilbert symbol, or of its inverse, is the group of `n`-th powers. -/
theorem forall_eq_one_iff_of_hilbert (a : Fˣ) : (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a := by
  rw [← Covering.BrylinskiDeligne.LocalTorusCover.hilbertNormResidue_left_eq_one_iff hζ a]
  rcases hH with h | h <;> subst h
  · rfl
  · refine forall_congr' fun b => ?_
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, inv_eq_one]
    rfl

end Steinberg

/-- The rank-one case of the Weyl-translate isomorphism holds for the parameter-`c`
Kazhdan–Patterson cover. -/
theorem kpSimpleWeylTranslate : KPSimpleWeylTranslateStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hA σ hσ D ε P i j hij hχ₂ hχ₃ g hg
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have hD : KPCorootSectionDefect σ (ne_of_succ hij) :=
    steinbergKPCocycle_corootSectionDefect hc ψ hn hA H c hψ hσ (ne_of_succ hij)
  exact P.nonempty_principalSeries_iso_weylTwist_simple hn hij H c hA hσ hg hD
    (skew_of_hilbert hζ H hH) (forall_eq_one_iff_of_hilbert hζ H hH)
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec) hχ₂ hχ₃

/-- **Kazhdan–Patterson, consequence of Theorem I.2.6.** For the parameter-`c` cover, genuine
principal series induced from Weyl-translate genuine characters are isomorphic when every
positive-root character differs from the absolute value character and from its inverse. -/
theorem kpPrincipalSeriesWeylTranslate : KPPrincipalSeriesWeylTranslateStatement.{u} :=
  kpPrincipalSeriesWeylTranslate_of_simple kpSimpleWeylTranslate

end Langlands.KazhdanPatterson

end
