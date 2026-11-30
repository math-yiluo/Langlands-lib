import Langlands.Correspondence.Laumon.PushforwardCover
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.DecompositionGroup

/-!
# The inertia of an end acts trivially on covers coming from the affine line

Let `k` be a finite field, `k'` a finite separable extension, `n` an integer not zero in `k'`,
`e` an end and `q = kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`. For a finite étale cover `Ē` of
`Spec k'[X]` with restriction `Z` to `𝔾_m,k'`, the composite cover `Z → 𝔾_m,k' → 𝔾_m,k` is tame
at the end `e.opposite` (`isTameCoverAt_opposite_pushforwardCover`): the points of `𝔾_m,k'` over
that end specialize to the origin, where `Ē` is unramified, and `q` is tamely ramified.

The proof embeds `k'(X)` in the separable generic closure `Ω` of the end field by `X ↦ ϖ`,
`ϖ ^ n = t`, and applies weil-conjectures's theorem that the inertia group of a maximal ideal of
the integral closure acts trivially on the generic geometric fibres of finite étale covers
(`galoisToAut_hom_app_eq_of_mem_inertia`) to the ideal of the elements of valuation less than
`1`: an element of the inertia group of the end field moves every integer of `Ω` by an element
of valuation less than `1` (`endClosureValuation_sub_lt_one_of_mem_fixingSubgroup`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois
  Polynomial

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- **Descent of a trivial action on a fibre along a field extension.** Let `s` be a geometric
point of `Y` with values in `Ω`, `ψ : Ω → Ω'` a homomorphism of separably closed fields and
`f`, `f'` endomorphisms of `Spec Ω`, `Spec Ω'` with `f' ≫ Spec ψ = Spec ψ ≫ f`. If
precomposition with `f` fixes the points of the fibre of a finite étale cover `P` at `s`, then
precomposition with `f'` fixes the points of its fibre at `Spec ψ ≫ s`. -/
theorem comp_left_eq_of_specMap_comp (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ Y)
    {s' : Spec (.of Ω') ⟶ Y} (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s)
    (f : Spec (.of Ω) ⟶ Spec (.of Ω)) (f' : Spec (.of Ω') ⟶ Spec (.of Ω'))
    (hf : f' ≫ Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom ψ) ≫ f)
    (P : Y.FiniteEtale) (h : ∀ x₀ : (fiber s).obj P, f ≫ x₀.left = x₀.left)
    (x : (fiber s').obj P) : f' ≫ x.left = x.left := by
  subst hs
  obtain ⟨x₀, hx₀, -⟩ := existsUnique_specMap_comp_left ψ s P x
  refine (congrArg (f' ≫ ·) hx₀.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ x₀.left) hf).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (h x₀)).trans hx₀

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open Scheme.FiniteEtale
open IsLocalRing ValuativeRel Langlands.LocalGalois Langlands.LocalGalois.SepClosed

/-- In a group, if `ε * ε = 1` and `u ^ (-ε * n) = w ^ (-ε)`, then `u ^ n = w`. -/
theorem zpow_natCast_eq_of_zpow_neg_mul_eq {G : Type*} [Group G] {u w : G} {ε : ℤ}
    (hε : ε * ε = 1) {n : ℕ} (h : u ^ (-ε * n) = w ^ (-ε)) : u ^ n = w := by
  have h1 : (u ^ (-ε * n)) ^ (-ε) = (w ^ (-ε)) ^ (-ε) := by rw [h]
  rw [← zpow_mul, ← zpow_mul] at h1
  have e1 : -ε * (n : ℤ) * -ε = n := by linear_combination (n : ℤ) * hε
  have e2 : -ε * -ε = 1 := by linear_combination hε
  rwa [e1, e2, zpow_natCast, zpow_one] at h1

section Valuation

open scoped NNReal

/-- **Inertia at the origin acts trivially on the covers of the affine line.** Let `k'` be a
field, `Ω` a separably closed field with a valuation `v` with values in `ℝ≥0`, `c : k' → Ω` a
homomorphism mapping nonzero elements to elements of valuation `1` and `ϖ ≠ 0` an element of `Ω`
of valuation less than `1`, such that every element of `Ω` is a root of a polynomial over `k'[X]`
whose image over `Ω` under the evaluation `φ : k'[X] → Ω` at `ϖ` is separable. Let `σ` be a ring
automorphism of `Ω` that fixes the image of `φ` and moves every element integral over that image
by an element of valuation less than `1`. Then `σ` fixes, by precomposition with `Spec σ`, the
points of the fibre at `Spec φ` of every finite étale cover of `Spec k'[X]`. -/
theorem specMap_comp_left_eq_of_valuation_inertia {k' : Type u} [Field k'] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (v : Valuation Ω ℝ≥0) (c : k' →+* Ω) (ϖ : Ω)
    (hc : ∀ a, a ≠ 0 → v (c a) = 1) (hϖ : v ϖ < 1) (hϖ0 : ϖ ≠ 0)
    (hsep : ∀ x : Ω, ∃ f : k'[X][X], (f.map (eval₂RingHom c ϖ)).Separable ∧
      eval₂ (eval₂RingHom c ϖ) x f = 0)
    (σ : Ω ≃+* Ω) (hσφ : ∀ h, σ (eval₂RingHom c ϖ h) = eval₂RingHom c ϖ h)
    (hσ : ∀ b : Ω, (eval₂RingHom c ϖ).IsIntegralElem b → v (σ b - b) < 1)
    {s : Spec (.of Ω) ⟶ Spec (.of k'[X])}
    (hs : s = Spec.map (CommRingCat.ofHom (eval₂RingHom c ϖ)))
    (P : (Spec (.of k'[X])).FiniteEtale) (w : (fiber s).obj P) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ w.left = w.left := by
  classical
  let φ : k'[X] →+* Ω := eval₂RingHom c ϖ
  have hinj : Function.Injective φ := eval₂RingHom_injective_of_valuation v c ϖ hc hϖ hϖ0
  let algR : Algebra k'[X] Ω := φ.toAlgebra
  let algK : Algebra (FractionRing k'[X]) Ω := (IsFractionRing.lift hinj).toAlgebra
  have htower : IsScalarTower k'[X] (FractionRing k'[X]) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinj x).symm
  have hcomp : (algebraMap (FractionRing k'[X]) Ω).comp (algebraMap k'[X] (FractionRing k'[X])) =
      φ := RingHom.ext fun x => (IsScalarTower.algebraMap_apply k'[X] (FractionRing k'[X]) Ω x).symm
  have hsepK : Algebra.IsSeparable (FractionRing k'[X]) Ω := ⟨fun x => by
    obtain ⟨f, hf, hx⟩ := hsep x
    have hmap : (f.map (algebraMap k'[X] (FractionRing k'[X]))).map
        (algebraMap (FractionRing k'[X]) Ω) = f.map φ := by
      rw [Polynomial.map_map, hcomp]
    have hgsep : (f.map (algebraMap k'[X] (FractionRing k'[X]))).Separable :=
      (Polynomial.separable_map _).mp (hmap ▸ hf)
    have hgx : Polynomial.aeval x (f.map (algebraMap k'[X] (FractionRing k'[X]))) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_map]
      exact hx
    exact hgsep.of_dvd (minpoly.dvd _ x hgx)⟩
  have hgal : IsGalois (FractionRing k'[X]) Ω := by
    have : IsSepClosure (FractionRing k'[X]) Ω := ⟨inferInstance, hsepK⟩
    exact IsSepClosure.isGalois
  -- the maximal ideal of the integral closure
  let θ : integralClosure k'[X] Ω →+* integralClosure φ.range Ω :=
    { toFun := fun x => ⟨x, (isIntegralElem_iff_isIntegral_range φ x).mp x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hθ : Function.Surjective θ := fun b =>
    ⟨⟨b, (isIntegralElem_iff_isIntegral_range φ b).mpr b.2⟩, rfl⟩
  have hPmax := valuationIdeal_isMaximal v c ϖ hc hϖ
  let Q : Ideal (integralClosure k'[X] Ω) := (valuationIdeal v c ϖ hc hϖ.le).comap θ
  have hQmax : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective θ hθ
  -- `σ` as an automorphism over the fraction field
  have hσK : ∀ x : FractionRing k'[X], σ (algebraMap (FractionRing k'[X]) Ω x) =
      algebraMap (FractionRing k'[X]) Ω x := by
    have h : (σ : Ω →+* Ω).comp (algebraMap (FractionRing k'[X]) Ω) =
        algebraMap (FractionRing k'[X]) Ω := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors k'[X]) ?_
      rw [RingHom.comp_assoc, hcomp]
      exact RingHom.ext hσφ
    exact fun x => RingHom.congr_fun h x
  let σK : Ω ≃ₐ[FractionRing k'[X]] Ω := AlgEquiv.ofRingEquiv (f := σ) hσK
  have hin : σK ∈ Q.inertia (Ω ≃ₐ[FractionRing k'[X]] Ω) := fun b => hσ b b.2
  subst hs
  have hpt : Scheme.FiniteEtale.pointOfAlgebra Ω
      (Spec.map (CommRingCat.ofHom (algebraMap k'[X] (FractionRing k'[X]))) ≫
        𝟙 (Spec (.of k'[X]))) = Spec.map (CommRingCat.ofHom φ) := by
    rw [Scheme.FiniteEtale.pointOfAlgebra, Category.comp_id, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hcomp]
  let t : (fiber (Scheme.FiniteEtale.pointOfAlgebra Ω
      (Spec.map (CommRingCat.ofHom (algebraMap k'[X] (FractionRing k'[X]))) ≫
        𝟙 (Spec (.of k'[X]))))).obj P :=
    fiberMk _ P w.left ((fiber_left_comp _ w).trans hpt.symm)
  have key := galoisToAut_hom_app_eq_of_mem_inertia (𝟙 (Spec (.of k'[X]))) Q hin P t
  have h1 := congrArg (fun z => z.left) key
  rwa [galoisToAut_hom_app_left] at h1

/-- An element integral over the image of the evaluation `k'[X] → Ω` at `ϖ` over `c` has
valuation at most `1`, when the nonzero values of `c` have valuation `1` and `ϖ` has valuation at
most `1`. -/
theorem valuation_le_one_of_isIntegralElem {k' Ω : Type*} [Field k'] [Field Ω]
    (v : Valuation Ω ℝ≥0) (c : k' →+* Ω) (ϖ : Ω) (hc : ∀ a, a ≠ 0 → v (c a) = 1)
    (hϖ : v ϖ ≤ 1) {b : Ω} (hb : (eval₂RingHom c ϖ).IsIntegralElem b) : v b ≤ 1 :=
  valuation_le_one_of_isIntegral_range v c ϖ hc hϖ
    ((isIntegralElem_iff_isIntegral_range _ b).mp hb)

end Valuation

section Concrete

variable (k : Type u) [Field k] [Finite k]

local instance originInertiaNormedField : NontriviallyNormedField (LaurentSeries k) :=
  localNormedField (LaurentSeries k)

local instance originInertiaUltrametric : IsUltrametricDist (LaurentSeries k) :=
  localNormedField_ultrametric _

local instance originInertiaComplete : CompleteSpace (LaurentSeries k) :=
  localNormedField_complete _

local instance originInertiaResidueFinite :
    Finite (ResidueField (baseIntegers (LaurentSeries k))) :=
  localResidue_finite _

/-- **Inertia moves integers by elements of positive valuation.** For a finite field `k`, an
element `τ` of the inertia group of the end field (an automorphism of the separable generic
closure fixing `endUnramifiedField k`) and an element `b` of valuation at most `1`, the element
`τ b - b` has valuation less than `1`, for the valuation `endClosureValuation k`. -/
theorem endClosureValuation_sub_lt_one_of_mem_fixingSubgroup
    {τ : Gal(endGenericClosure k/endField k)} (hτ : τ ∈ (endUnramifiedField k).fixingSubgroup)
    {b : endGenericClosure k} (hb : endClosureValuation k b ≤ 1) :
    endClosureValuation k (τ b - b) < 1 := by
  obtain ⟨σ, rfl⟩ := (henselianCompletionGalois k).surjective τ
  have hσ : σ ∈ absoluteInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k)) :=
    (mem_absoluteInertia_iff k σ).mpr ((mem_fixingSubgroup_endUnramifiedField_iff k _).mp hτ)
  have h := sub_lt_one_of_mem_absoluteInertia k hσ
    (x := (b : SeparableClosure (LaurentSeries k))) hb
  have hcoe : ((completionRestriction k σ b - b : endGenericClosure k) :
      SeparableClosure (LaurentSeries k)) = σ (b : SeparableClosure (LaurentSeries k)) - b := by
    rw [← completionRestriction_apply]
    rfl
  rw [endClosureValuation_apply, hcoe]
  exact h

end Concrete

/-- The separable generic closure of the end field is separably closed. -/
local instance originInertiaIsSepClosed (k : Type u) [Field k] :
    IsSepClosed (endGenericClosure k) :=
  IsSepClosure.sep_closed (endField k)

section Tame

variable (k : Type u) [Field k]

/-- The extension to `Ω̄` of an automorphism `τ` of the separable generic closure `Ω` of the end
field restricts to `τ` on `Ω`, on spectra. -/
theorem endGaloisSpec_comp_specMap_endClosureInclusion
    (τ : Gal(endGenericClosure k/endField k)) :
    endGaloisSpec k τ ≫ Spec.map (CommRingCat.ofHom (endClosureInclusion k)) =
      Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
        Spec.map (CommRingCat.ofHom
          ((τ : endGenericClosure k ≃+* endGenericClosure k) :
            endGenericClosure k →+* endGenericClosure k)) := by
  rw [endGaloisSpec, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact fieldGaloisLift_algebraMap (endField k) (endGenericClosure k) τ x

/-- The geometric point of `𝔾_m` at an end is the point `Spec Ω → η_e → 𝔾_m` with values in the
separable generic closure, extended to `Ω̄`. -/
theorem gmEndPoint_eq_specMap_endClosureInclusion_comp (e₀ : FourierEnd) :
    gmEndPoint k e₀ = Spec.map (CommRingCat.ofHom (endClosureInclusion k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫
        puncturedEndToGm k e₀ := by
  rw [gmEndPoint, ← specAlgebraMap_comp_specAlgebraMap_eq_fieldGeometricPoint, Category.assoc]
  rfl

variable [Finite k] {k' : Type u} [Field k'] [Algebra k k'] [Module.Finite k k'] (n : ℕ)

/-- **The inertia of the end field acts trivially above the origin.** Let `k` be a finite field,
`k'` a finite extension, `c : k' → Ω` a homomorphism extending the constants and `ϖ` an `n`-th
root of the uniformizer `t` in the separable generic closure `Ω`. An element `τ` of the inertia
group of the end field that fixes the values of the evaluation `φ : k'[X] → Ω` at `ϖ` over `c`
fixes, by precomposition with `Spec τ`, the points of the fibre at `Spec φ` of every finite étale
cover of `Spec k'[X]`. -/
theorem specMap_comp_left_eq_of_mem_fixingSubgroup (c : k' →+* endGenericClosure k)
    (hck : ∀ a : k, c (algebraMap k k' a) = algebraMap (endField k) (endGenericClosure k)
      ((endConstantHom k a : endRing k) : endField k))
    (ϖ : (endGenericClosure k)ˣ)
    (hϖ : (ϖ : endGenericClosure k) ^ n = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k))
    (τ : Gal(endGenericClosure k/endField k)) (hτ : τ ∈ (endUnramifiedField k).fixingSubgroup)
    (hτφ : ∀ h, τ (eval₂RingHom c (ϖ : endGenericClosure k) h) =
      eval₂RingHom c (ϖ : endGenericClosure k) h)
    {s : Spec (.of (endGenericClosure k)) ⟶ Spec (.of k'[X])}
    (hs : s = Spec.map (CommRingCat.ofHom (eval₂RingHom c (ϖ : endGenericClosure k))))
    (P : (Spec (.of k'[X])).FiniteEtale) (w : (fiber s).obj P) :
    Spec.map (CommRingCat.ofHom
      ((τ : endGenericClosure k ≃+* endGenericClosure k) :
        endGenericClosure k →+* endGenericClosure k)) ≫ w.left = w.left := by
  have hc : ∀ a : k', a ≠ 0 → endClosureValuation k (c a) = 1 :=
    valuation_eq_one_of_isAlgebraic (endClosureValuation k)
      (algebraMap (endField k) (endGenericClosure k)) c hck
      (fun a ha ha0 => endClosureValuation_eq_one_of_mem_endConstants k ha ha0)
  have hϖlt : endClosureValuation k (ϖ : endGenericClosure k) < 1 :=
    valuation_lt_one_of_pow_eq (endClosureValuation k) hϖ
      (endClosureValuation_endUniformizer_lt_one k)
  exact specMap_comp_left_eq_of_valuation_inertia (endClosureValuation k) c
    (ϖ : endGenericClosure k) hc hϖlt ϖ.ne_zero
    (fun x => exists_separable_map_eval₂RingHom (algebraMap (endField k) (endGenericClosure k)) c
      (ϖ : endGenericClosure k) n hck hϖ (exists_separable_eval₂_ratFunc k x))
    (τ : endGenericClosure k ≃+* endGenericClosure k) hτφ
    (fun b hb => endClosureValuation_sub_lt_one_of_mem_fixingSubgroup k hτ
      (valuation_le_one_of_isIntegralElem (endClosureValuation k) c (ϖ : endGenericClosure k)
        hc hϖlt.le hb)) hs P w

end Tame

section Composite

variable (k : Type u) [Field k] [Finite k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)
  (e : FourierEnd) [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

/-- Let `k` be a finite field, `k'` a finite separable extension, `n` an integer not zero in
`k'` and `e` an end. Let `Ē` be a finite étale cover of `Spec k'[X]`, `Z` its restriction to
`𝔾_m,k'` and `q = kummerConstantMap k k' n e`. An element `τ` of the wild inertia of the end field fixes, by
precomposition with `Spec τ`, the points of the fibre of the composite cover `Z → 𝔾_m,k' → 𝔾_m,k`
at the point `Spec Ω → η → 𝔾_m,k` of the end `e.opposite` with values in the separable generic
closure `Ω`. -/
theorem specMap_comp_left_eq_of_mem_endWildInertia (Ē : (Spec (.of k'[X])).FiniteEtale)
    (τ : Gal(endGenericClosure k/endField k)) (hτ : τ ∈ endWildInertia k)
    (x₀ : (fiber (Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫
      puncturedEndToGm k e.opposite)).obj
        (pushforwardCover (kummerConstantMap k k' n e)
          ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Ē))) :
    Spec.map (CommRingCat.ofHom
      ((τ : endGenericClosure k ≃+* endGenericClosure k) :
        endGenericClosure k →+* endGenericClosure k)) ≫ x₀.left = x₀.left := by
  have hn0 : n ≠ 0 := fun h => NeZero.ne (n : k') (by rw [h, Nat.cast_zero])
  have hnp : ¬ ringChar k ∣ n := not_ringChar_dvd_of_neZero k k' n
  let w₀ : Spec (.of (endGenericClosure k)) ⟶
      Limits.pullback Ē.obj.hom (gmToSpecPolynomial k') := x₀.left
  have hq : (w₀ ≫ Limits.pullback.snd Ē.obj.hom (gmToSpecPolynomial k')) ≫
      kummerConstantMap k k' n e =
      Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫
        puncturedEndToGm k e.opposite :=
    (Category.assoc _ _ _).trans (fiber_left_comp _ x₀)
  obtain ⟨c, ϖ, hy⟩ := exists_eq_gmSpecHom
    (w₀ ≫ Limits.pullback.snd Ē.obj.hom (gmToSpecPolynomial k'))
  rw [hy, gmSpecHom_comp_kummerConstantMap, puncturedEndToGm_eq_gmSpecHom,
    specMap_comp_gmSpecHom] at hq
  obtain ⟨hcc, hϖu⟩ := gmSpecHom_injective hq
  have hck : ∀ a : k, c (algebraMap k k' a) = algebraMap (endField k) (endGenericClosure k)
      ((endConstantHom k a : endRing k) : endField k) := fun a => RingHom.congr_fun hcc a
  -- `ϖ ^ n = t`
  have hend : Units.map
      (algebraMap (endField k) (endGenericClosure k) : endField k →* endGenericClosure k)
      (endLineUnit k e.opposite) =
      Units.map (algebraMap (endField k) (endGenericClosure k) : endField k →* endGenericClosure k)
        (Units.mk0 ((endUniformizer k .zero : endRing k) : endField k)
          (endUniformizer_coe_ne_zero k .zero)) ^ (-e.coordinateExponent) := by
    rw [← map_zpow]
    congr 1
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← FourierEnd.coordinateExponent_opposite]
    rfl
  have hϖn := zpow_natCast_eq_of_zpow_neg_mul_eq (ε := e.coordinateExponent)
    (by cases e <;> rfl) (hϖu.trans hend)
  have hϖ : (ϖ : endGenericClosure k) ^ n = algebraMap (endField k) (endGenericClosure k)
      ((endUniformizer k .zero : endRing k) : endField k) := by
    have h := congrArg Units.val hϖn
    rwa [Units.val_pow_eq_pow_val] at h
  -- `τ` fixes the values of `c` and `ϖ`
  have hconst : ∀ a : k', c a ∈ endConstants k := by
    intro a
    let _ := endClosureConstantAlgebra k
    change c a ∈ algebraicClosure k (endGenericClosure k)
    rw [mem_algebraicClosure_iff]
    refine ⟨minpoly k a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
    rw [Polynomial.aeval_def]
    have halg : algebraMap k (endGenericClosure k) = c.comp (algebraMap k k') := hcc.symm
    rw [halg, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hfixc : ∀ a : k', τ (c a) = c a := fun a =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _
      (endConstants_le_endTameField k _ (hconst a))
  have hfixϖ : τ (ϖ : endGenericClosure k) = ϖ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, Nat.pos_of_ne_zero hn0, hnp, hϖ⟩))
  have hτφ : ∀ h, τ (eval₂RingHom c (ϖ : endGenericClosure k) h) =
      eval₂RingHom c (ϖ : endGenericClosure k) h := by
    have h1 : ((τ : endGenericClosure k ≃+* endGenericClosure k) :
        endGenericClosure k →+* endGenericClosure k).comp
          (eval₂RingHom c (ϖ : endGenericClosure k)) =
        eval₂RingHom c (ϖ : endGenericClosure k) :=
      Polynomial.ringHom_ext
        (fun a => by
          rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
          exact hfixc a)
        (by
          rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
          exact hfixϖ)
    exact fun h => RingHom.congr_fun h1 h
  change Spec.map (CommRingCat.ofHom
      ((τ : endGenericClosure k ≃+* endGenericClosure k) :
        endGenericClosure k →+* endGenericClosure k)) ≫ w₀ = w₀
  apply Limits.pullback.hom_ext
  · have hsw : (w₀ ≫ Limits.pullback.fst Ē.obj.hom (gmToSpecPolynomial k')) ≫ Ē.obj.hom =
        Spec.map (CommRingCat.ofHom (eval₂RingHom c (ϖ : endGenericClosure k))) := by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hy,
        gmSpecHom_comp_gmToSpecPolynomial]
    exact (Category.assoc _ _ _).trans
      (specMap_comp_left_eq_of_mem_fixingSubgroup k n c hck ϖ hϖ τ
        (mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia k hτ) hτφ rfl Ē
        (fiberMk _ Ē (w₀ ≫ Limits.pullback.fst Ē.obj.hom (gmToSpecPolynomial k')) hsw))
  · refine (Category.assoc _ _ _).trans ?_
    rw [hy, specMap_comp_gmSpecHom]
    congr 1
    · exact RingHom.ext hfixc
    · exact Units.ext hfixϖ

/-- **Composite covers coming from the affine line are tame at the opposite end.** Let `k` be a
finite field, `k'` a finite separable extension, `n` an integer not zero in `k'`, `e` an end and
`q = kummerConstantMap k k' n e`. For every finite étale cover `Ē` of `Spec k'[X]`, with
restriction `Z` to `𝔾_m,k'`, the composite cover `Z → 𝔾_m,k' → 𝔾_m,k` is tame at
`e.opposite`. -/
theorem isTameCoverAt_opposite_pushforwardCover (Ē : (Spec (.of k'[X])).FiniteEtale) :
    IsTameCoverAt k e.opposite (pushforwardCover (kummerConstantMap k k' n e)
      ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Ē)) := by
  intro τ hτ x
  refine fiber_ext _ ?_
  refine (gmLocalMonodromy_smul_left k e.opposite τ _ x).trans ?_
  exact comp_left_eq_of_specMap_comp (endClosureInclusion k) _
    (gmEndPoint_eq_specMap_endClosureInclusion_comp k e.opposite) _ (endGaloisSpec k τ)
    (endGaloisSpec_comp_specMap_endClosureInclusion k τ) _
    (specMap_comp_left_eq_of_mem_endWildInertia k k' n e Ē τ hτ) x

end Composite

end Langlands.Henniart.Laumon
