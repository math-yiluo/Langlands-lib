import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicSquareIntegrableBruhatExponentSignsProof
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.AdelicEisensteinProperSourceBruhatExponentReduction
import Langlands.LinearAlgebra.ArthurCombinatoricsCartanInverse

/-! # Lapid's Lemma 6 projected to the parabolic of the constant term

`bruhatLabelRealPart` proves `BruhatLabelRealPartStatement`: the real part of the label
`[sλ]_R + [s(μ + ρ_{P_s}) − sρ_{P_s}]_R` of a Bruhat cell `s` of `(P, R)` at an imaginary `λ`,
read on `𝔞_0`, is a nonpositive combination of the simple roots, independent of `λ`, whose
vanishing forces the Weyl images of the simple roots of `M_P` to lie in the root lattice of `M_R`.

* `ArthurRelative.coeff_nonpos_of_mem_corootAnnihilator`: a combination of simple roots with
  nonpositive coefficients outside `Δ_0^R` that vanishes on the coroots of `Δ_0^R` has all its
  coefficients nonpositive (the Stieltjes argument for the canonical form of the relative root
  system, `ArthurCombinatorics.nonneg_of_rootForm_nonneg`).
* `StandardParabolicFamily.exists_nonpos_coeff_nestedExponentRestrict`: the projection to `𝔞_R^*`
  of a transported exponent with the signs of Lapid's Lemma 6. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace Langlands.Aubert.General.RationalPointFamily

variable {k : Type*} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]

/-- **Projection to a Levi keeps the cone of negative roots.** Let `S` be a set of characters
and `Z = ∑_δ C_δ δ` a real combination of the simple roots whose coefficients outside `S` are
nonpositive. If `Z` vanishes on the coroots of the roots in `S`, all its coefficients are
nonpositive. -/
theorem coeff_nonpos_of_mem_corootAnnihilator (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) [Fintype (SimpleRoot i ν)]
    {S : Set (characterLattice T)} (C : SimpleRoot i ν → ℝ)
    (hC : ∀ δ : SimpleRoot i ν, δ.val ∉ S → C δ ≤ 0)
    (hZ : ∑ δ, C δ ⊗ₜ[ℤ] δ.val ∈ corootAnnihilator i D S) (δ : SimpleRoot i ν) :
    C δ ≤ 0 := by
  classical
  by_cases hδS : δ.val ∉ S
  · exact hC δ hδS
  rw [not_not] at hδS
  have := finite_indivisibleRoots hG hi
  let : Fintype (RelativeRoot.indivisibleRoots i) := Fintype.ofFinite _
  let P := rootPairing hG hi D
  let b := base hG hi hν D
  let Θ := standardIndex hG hi ν S
  have hΘ : Θ ⊆ b.support := standardIndex_subset_support hG hi D hν S
  let idx : SimpleRoot i ν → RelativeRoot.indivisibleRoots i := fun δ =>
    ⟨δ.val, simpleRelativeRoots_subset_indivisibleRoots hG hi ν δ.property⟩
  have hidx_supp : ∀ δ : SimpleRoot i ν, idx δ ∈ b.support := fun δ =>
    (mem_support_base hG hi hν D).mpr δ.property
  let B := P.RootForm
  let Zm : relativeRootSpanReal i := ∑ δ, C δ • P.root (idx δ)
  have hZm : (Zm : Vstar T) = ∑ δ, C δ ⊗ₜ[ℤ] δ.val := by
    simp only [Zm, Submodule.coe_sum, Submodule.coe_smul, rootPairing_root, P,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, idx]
  -- `Z` is fixed by the reflections of the roots in `S`, so it is orthogonal to them.
  have hBZ : ∀ j : Θ, B Zm (P.root j) = 0 := by
    intro j
    have hj := (mem_standardIndex hG hi ν).mp j.property
    have hcor : P.coroot' j Zm = 0 := by
      change pair T (Zm : Vstar T) (D.realCoroot ⟨j.val.val, j.val.property.1⟩) = 0
      rw [hZm]
      exact (mem_corootAnnihilator i D S _).mp hZ ⟨j.val.val, j.val.property.1⟩ hj.2
    have hrefl := P.rootForm_reflection_reflection_apply j Zm (P.root j)
    rw [RootPairing.reflection_apply, hcor, zero_smul, sub_zero,
      RootPairing.reflection_apply_self, map_neg] at hrefl
    change -B Zm (P.root j) = B Zm (P.root j) at hrefl
    linarith
  -- the Stieltjes argument applied to the negated coefficients on `S`
  let e : Θ ≃ {δ : SimpleRoot i ν // δ.val ∈ S} :=
    { toFun := fun k => ⟨⟨k.val.val, ((mem_standardIndex hG hi ν).mp k.property).1⟩,
        ((mem_standardIndex hG hi ν).mp k.property).2⟩
      invFun := fun δ => ⟨idx δ.val, (mem_standardIndex hG hi ν).mpr ⟨δ.val.property, δ.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w : Θ → ℝ := fun k => -C (e k).val
  have hw : ∀ j : Θ, 0 ≤ B (∑ k : Θ, w k • P.root k) (P.root j) := by
    intro j
    have hj := (mem_standardIndex hG hi ν).mp j.property
    let f : SimpleRoot i ν → ℝ := fun δ => C δ * B (P.root (idx δ)) (P.root j)
    have hsumZ : ∑ δ, f δ = 0 := by
      rw [← hBZ j]
      simp only [Zm, f, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun δ : SimpleRoot i ν => δ.val ∈ S) f
    have hΘsum : B (∑ k : Θ, w k • P.root k) (P.root j) =
        -∑ δ : {δ : SimpleRoot i ν // δ.val ∈ S}, f δ.val := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, w,
        neg_mul, Finset.sum_neg_distrib, f]
      congr 1
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hΘsum]
    have hout : 0 ≤ ∑ δ : {δ : SimpleRoot i ν // ¬ δ.val ∈ S}, f δ.val := by
      refine Finset.sum_nonneg fun δ _ => ?_
      have hne : idx δ.val ≠ j.val := by
        intro h
        exact δ.property (by
          have h' := congrArg Subtype.val h
          change δ.val.val = j.val.val at h'
          rw [h']
          exact hj.2)
      exact mul_nonneg_of_nonpos_of_nonpos (hC δ.val δ.property)
        (Langlands.ArthurCombinatorics.rootForm_simple_nonpos b hne (hidx_supp δ.val)
          (hΘ j.property))
    linarith
  have h := Langlands.ArthurCombinatorics.nonneg_of_rootForm_nonneg b hΘ w hw (e.symm ⟨δ, hδS⟩)
  simp only [w, Equiv.apply_symm_apply] at h
  linarith

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RealTorusSpace
  Langlands.Aubert.General.RationalPointFamily ArthurParabolicSpaces

section Helpers

variable {F : Type} [Field F]

/-- Restriction of real characters agrees with the pullback of real parameters. -/
theorem rationalCharacterRestrictReal_apply_eq_pullback
    {H G : GroupScheme (Spec (CommRingCat.of F))} (p : H ⟶ G)
    (x : RealCharacterParameter F G) :
    rationalCharacterRestrictReal p x = realCharacterParameterPullback p x := by
  induction x using TensorProduct.inductionOn with
  | tmul t χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Conjugation does not change the real part of a complex parameter. -/
theorem parameterRealPart_parameterConj {H : GroupScheme (Spec (CommRingCat.of F))}
    (z : ComplexCharacterParameter F H) :
    parameterRealPart F H (parameterConj F H z) = parameterRealPart F H z := by
  induction z using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [parameterConj_tmul, parameterRealPart_tmul, parameterRealPart_tmul, Complex.conj_re]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

namespace StandardParabolicFamily

/-- The nested split component maps compatibly to the maximal split torus. -/
theorem nestedSplitComponentHom_comp_f {J₁ J : StandardIndex F G fam.i fam.ν} (hJ : J₁ ≤ J) :
    CommGroupScheme.groupHom (fam.nestedSplitComponentHom hJ) ≫
      CommGroupScheme.groupHom (fam.f J₁) = CommGroupScheme.groupHom (fam.f J) := by
  have : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  have : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  apply (cancel_mono fam.i).mp
  have h := congrArg (fun i => i ≫ fam.p J) (fam.nestedSplitComponentHom_parabolic_comp hJ)
  simpa only [Category.assoc, fam.nestedParabolicHom_comp hJ,
    (fam.isCompatible J₁).factor_comp, (fam.isCompatible J).factor_comp] using h

/-- The embedding `𝔞_J^* → 𝔞_0^*` is the pullback of real parameters along `T → P_J`. -/
theorem chamberEmbedding_eq_pullback (J : StandardIndex F G fam.i fam.ν)
    (x : RealCharacterParameter F (fam.P J)) :
    fam.chamberEmbedding J x = realCharacterParameterPullback (fam.torus J ≫ fam.l J) x := by
  induction x using TensorProduct.inductionOn with
  | tmul t χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end StandardParabolicFamily

end Helpers

section Core

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

namespace StandardParabolicFamily

omit [NumberField F] in
/-- **Projection of a transported exponent to a larger parabolic.** Let `s` be a cell of standard
Bruhat data for `(P_I, P_S)` with target `Q_s ⊆ P_S`, and `W` a parameter of `Q_s` whose real
part, read in `𝔞_0^*` and restricted to the split component of `Q_s`, is `∑ y_α α` over the simple
roots `α ∉ Δ_0^{Q_s}` with `y_α ≤ 0`, the vanishing of `y_α` being detected by the Weyl images of
the simple roots of `M_I`. Then the real part of the restriction `[W]_S` of `W` to the split
component of `P_S`, read in `𝔞_0^*`, is `∑_δ C_δ δ` over all simple roots with `C_δ ≤ 0`, provided
the restrictions of the characters of `P_S` vanish on the coroots of `Δ_0^S`; and if `C_δ = 0`
for every `δ ∉ Δ_0^S`, the Weyl images of the simple roots of `M_I` lie in the root lattice of
`M_S`. -/
theorem exists_nonpos_coeff_nestedExponentRestrict {I S : StandardIndex F G fam.i fam.ν}
    (b : fam.StandardBruhatConstantTermData I S) (s : b.Index)
    [Fintype (SimpleRoot fam.i fam.ν)]
    [Fintype (fam.OmittedLeviSimpleRoot fam.top (b.targetIndex s))]
    (D : RelativeRootReflectionData fam.i)
    (hann : ∀ x : RealCharacterParameter F (fam.P S),
      fam.chamberEmbedding S x ∈ corootAnnihilator fam.i D S.val)
    (W : ComplexCharacterParameter F (fam.P (b.targetIndex s)))
    (y : fam.OmittedLeviSimpleRoot fam.top (b.targetIndex s) → ℝ) (hyle : ∀ α, y α ≤ 0)
    (hyres : rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f (b.targetIndex s)))
        (fam.chamberEmbedding (b.targetIndex s) (parameterRealPart F _ W)) =
      rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f (b.targetIndex s)))
        (∑ α, y α ⊗ₜ[ℤ] α.val.val))
    (hyzero : ∀ α, y α = 0 ↔ ∀ β ∈ I.val, schemeWeylCharacterAction fam.i s.val β ∈
      AddSubgroup.closure (simpleRelativeRoots fam.i fam.ν \ {α.val.val})) :
    ∃ C : SimpleRoot fam.i fam.ν → ℝ, (∀ δ, C δ ≤ 0) ∧
      fam.chamberEmbedding S (parameterRealPart F (fam.P S)
        (fam.nestedExponentRestrict (b.targetIndex_le s) W)) = ∑ δ, C δ ⊗ₜ[ℤ] δ.val ∧
      ((∀ δ : SimpleRoot fam.i fam.ν, δ.val ∉ S.val → C δ = 0) →
        ∀ β ∈ I.val, schemeWeylCharacterAction fam.i s.val β ∈ AddSubgroup.closure S.val) := by
  classical
  have hJS : b.targetIndex s ≤ S := b.targetIndex_le s
  set Y₀ := parameterRealPart F (fam.P S) (fam.nestedExponentRestrict hJS W) with hY₀
  set Z := fam.chamberEmbedding S Y₀ with hZdef
  have hcomp : ∀ {A B C : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B) (g : B ⟶ C) v,
      realCharacterParameterPullback f (realCharacterParameterPullback g v) =
        realCharacterParameterPullback (f ≫ g) v := by
    intro A B C f g v
    rw [realCharacterParameterPullback_comp, LinearMap.comp_apply]
  -- the restriction of `Z` to the split component of `P_S`
  have hZres : rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f S)) Z =
      rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f S))
        (∑ α, y α ⊗ₜ[ℤ] α.val.val) := by
    have h1 := hyres
    rw [rationalCharacterRestrictReal_apply_eq_pullback,
      rationalCharacterRestrictReal_apply_eq_pullback] at h1
    rw [rationalCharacterRestrictReal_apply_eq_pullback,
      rationalCharacterRestrictReal_apply_eq_pullback]
    calc realCharacterParameterPullback (CommGroupScheme.groupHom (fam.f S)) Z
        = realCharacterParameterPullback (fam.a S ≫ fam.l S) Y₀ := by
          rw [hZdef, fam.chamberEmbedding_eq_pullback, hcomp, ← fam.splitComponent_comp_levi]
      _ = realCharacterParameterPullback
            (CommGroupScheme.groupHom (fam.nestedSplitComponentHom hJS) ≫
              fam.a (b.targetIndex s) ≫ fam.l (b.targetIndex s))
            (parameterRealPart F _ W) := by
          rw [hY₀, ← parameterRealPart_pullback, fam.parameterRestrict_nestedExponentRestrict hJS,
            parameterRealPart_pullback]
      _ = realCharacterParameterPullback
            (CommGroupScheme.groupHom (fam.nestedSplitComponentHom hJS))
            (realCharacterParameterPullback (CommGroupScheme.groupHom (fam.f (b.targetIndex s)))
              (fam.chamberEmbedding (b.targetIndex s) (parameterRealPart F _ W))) := by
          rw [fam.chamberEmbedding_eq_pullback,
            hcomp (CommGroupScheme.groupHom (fam.f (b.targetIndex s)))
              (fam.torus (b.targetIndex s) ≫ fam.l (b.targetIndex s)),
            ← fam.splitComponent_comp_levi, hcomp]
      _ = _ := by
          rw [h1, hcomp, fam.nestedSplitComponentHom_comp_f hJS]
  -- `Z` modulo the span of the simple roots of `M_S`
  have hspan : Z - ∑ α, y α ⊗ₜ[ℤ] α.val.val ∈ Submodule.span ℝ
      ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' S.val) := by
    rw [← fam.ker_restrictReal_splitComponent S, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hZres
  have hrange : (fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' S.val =
      Set.range (fun δ : {δ : SimpleRoot fam.i fam.ν // δ.val ∈ S.val} =>
        (1 : ℝ) ⊗ₜ[ℤ] δ.val.val) := by
    ext v
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact ⟨⟨⟨α, S.property hα⟩, hα⟩, rfl⟩
    · rintro ⟨δ, rfl⟩
      exact ⟨δ.val.val, δ.property, rfl⟩
  rw [hrange] at hspan
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  let C : SimpleRoot fam.i fam.ν → ℝ := fun δ =>
    (if h : δ.val ∈ (b.targetIndex s).val then 0 else y ⟨δ, δ.property, h⟩) +
      (if h : δ.val ∈ S.val then t ⟨δ, h⟩ else 0)
  have hZC : Z = ∑ δ, C δ ⊗ₜ[ℤ] δ.val := by
    have hA : ∑ δ : SimpleRoot fam.i fam.ν,
        (if h : δ.val ∈ (b.targetIndex s).val then 0 else y ⟨δ, δ.property, h⟩) ⊗ₜ[ℤ] δ.val =
        ∑ α, y α ⊗ₜ[ℤ] α.val.val := by
      rw [fam.sum_simpleRoots_eq_omitted_add (b.targetIndex s)
        (fun δ => (if h : δ.val ∈ (b.targetIndex s).val then 0 else y ⟨δ, δ.property, h⟩) ⊗ₜ[ℤ]
          δ.val)]
      have h0 : ∑ δ : {δ : SimpleRoot fam.i fam.ν // δ.val ∈ (b.targetIndex s).val},
          (if h : δ.val.val ∈ (b.targetIndex s).val then 0 else y ⟨δ.val, δ.val.property, h⟩) ⊗ₜ[ℤ]
            δ.val.val = 0 :=
        Finset.sum_eq_zero fun δ _ => by rw [dite_eq_left δ.property, zero_tmul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [dite_eq_right α.property.2]
    have hB : ∑ δ : SimpleRoot fam.i fam.ν,
        (if h : δ.val ∈ S.val then t ⟨δ, h⟩ else 0) ⊗ₜ[ℤ] δ.val =
        ∑ δ : {δ : SimpleRoot fam.i fam.ν // δ.val ∈ S.val}, t δ • ((1 : ℝ) ⊗ₜ[ℤ] δ.val.val) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun δ : SimpleRoot fam.i fam.ν => δ.val ∈ S.val)
        (fun δ => (if h : δ.val ∈ S.val then t ⟨δ, h⟩ else 0) ⊗ₜ[ℤ] δ.val)]
      have h0 : ∑ δ : {δ : SimpleRoot fam.i fam.ν // ¬ δ.val ∈ S.val},
          (if h : δ.val.val ∈ S.val then t ⟨δ.val, h⟩ else 0) ⊗ₜ[ℤ] δ.val.val = 0 :=
        Finset.sum_eq_zero fun δ _ => by rw [dite_eq_right δ.property, zero_tmul]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [dite_eq_left δ.property, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [C, add_tmul, Finset.sum_add_distrib, hA, hB, ht]
    abel
  have hC : ∀ δ : SimpleRoot fam.i fam.ν, δ.val ∉ S.val → C δ ≤ 0 := by
    intro δ hδ
    have hδJ : δ.val ∉ (b.targetIndex s).val := fun h => hδ (hJS h)
    simp only [C, dite_eq_right hδJ, dite_eq_right hδ, add_zero]
    exact hyle _
  have hZann : ∑ δ, C δ ⊗ₜ[ℤ] δ.val ∈ corootAnnihilator fam.i D S.val := hZC ▸ hann Y₀
  have hCneg := ArthurRelative.coeff_nonpos_of_mem_corootAnnihilator fam.connectedReductive
    fam.maximalSplit fam.generic D C hC hZann
  refine ⟨C, hCneg, hZC, ?_⟩
  intro hCout β hβ
  have hyout : ∀ α : fam.OmittedLeviSimpleRoot fam.top (b.targetIndex s),
      α.val.val ∉ S.val → y α = 0 := by
    intro α hαS
    have h := hCout α.val hαS
    simp only [C, dite_eq_right α.property.2, dite_eq_right hαS, add_zero] at h
    exact h
  obtain ⟨k, hk⟩ := AddSubmonoid.mem_closure_iff_of_fintype.mp
    (positiveRelativeRoots_subset_closure_simpleRelativeRoots fam.i fam.ν
      (b.weyl_mem_positiveRelativeRoots s hβ))
  rw [hk]
  refine AddSubgroup.sum_mem _ fun δ _ => ?_
  by_cases hδS : δ.val ∈ S.val
  · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure hδS) _
  · have hδJ : δ.val ∉ (b.targetIndex s).val := fun h => hδS (hJS h)
    let α : fam.OmittedLeviSimpleRoot fam.top (b.targetIndex s) := ⟨δ, δ.property, hδJ⟩
    have hcl := (hyzero α).mp (hyout α hδS) β hβ
    obtain ⟨ζ, hζpos, hζ0⟩ := fam.exists_simpleRoot_cocharacter δ
    have hle : AddSubgroup.closure (simpleRelativeRoots fam.i fam.ν \ {δ.val}) ≤
        ((latticePairing fam.T).flip ζ).toAddMonoidHom.ker := by
      rw [AddSubgroup.closure_le]
      intro x hx
      exact hζ0 x hx.1 hx.2
    have hz : latticePairing fam.T (schemeWeylCharacterAction fam.i s.val β) ζ = 0 := hle hcl
    rw [hk, map_sum, LinearMap.sum_apply, Finset.sum_eq_single δ] at hz
    · have hk0 : k δ = 0 := by
        simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at hz
        rcases mul_eq_zero.mp hz with h | h
        · exact_mod_cast h
        · exact absurd h hζpos.ne'
      rw [hk0, zero_smul]
      exact AddSubgroup.zero_mem _
    · intro δ' _ hδ'
      rw [map_nsmul, LinearMap.smul_apply,
        hζ0 δ'.val δ'.property (fun h => hδ' (Subtype.ext h)), smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim

end StandardParabolicFamily

end Core

open StandardParabolicFamily in
set_option maxHeartbeats 4000000 in
/-- **Lapid 2011, Lemma 6, projected to the parabolic of the constant term.** The form `a` is the
pairing with `∑_δ C_δ δ`, the real part of `[sμ]_R` read on `T`; the slope `[sλ]_R` has zero real
part at imaginary `λ`. -/
theorem bruhatLabelRealPart : BruhatLabelRealPartStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi D N d rho hsmooth hcalc hrho J φ hφ S b
    s es ec hDec mu hmu hne
  classical
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := 𝓕.affineP S
  have := 𝓕.finiteTypeP S
  let : Fintype (SimpleRoot 𝓕.i 𝓕.ν) :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).fintype
  let : Fintype (𝓕.OmittedLeviSimpleRoot 𝓕.top (b.targetIndex s)) := Fintype.ofFinite _
  -- Lapid's Lemma 6 for the cell
  have hKmin : IsIwasawaCompact (𝓕.p 𝓕.bot) K := by
    have h0 := hK ⟨∅, Finset.empty_mem_powerset _⟩
    have e : ArthurTruncation.StandardIndex.roots (hG := hG) (hi := hi) (ν := ν)
        ⟨∅, Finset.empty_mem_powerset _⟩ = (∅ : Set (characterLattice T)) := Finset.coe_empty
    rw [e] at h0
    exact h0
  obtain ⟨y, hyle, hyres, hyzero, -⟩ := squareIntegrableBruhatExponentSigns F G 𝓕 K hKmax hKlevi
    hKmin rho hsmooth hrho (idx J) S φ hφ b s es ec hDec mu hmu hne
  have hJS : b.targetIndex s ≤ S := b.targetIndex_le s
  -- the real part of the label does not depend on the imaginary parameter
  let W := weylParameter (𝓕.l (b.sourceIndex s)) (b.piece s).conjugation
    (b.targetLeviRetraction s) mu
  let Y₀ : RealCharacterParameter F (𝓕.P S) :=
    parameterRealPart F (𝓕.P S) (𝓕.nestedExponentRestrict hJS W)
  have hY : ∀ x : RealCharacterParameter F (𝓕.P (idx J)),
      parameterRealPart F (𝓕.P S)
        ((b.piece s).exponentSlope hJS (b.targetLeviRetraction s)
          (imaginaryParameter F (𝓕.P (idx J)) x) +
          (b.piece s).exponentOffset hJS (b.targetLeviRetraction s)
            (mu + halfModulusParameter F (𝓕.P (b.sourceIndex s))) -
          halfModulusParameter F (𝓕.P S)) = Y₀ := by
    intro x
    obtain ⟨j, hj⟩ := (b.piece s).exponentSlope_pullback hJS (b.targetLeviRetraction s)
    have hslope : parameterRealPart F (𝓕.P S)
        ((b.piece s).exponentSlope hJS (b.targetLeviRetraction s)
          (imaginaryParameter F (𝓕.P (idx J)) x)) = 0 := by
      refine parameterRealPart_eq_zero_of_splitRestrict (fam := 𝓕) S _ ?_
      rw [hj, parameterRealPart_pullback, parameterRealPart_imaginaryParameter, map_zero]
    have hoff : (b.piece s).exponentOffset hJS (b.targetLeviRetraction s)
        (mu + halfModulusParameter F (𝓕.P (b.sourceIndex s))) =
        𝓕.nestedExponentRestrict hJS W + halfModulusParameter F (𝓕.P S) := by
      change 𝓕.nestedExponentRestrict hJS (weylParameter (𝓕.l (b.sourceIndex s))
          (b.piece s).conjugation (b.targetLeviRetraction s)
          (mu + halfModulusParameter F (𝓕.P (b.sourceIndex s)) -
            halfModulusParameter F (𝓕.P (b.sourceIndex s)))) +
        halfModulusParameter F (𝓕.P S) = _
      rw [add_sub_cancel_right]
    rw [hoff, ← add_assoc, add_sub_cancel_right, map_add, hslope, zero_add]
  -- the real part read in `𝔞_0^*` is a nonpositive combination of simple roots
  have htP : torusToParabolic F i ν S.1 = 𝓕.torus S ≫ 𝓕.l S := by
    have := 𝓕.mono_p S
    apply (cancel_mono (𝓕.p S)).mp
    exact (torusToParabolic_comp F i ν S.1).trans
      ((𝓕.torus_comp S).symm.trans (Category.assoc _ _ _).symm)
  have hrt : ∀ x : RealCharacterParameter F (𝓕.P S),
      restrictToTorus F i ν S.1 x = 𝓕.chamberEmbedding S x := by
    intro x
    refine (congrArg (fun f => rationalCharacterRestrictReal f x) htP).trans ?_
    exact (rationalCharacterRestrictReal_apply_eq_pullback _ x).trans
      (𝓕.chamberEmbedding_eq_pullback S x).symm
  have hann : ∀ x : RealCharacterParameter F (𝓕.P S),
      𝓕.chamberEmbedding S x ∈ corootAnnihilator 𝓕.i D S.val := by
    intro x
    have hrange := (parabolicSpacesComparison F G hG T i hi ν hν D S.val S.property).2.1
    have hmem : restrictToTorus F i ν S.1 x ∈ corootAnnihilator i D S.1 :=
      hrange ▸ LinearMap.mem_range_self _ x
    rw [← hrt x]
    exact hmem
  obtain ⟨C, hCneg, hZC, hCS⟩ :=
    𝓕.exists_nonpos_coeff_nestedExponentRestrict b s D hann W y hyle hyres hyzero
  -- from now on everything is read on `T`
  let : Fintype (SimpleRoot i ν) := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let C' : SimpleRoot i ν → ℝ := C
  have hZ : restrictToTorus F i ν S.1 Y₀ = ∑ δ : SimpleRoot i ν, C' δ ⊗ₜ[ℤ] δ.val :=
    (hrt Y₀).trans (hZC.trans (Fintype.sum_equiv (Equiv.refl (SimpleRoot 𝓕.i 𝓕.ν))
      (fun δ => C δ ⊗ₜ[ℤ] δ.val) (fun δ : SimpleRoot i ν => C' δ ⊗ₜ[ℤ] δ.val) (fun _ => rfl)))
  have hstd : ∀ α : SimpleRoot i ν, ∃ ζ : cocharacterLattice T,
      0 < latticePairing T α.val ζ ∧
        ∀ β ∈ simpleRelativeRoots i ν, β ≠ α.val → latticePairing T β ζ = 0 :=
    𝓕.exists_simpleRoot_cocharacter
  have hpairC : ∀ v : V T, pair T (∑ δ : SimpleRoot i ν, C' δ ⊗ₜ[ℤ] δ.val) v =
      ∑ δ : SimpleRoot i ν, C' δ * eval T δ.val v := by
    intro v
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [show C' δ ⊗ₜ[ℤ] δ.val = C' δ • ((1 : ℝ) ⊗ₜ[ℤ] δ.val) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply,
      smul_eq_mul, eval_eq_pair]
  have hsf : ∀ g : characterLattice T → (V T →ₗ[ℝ] ℝ),
      ∑ α ∈ ArthurTruncation.simpleFinset ν hG hi, g α = ∑ δ : SimpleRoot i ν, g δ.val :=
    fun g => Finset.sum_subtype _ (fun χ => ArthurTruncation.mem_simpleFinset ..) g
  refine ⟨pair T (∑ δ : SimpleRoot i ν, C' δ ⊗ₜ[ℤ] δ.val),
    ⟨fun χ => if h : χ ∈ simpleRelativeRoots i ν then C' ⟨χ, h⟩ else 0, fun χ => ?_, ?_⟩,
    fun ha => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hCneg _
    · exact le_rfl
  · rw [hsf]
    refine LinearMap.ext fun v => ?_
    rw [hpairC, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    dsimp only
    rw [dite_eq_left δ.property, LinearMap.smul_apply, smul_eq_mul]
  · intro β hβ
    refine hCS (fun δ₀ hδS => ?_) β hβ
    let δ : SimpleRoot i ν := δ₀
    change C' δ = 0
    obtain ⟨ζ, hζpos, hζ0⟩ := hstd δ
    have h0 := congrArg (fun f : V T →ₗ[ℝ] ℝ => f ((1 : ℝ) ⊗ₜ[ℤ] ζ)) ha
    simp only [LinearMap.zero_apply] at h0
    rw [hpairC, Finset.sum_eq_single δ] at h0
    · rw [eval_tmul, one_mul] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd (Int.cast_eq_zero.mp h) hζpos.ne'
    · intro δ' _ hδ'
      rw [eval_tmul, hζ0 δ'.val δ'.property (fun h => hδ' (Subtype.ext h)), Int.cast_zero,
        mul_zero, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro nu
    have hYx : parameterRealPart F (Standard.parabolicScheme i ν S.1)
        (nu - halfModulusParameter F (𝓕.P S)) = Y₀ := hY x
    have hpairZ : ∀ X : V T, pair T (restrictToTorus F i ν S.1 Y₀) X =
        pair T (∑ δ : SimpleRoot i ν, C' δ ⊗ₜ[ℤ] δ.val) X := fun X => by rw [hZ]
    refine ⟨fun X => ?_, fun X => ?_⟩
    · show pair T (restrictToTorus F i ν S.1 (parameterRealPart F (Standard.parabolicScheme i ν S.1)
        (nu - halfModulusParameter F (𝓕.P S)))) X = _
      rw [hYx]
      exact hpairZ X
    · have hYx' : parameterRealPart F (𝓕.P S) (nu - halfModulusParameter F (𝓕.P S)) = Y₀ :=
        hY x
      have hRe : ∀ z w : ComplexCharacterParameter F (𝓕.P S),
          parameterRealPart F _ (z + parameterConj F _ w - (2 : ℂ) • w) =
            parameterRealPart F _ (z - w) := by
        intro z w
        rw [two_smul, map_sub, map_add, map_add, parameterRealPart_parameterConj, map_sub]
        abel
      have hlp : pair T (∑ δ : SimpleRoot i ν, C' δ ⊗ₜ[ℤ] δ.val)
          (ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X) = 0 := by
        rw [hpairC]
        refine Finset.sum_eq_zero fun δ _ => ?_
        rw [(mem_rootAnnihilator _ _).mp (ArthurRelative.levelProjection_mem_rootAnnihilator
          hG hi D hν subset_rfl X) δ.val δ.property, mul_zero]
      let L : V T →ₗ[ℝ] V T :=
        LinearMap.id - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)
      show (complexParameterPairing F (𝓕.P S)
          (nu + parameterConj F (𝓕.P S)
            (halfModulusParameter F (𝓕.P S)) - (2 : ℂ) • halfModulusParameter F (𝓕.P S))
          (toCharacterDual F i ν S.1 (L X))).re = _
      refine (complexParameterPairing_re _ _).trans ?_
      have e1 : parameterRealPart F (𝓕.P S) (nu + parameterConj F (𝓕.P S)
          (halfModulusParameter F (𝓕.P S)) - (2 : ℂ) • halfModulusParameter F (𝓕.P S)) = Y₀ :=
        (hRe _ _).trans hYx'
      refine (congrArg (fun m => realParameterPairing F (𝓕.P S) m
        (toCharacterDual F i ν S.1 (L X))) e1).trans ?_
      refine (realParameterPairing_toCharacterDual F i ν S.1 Y₀ (L X)).trans ?_
      show pair T (restrictToTorus F i ν S.1 Y₀)
        (X - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) X) = _
      rw [map_sub, hpairZ, hpairZ, hlp, sub_zero]

end Langlands.Global
