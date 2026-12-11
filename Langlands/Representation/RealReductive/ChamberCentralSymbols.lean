import Langlands.Algebra.ParabolicCenterProjectionFiniteProof
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.ChamberRadialSymbol
import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # Finiteness of the central split symbols on a minimal parabolic chamber -/

noncomputable section

set_option autoImplicit false

universe u v w

open LieAlgebra MvPolynomial
open scoped TensorProduct
open Langlands.Algebra.ParabolicCenterProjection Langlands.Algebra.LieEnvelopingSymbol
open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.IsPositiveAdjointForm

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "𝔤ℂ" => R.complexLieAlgebra

/-- The point with zero central split coordinate and simple-root coordinates one. -/
def chamberIntegralDirection (hP : P.IsMinimal) : P.splitPart :=
  (P.splitSimpleRootCoordinates hP).symm (0, fun _ => 1)

theorem simpleRestrictedRoot_chamberIntegralDirection (hP : P.IsMinimal)
    (i : P.simpleRestrictedRoots) :
    (i : Module.Dual ℝ P.splitPart) (P.chamberIntegralDirection hP) = 1 := by
  rw [← P.splitSimpleRootCoordinates_snd_apply hP, chamberIntegralDirection,
    LinearEquiv.apply_symm_apply]

theorem chamberIntegralDirection_mem_openPositiveChamber (hP : P.IsMinimal) :
    P.chamberIntegralDirection hP ∈ P.openPositiveChamber := by
  rw [P.mem_openPositiveChamber_iff_simpleRestrictedRoots]
  exact fun i => P.simpleRestrictedRoot_chamberIntegralDirection hP i ▸ zero_lt_one

private theorem root_chamberIntegralDirection_isInteger (hP : P.IsMinimal)
    {α : Module.Dual ℝ P.splitPart} (hα : P.rootSpace α ≠ ⊥) :
    ∃ n : ℤ, α (P.chamberIntegralDirection hP) = (n : ℝ) := by
  by_cases h0 : α = 0
  · exact ⟨0, by simp [h0]⟩
  have hpos (β : Module.Dual ℝ P.splitPart) (hβ : β ∈ P.positiveRoots) :
      ∃ n : ℤ, β (P.chamberIntegralDirection hP) = (n : ℝ) := by
    obtain ⟨c, hc⟩ := P.exists_sum_simpleRestrictedRoots hβ
    refine ⟨(∑ i, c i : ℕ), ?_⟩
    rw [hc]
    simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
      smul_eq_mul, P.simpleRestrictedRoot_chamberIntegralDirection hP, mul_one]
    push_cast
    rfl
  have hne := P.isRoot_apply_regularElement_ne_zero ⟨h0, hα⟩
  rcases lt_or_gt_of_ne hne with hn | hp
  · obtain ⟨n, hn'⟩ := hpos (-α)
      ⟨P.isRoot_neg ⟨h0, hα⟩, by simpa only [LinearMap.neg_apply, neg_pos] using hn⟩
    exact ⟨-n, by simpa only [Int.cast_neg, LinearMap.neg_apply, neg_neg] using congrArg Neg.neg hn'⟩
  · exact hpos α ⟨⟨h0, hα⟩, hp⟩

/-- The complexified splitting direction used for the integral Cartan grading. -/
def chamberIntegralElement (hP : P.IsMinimal) : 𝔤ℂ :=
  (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (P.chamberIntegralDirection hP)

private theorem span_chamberIntegralElement (hP : P.IsMinimal) :
    Submodule.span ℂ {Z : 𝔤ℂ | ∃ n : ℤ, ⁅P.chamberIntegralElement hP, Z⁆ = (n : ℂ) • Z}
      = ⊤ := by
  let S := Submodule.span ℂ
    {Z : 𝔤ℂ | ∃ n : ℤ, ⁅P.chamberIntegralElement hP, Z⁆ = (n : ℂ) • Z}
  let j := TensorProduct.mk ℝ ℂ R.lieAlgebra (1 : ℂ)
  let T := (S.restrictScalars ℝ).comap j
  have hroot : R.lieAlgebra.toSubmodule ≤ T.map R.lieAlgebra.toSubmodule.subtype := by
    conv_lhs => rw [← P.iSup_rootSpace_eq_lieAlgebra]
    refine iSup_le fun α Y hY => ?_
    by_cases h0 : Y = 0
    · rw [h0]; exact Submodule.zero_mem _
    have hα := (P.rootSpace α).ne_bot_iff.mpr ⟨Y, hY, h0⟩
    obtain ⟨n, hn⟩ := P.root_chamberIntegralDirection_isInteger hP hα
    let X : R.lieAlgebra := ⟨Y, (P.mem_rootSpace.mp hY).1⟩
    refine ⟨X, Submodule.subset_span ⟨n, ?_⟩, rfl⟩
    have hx : ⁅P.splitLieMap (P.chamberIntegralDirection hP), X⁆ = (n : ℝ) • X := by
      apply Subtype.ext
      change (P.chamberIntegralDirection hP : 𝔸) * Y -
        Y * (P.chamberIntegralDirection hP : 𝔸) = (n : ℝ) • Y
      simpa only [hn] using (P.mem_rootSpace.mp hY).2 (P.chamberIntegralDirection hP)
    change ⁅P.chamberIntegralElement hP, (1 : ℂ) ⊗ₜ[ℝ] X⁆ = (n : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X)
    rw [chamberIntegralElement, ExtendScalars.bracket_tmul, one_mul, hx,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  have hpure (X : R.lieAlgebra) : (1 : ℂ) ⊗ₜ[ℝ] X ∈ S := by
    obtain ⟨Y, hY, he⟩ := hroot X.property
    have he' : Y = X := Subtype.ext he
    exact he' ▸ hY
  change S = ⊤
  refine top_unique fun Z hZ => ?_
  clear hZ
  refine TensorProduct.inductionOn (motive := fun Z => Z ∈ S) Z ?_ ?_
  · intro c X
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using S.smul_mem c (hpure X)
  · exact fun X Y hX hY => S.add_mem hX hY

private theorem lie_split_eq_zero_of_chamberIntegralElement (hP : P.IsMinimal) {X : 𝔤ℂ}
    (hX : ⁅P.chamberIntegralElement hP, X⁆ = 0) (H : P.splitPart) :
    ⁅X, (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H⁆ = 0 := by
  let H₀ := P.chamberIntegralDirection hP
  have hmem : (H : 𝔸) ∈ (P.chamberPointParabolic hP H₀).splitPart := by
    apply (chamberPointRootKernel P hP H₀ H).mpr
    intro α hα hz
    exact ((P.chamberIntegralDirection_mem_openPositiveChamber hP α hα).ne' hz).elim
  have hcomm := (P.mem_chamberPointParabolic_splitPart hP H₀).mp hmem
  have hreal (Y : R.lieAlgebra) (hY : ⁅P.splitLieMap H₀, Y⁆ = 0) :
      ⁅Y, P.splitLieMap H⁆ = 0 := by
    apply Subtype.ext
    exact sub_eq_zero.mpr (hcomm.2 _ Y.property (sub_eq_zero.mp (congrArg Subtype.val hY))).symm
  have hre : ⁅P.splitLieMap H₀, reTensor R.lieAlgebra X⁆ = 0 := by
    rw [← reTensor_tmul_lie]
    exact (congrArg (reTensor R.lieAlgebra) hX).trans (map_zero _)
  have him : ⁅P.splitLieMap H₀, imTensor R.lieAlgebra X⁆ = 0 := by
    rw [← imTensor_tmul_lie]
    exact (congrArg (imTensor R.lieAlgebra) hX).trans (map_zero _)
  nth_rewrite 1 [← one_tmul_re_add_I_tmul_im X]
  simp only [add_lie, ExtendScalars.bracket_tmul, hreal _ hre, hreal _ him,
    TensorProduct.tmul_zero, add_zero]

/-- Cartan and grading data obtained from the integral direction in the open chamber. -/
def chamberGradingData (hP : P.IsMinimal) : GradingData 𝔤ℂ (P.chamberIntegralElement hP) :=
  Classical.choice (nonempty_gradingData R.hasCentralRadical_complexLieAlgebra.radical_eq_center
    _ (P.span_chamberIntegralElement hP))

variable {I : Type w} (b : Module.Basis I ℝ P.splitPart)

local notation "q" => (P.chamberSplitLinearSymbol b)

theorem chamberSplitLinearSymbol_basis (i : I) :
    q ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i)) = X i := by
  rw [chamberSplitLinearSymbol, LinearMap.comp_apply, P.chamberSplitProjection_splitLieMap]
  have hi : b.baseChange ℂ i = (1 : ℂ) ⊗ₜ[ℝ] b i := b.baseChange_apply ℂ i
  rw [← hi]
  exact (b.baseChange ℂ).constr_basis ℂ (MvPolynomial.X : I → MvPolynomial I ℂ) i

private theorem chamberSplitLinearSymbol_isHomogeneous [Fintype I] (Z : 𝔤ℂ) :
    (q Z).IsHomogeneous 1 := by
  rw [chamberSplitLinearSymbol, LinearMap.comp_apply, Module.Basis.constr_apply_fintype]
  exact IsHomogeneous.sum _ _ _ fun i _ =>
    (homogeneousSubmodule I ℂ 1).smul_mem _ (isHomogeneous_X ℂ i)

variable (hP : P.IsMinimal)

local notation "D" => (P.chamberGradingData hP)

/-- Substitute the split projections of the zero-weight vectors for the Cartan variables. -/
def chamberCartanSubstitution : MvPolynomial (D).zeroIndex ℂ →ₐ[ℂ] MvPolynomial I ℂ :=
  aeval fun i => q ((D).basis i.1)

private theorem chamberCartanSubstitution_comp_zeroRestrict :
    (P.chamberCartanSubstitution b hP).comp (D).zeroRestrict = aeval (q ∘ (D).basis) := by
  apply algHom_ext
  intro i
  by_cases hi : (D).φ i = 0
  · rw [AlgHom.comp_apply, (D).zeroRestrict_X_val ⟨i, hi⟩, chamberCartanSubstitution,
      aeval_X, aeval_X]
    rfl
  · have hc : ∀ H : P.splitPart, ⁅((D).reg : 𝔤ℂ), (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H⁆ = 0 :=
      P.lie_split_eq_zero_of_chamberIntegralElement hP
        ((D).lie_eq_zero _ (D).H_mem _ (D).reg.property)
    have hz := P.chamberSplitProjection_lie_eq_zero ((D).basis i) hc
    rw [(D).lie_reg, map_smul] at hz
    have hne : (D).ev i ≠ 0 := by
      intro hz
      exact hi (by simp [← (D).re_ev, hz])
    have hkill := (smul_eq_zero.mp hz).resolve_left hne
    rw [AlgHom.comp_apply, (D).zeroRestrict_X_of_ne hi, map_zero, aeval_X, Function.comp_apply,
      chamberSplitLinearSymbol, LinearMap.comp_apply, hkill, map_zero]

private theorem chamberCartanSubstitution_surjective :
    Function.Surjective (P.chamberCartanSubstitution b hP) := by
  rw [← AlgHom.range_eq_top]
  refine top_unique ?_
  rw [← adjoin_range_X]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  refine ⟨(D).zeroRestrict (ξ (D).basis ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i))), ?_⟩
  change ((P.chamberCartanSubstitution b hP).comp (D).zeroRestrict)
    (ξ (D).basis ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (b i))) = X i
  rw [P.chamberCartanSubstitution_comp_zeroRestrict b hP]
  have he : (aeval (q ∘ (D).basis)).toLinearMap.comp (ξ (D).basis) = q := by
    apply (D).basis.ext
    intro j
    simp
  exact (LinearMap.congr_fun he _).trans (P.chamberSplitLinearSymbol_basis b i)

/-- The degree symbols of the selected central generators after projection to the split part. -/
def chamberCentralLeadForm (i : (D).LeadIndex) : MvPolynomial I ℂ :=
  P.chamberCartanSubstitution b hP ((D).leadForm i)

theorem radialPrincipalSymbol_leadElement {l : List (D).ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (i : (D).LeadIndex) :
    radialPrincipalSymbol (D).basis hl hall q ((D).leadDegree i) ((D).leadElement i).val =
      P.chamberCentralLeadForm b hP i := by
  change (aeval (q ∘ (D).basis)) (symbol (D).basis hl hall ((D).leadDegree i) ((D).leadElement i).val) =
    P.chamberCentralLeadForm b hP i
  rw [← P.chamberCartanSubstitution_comp_zeroRestrict b hP, AlgHom.comp_apply,
    chamberCentralLeadForm]
  congr 1
  cases i with
  | inl k => exact (D).zeroRestrict_symbol_gelfand hl hall (k.val + 1)
  | inr j => exact (D).zeroRestrict_symbol_ι hl hall (GradingData.centerBasis 𝔤ℂ j)

theorem chamberCentralLeadForm_isHomogeneous [Fintype I] (i : (D).LeadIndex) :
    (P.chamberCentralLeadForm b hP i).IsHomogeneous ((D).leadDegree i) := by
  classical
  let l := (Finset.univ : Finset (D).ι).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hall (j : (D).ι) : j ∈ l := Finset.mem_toList.mpr (Finset.mem_univ _)
  rw [← P.radialPrincipalSymbol_leadElement b hP hl hall]
  simpa only [radialPrincipalSymbol, symbol, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    one_mul] using
    (homogeneousComponent_isHomogeneous _ _).aeval (q ∘ (D).basis)
      (fun j => P.chamberSplitLinearSymbol_isHomogeneous b ((D).basis j))

private theorem moduleFinite_adjoin_range_comp {A B J : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (p : J → A) (f : A →ₐ[ℂ] B)
    (hf : Function.Surjective f) (hp : Module.Finite (Algebra.adjoin ℂ (Set.range p)) A) :
    Module.Finite (Algebra.adjoin ℂ (Set.range (fun j => f (p j)))) B := by
  rw [Set.range_comp', ← AlgHom.map_adjoin]
  let S := Algebra.adjoin ℂ (Set.range p)
  let T := S.map f
  let g : S →ₐ[ℂ] T := (f.comp S.val).codRestrict T fun a => ⟨a, a.property, rfl⟩
  have hS : S.val.Finite := (RingHom.finite_algebraMap (A := S) (B := A)).mpr hp
  have hcomp : (T.val.comp g).Finite := (AlgHom.Finite.of_surjective f hf).comp hS
  exact (RingHom.finite_algebraMap (A := T) (B := B)).mp (AlgHom.Finite.of_comp_finite hcomp)

/-- The split polynomial ring is finite over the subalgebra generated by the central symbols. -/
theorem moduleFinite_chamberCentralLeadForm :
    Module.Finite (Algebra.adjoin ℂ (Set.range (P.chamberCentralLeadForm b hP)))
      (MvPolynomial I ℂ) :=
  moduleFinite_adjoin_range_comp (D).leadForm (P.chamberCartanSubstitution b hP)
    (P.chamberCartanSubstitution_surjective b hP) (D).moduleFinite_leadForm

end Langlands.RealReductive.ParabolicPair
