import Langlands.AlgebraicGeometry.Modules.SupportDimension
import WeilConjectures.AlgebraicGeometry.AmpleImmersionAffineBase
import WeilConjectures.AlgebraicGeometry.Curve
import WeilConjectures.AlgebraicGeometry.Curve.ExistsAmpleOfDimLEOne
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.FiniteOverField
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! # Degrees of invertible sheaves on proper integral curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- Every proper closed subscheme of a proper integral scheme of dimension at
most one is finite over the ground field. -/
theorem isFinite_properClosedSubscheme_of_dim_le_one
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim Y ≤ 1)
    (J : Y.IdealSheafData) (hJ : J ≠ ⊥) : IsFinite (J.subschemeι ≫ p) := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : IsNoetherian Y := Scheme.Modules.isNoetherian_of_isProper k (X := Y)
  have hsup : J.support ≠ ⊤ := fun h ↦ hJ ((Scheme.IdealSheafData.support_eq_top_iff).mp h)
  let U : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hsmall (T : IrreducibleCloseds Y) (hT : (T : Set Y) ⊆ J.support) : Order.height T < 1 := by
    have ht : T < U := lt_of_le_of_ne (Set.subset_univ _) fun h ↦ by
      have hU : (U : Set Y) ⊆ J.support := h ▸ hT
      exact hsup (eq_top_iff.mpr hU)
    have hdim' : (Order.height U : WithBot ℕ∞) ≤ 1 :=
      (Order.height_le_krullDim _).trans hdim
    by_contra! hge
    have ht' : (2 : ℕ∞) ≤ Order.height U := by
      calc
        2 = 1 + 1 := by decide
        _ ≤ Order.height T + 1 := by gcongr
        _ ≤ _ := Order.height_add_one_le ht
    have hcontra : (2 : WithBot ℕ∞) ≤ 1 := (WithBot.coe_le_coe.mpr ht').trans hdim'
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hcontra
  have hfin := (Langlands.AlgebraicGeometry.Modules.NoetherianVanishing.finite_and_closedPoints_of_height_lt_one
    J.support hsmall).1
  let : Finite (J.support : Set Y) := hfin.to_subtype
  have hR : Set.range J.subschemeι = (J.support : Set Y) := J.range_subschemeι
  let : Finite J.subscheme := Finite.of_injective
    (fun z ↦ (⟨J.subschemeι z, hR ▸ Set.mem_range_self z⟩ : (J.support : Set Y)))
    (fun _ _ h ↦ J.subschemeι.isEmbedding.injective (congrArg Subtype.val h))
  exact IsFinite.of_finite_of_locallyOfFiniteType _

/-- Tensoring by the dual of an effective Cartier ideal finite over the field
adds the dimension of the divisor's global functions to the Euler characteristic. -/
theorem eulerChar_tensor_dual_toModules_eq
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (J : Y.IdealSheafData) (hJ : J.IsInvertible) [IsFinite (J.subschemeι ≫ p)]
    (L : Y.Modules) [L.IsInvertible] :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    (L ⊗ J.toModulesᵛ).eulerChar k = L.eulerChar k + ((J.subschemeι ≫ p).finrankΓ : ℤ) := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : J.subscheme.Over (Spec (.of k)) := ⟨J.subschemeι ≫ p⟩
  let : IsFinite (J.subscheme ↘ Spec (.of k)) := inferInstanceAs (IsFinite (J.subschemeι ≫ p))
  let : IsAffine J.subscheme := isAffine_of_isAffineHom (J.subschemeι ≫ p)
  let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
  let : J.toModules.IsInvertible := hJ.isInvertible_toModules
  let N := L ⊗ J.toModulesᵛ
  let M := (Scheme.Modules.pullback J.subschemeι).obj N
  let : M.IsInvertible := inferInstanceAs (((Scheme.Modules.pullback J.subschemeι).obj N).IsInvertible)
  have : M.IsQuasicoherent := Scheme.Modules.IsInvertible.isQuasicoherent _
  have hM : M.eulerChar k = ((J.subschemeι ≫ p).finrankΓ : ℤ) := by
    have hvan (q : ℕ) (hq : 0 < q) : Subsingleton (M.H q) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      exact Scheme.Modules.subsingleton_H_succ_of_isAffine M n
    rw [Scheme.Modules.eulerChar_eq_sum_range_of_subsingleton k M (D := 0) hvan]
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
    exact_mod_cast Scheme.Modules.finrankH_zero_eq_finrankΓ_of_isFinite (k := k) M
  obtain ⟨d⟩ := Scheme.Modules.nonempty_tensorObj_dual_iso_unit J.toModules
  have e : J.toModules ⊗ N ≅ L :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso L d ≪≫ ρ_ L
  have hχ := Scheme.Modules.eulerChar_tensorObj_eq_add k J N
  change (𝟙_ Y.Modules ⊗ N).eulerChar k = (J.toModules ⊗ N).eulerChar k + M.eulerChar k at hχ
  rw [Scheme.Modules.eulerChar_congr k (λ_ N), Scheme.Modules.eulerChar_congr k e, hM] at hχ
  exact hχ

/-- The degree of the dual of an effective Cartier ideal finite over the
ground field is the dimension of the divisor's global functions. -/
theorem degree_dual_toModules_eq_finrankΓ
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (J : Y.IdealSheafData) (hJ : J.IsInvertible) [IsFinite (J.subschemeι ≫ p)] :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    J.toModulesᵛ.degree k = ((J.subschemeι ≫ p).finrankΓ : ℤ) := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  have h := eulerChar_tensor_dual_toModules_eq p J hJ (𝟙_ Y.Modules)
  change (𝟙_ Y.Modules ⊗ J.toModulesᵛ).eulerChar k =
    (𝟙_ Y.Modules).eulerChar k + ((J.subschemeι ≫ p).finrankΓ : ℤ) at h
  rw [Scheme.Modules.eulerChar_congr k (λ_ _)] at h
  change J.toModulesᵛ.eulerChar k - (𝟙_ Y.Modules).eulerChar k = _
  rw [h, add_sub_cancel_left]

private theorem exists_dual_cartierIdeal_of_generatingSections
    {Y : Scheme.{u}} [IsIntegral Y] (L : Y.Modules) [L.IsInvertible]
    (σ : SheafOfModules.GeneratingSections L) :
    ∃ J : Y.IdealSheafData, J.IsInvertible ∧ Nonempty (L ≅ J.toModulesᵛ) := by
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ Y.Modules)
  let F := Scheme.Modules.restrictFunctor (⊤ : Y.Opens).ι
  let : F.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.restrictAdjunction (⊤ : Y.Opens).ι)
  have hp : Epi (F.map σ.π) := @Functor.map_epi _ _ _ _ F inferInstance _ _ σ.π σ.epi
  obtain ⟨a, ha⟩ := Scheme.Modules.exists_generatesAt_of_epi σ.π
    (U := ⊤) (x := genericPoint Y) (by trivial) hp
  let s : 𝟙_ Y.Modules ⟶ L := SheafOfModules.ιFree (R := Y.ringCatSheaf) a ≫ σ.π
  have hs : genericPoint Y ∈ (Scheme.Modules.Hom.zeroLocus s).support.compl :=
    (Scheme.Modules.generatesAt_iff_mem_compl_support s _).mp ha
  let J := Scheme.Modules.Hom.zeroLocus s
  have hJ : J.IsInvertible := (Scheme.Modules.Hom.isLocallyPrincipal_zeroLocus s).isInvertible
    fun h ↦ by
      change J = ⊥ at h
      change genericPoint Y ∉ J.support at hs
      rw [h, Scheme.IdealSheafData.support_bot] at hs
      exact hs trivial
  obtain ⟨e⟩ := Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj s hJ
  exact ⟨J, hJ, ⟨e ≪≫ ρ_ _⟩⟩

private theorem exists_ample_of_proper_dim_le_one
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim Y ≤ 1) :
    ∃ H : Y.Modules, AlgebraicGeometry.IsAmple p H := by
  obtain ⟨L, hL, ha⟩ := Scheme.Modules.exists_isAmple_of_dim_le_one p hdim
  let := hL
  obtain ⟨_, _, d, i, hi, hif, _⟩ := ha.exists_immersion_affine_base k Y p L
  let := hi
  let a := ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)) ↘ Spec (.of k)
  let : IsProper (i ≫ a) := hif.symm ▸ inferInstanceAs (IsProper p)
  let : IsProper i := IsProper.of_comp i a
  have hi' : IsClosedImmersion i := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  let H := ProjectiveSpace.twistRestrict i 1
  have hH : IsVeryAmple p H := ⟨_, i, inferInstance, hi', hif, ⟨Iso.refl _⟩⟩
  exact ⟨H, hH.isInvertible, 1, Nat.one_pos, hH.tensorPow Nat.one_pos⟩

private theorem invertibleIdeal_ne_bot {Y : Scheme.{u}} [IsIntegral Y]
    {J : Y.IdealSheafData} (hJ : J.IsInvertible) : J ≠ ⊥ := by
  intro h
  obtain ⟨U, hU, a, ha, heq⟩ := hJ (genericPoint Y)
  let : Nonempty U.1 := ⟨⟨genericPoint Y, hU⟩⟩
  rw [h, Scheme.IdealSheafData.ideal_bot] at heq
  have hz : Ideal.span {a} = ⊥ := heq.symm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Ideal.span_singleton_eq_bot.mp hz)

/-- Euler-characteristic degree is additive under tensor product on a proper
integral curve, including when the curve is singular. -/
theorem integralCurve_degree_tensorObj
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim Y ≤ 1)
    (L M : Y.Modules) [L.IsInvertible] [M.IsInvertible] :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    (L ⊗ M).degree k = L.degree k + M.degree k := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  obtain ⟨H, hH⟩ := exists_ample_of_proper_dim_le_one p hdim
  let : H.IsInvertible := hH.isInvertible
  have := Scheme.Modules.IsInvertible.isQuasicoherent M
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible M
  have : M.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree M
  have : M.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation M
  let U : Y.Modules := 𝟙_ Y.Modules
  let : U.IsInvertible := inferInstanceAs ((𝟙_ Y.Modules).IsInvertible)
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible U
  have : U.IsQuasicoherent := Scheme.Modules.IsInvertible.isQuasicoherent U
  have : U.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree U
  have : U.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation U
  obtain ⟨a, ha⟩ := Scheme.Modules.exists_generatingSections_tensorObj_tensorPow p hH M
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_generatingSections_tensorObj_tensorPow p hH U
  let n := max a b
  obtain ⟨σ⟩ := ha n (le_max_left _ _)
  obtain ⟨τ⟩ := hb n (le_max_right _ _)
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := exists_dual_cartierIdeal_of_generatingSections _ σ
  obtain ⟨I, hI, ⟨eI⟩⟩ := exists_dual_cartierIdeal_of_generatingSections _ τ
  let : IsFinite (J.subschemeι ≫ p) :=
    isFinite_properClosedSubscheme_of_dim_le_one p hdim J (invertibleIdeal_ne_bot hJ)
  let : IsFinite (I.subschemeι ≫ p) :=
    isFinite_properClosedSubscheme_of_dim_le_one p hdim I (invertibleIdeal_ne_bot hI)
  let e : H.tensorPow n ≅ I.toModulesᵛ := (λ_ _).symm ≪≫ eI
  have htwist (N : Y.Modules) [N.IsInvertible] :
      (N ⊗ H.tensorPow n).eulerChar k = N.eulerChar k + ((I.subschemeι ≫ p).finrankΓ : ℤ) :=
    (Scheme.Modules.eulerChar_congr k (whiskerLeftIso N e)).trans
      (eulerChar_tensor_dual_toModules_eq p I hI N)
  have h₁ := htwist (L ⊗ M)
  have h₂ := htwist M
  rw [Scheme.Modules.eulerChar_congr k (α_ _ _ _ ≪≫ whiskerLeftIso L eJ)] at h₁
  rw [Scheme.Modules.eulerChar_congr k eJ] at h₂
  have h₃ : (L ⊗ J.toModulesᵛ).eulerChar k = L.eulerChar k +
      ((J.subschemeι ≫ p).finrankΓ : ℤ) := eulerChar_tensor_dual_toModules_eq p J hJ L
  have h₄ : J.toModulesᵛ.degree k = ((J.subschemeι ≫ p).finrankΓ : ℤ) :=
    degree_dual_toModules_eq_finrankΓ p J hJ
  change (L ⊗ M).degree k = L.degree k + M.degree k
  simp only [Scheme.Modules.degree] at h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄]

/-- The degree homomorphism on the Picard group of a proper integral curve,
defined by the Euler characteristic of an invertible sheaf. -/
def integralCurvePicDegree
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim Y ≤ 1) :
    Additive Y.Pic →+ ℤ where
  toFun L := p.picDegree L.toMul
  map_zero' := by
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    change p.picDegree (1 : Y.Pic) = 0
    rw [Scheme.Hom.picDegree_eq, Scheme.Modules.degree_congr k Scheme.Pic.oneIso]
    exact sub_self _
  map_add' L M := by
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    change p.picDegree (L.toMul * M.toMul) = p.picDegree L.toMul + p.picDegree M.toMul
    rw [Scheme.Hom.picDegree_eq, Scheme.Hom.picDegree_eq, Scheme.Hom.picDegree_eq,
      Scheme.Modules.degree_congr k (Scheme.Pic.mulIso L.toMul M.toMul)]
    exact integralCurve_degree_tensorObj p hdim _ _

end Langlands.AbelianScheme
