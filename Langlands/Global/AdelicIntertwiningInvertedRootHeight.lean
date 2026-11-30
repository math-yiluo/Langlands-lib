import Langlands.Global.AdelicIntertwiningInvertedElementaryChain
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicWeylPositiveTransport
import Langlands.Global.AdelicEisensteinParameterDecay
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicIntertwiningConvergenceReduction

/-! # Height powers along an elementary chain with inverted step roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Helpers

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
/-- Restriction of real parameters is adjoint to the covariant map on real character duals. -/
theorem realParameterPairing_rationalCharacterRestrictReal
    {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H' ⟶ H)
    (y : RealCharacterParameter F H) (Y : RealCharacterDual F H') :
    realParameterPairing F H' (rationalCharacterRestrictReal f y) Y =
      realParameterPairing F H y (realCharacterDualMap F H' H f Y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A real linear form vanishing on the kernel of another is a multiple of it. -/
theorem exists_eq_mul_of_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f g : V →ₗ[ℝ] ℝ) (h : ∀ x, f x = 0 → g x = 0) : ∃ κ : ℝ, ∀ x, g x = κ * f x := by
  by_cases hf : ∃ x₀, f x₀ ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hf
    refine ⟨g x₀ / f x₀, fun x => ?_⟩
    have h1 := h (x - (f x / f x₀) • x₀) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
    rw [h1]
    ring
  · push Not at hf
    exact ⟨0, fun x => by rw [h x (hf x), zero_mul]⟩

variable {G P P' : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine P.X.left] [IsAffine P'.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {p' : P' ⟶ G} [IsClosedImmersion p'.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

/-- `H_P = f_*(H_{P'})` for a morphism `f : P' → P` over `G`. -/
theorem AdelicGroupPoints.IsIwasawaCompact.height_eq_realCharacterDualMap_of_comp_eq (hK : IsIwasawaCompact p K)
    (f : P' ⟶ P) (hf : f ≫ p = p') (hK' : IsIwasawaCompact p' K) (g : AdelicGroupPoints F G) :
    hK.height g = realCharacterDualMap F P' P f (hK'.height g) := by
  subst hf
  exact hK.height_eq_realCharacterDualMap f hK' g

end Helpers

namespace StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Point" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

/-- **Weyl transport of height powers.** Let `(W, C)` be a Weyl conjugation from `P_S` to `P_Q`
and `π` a retraction of the Levi of `P_Q`. For every `x ∈ G(𝔸)` there is `u ∈ U_Q(𝔸)` with
`m_{P_S}(W⁻¹ x)^λ = m_{P_Q}(x)^{W λ} · m_{P_S}(W⁻¹ u)^λ` for every parameter `λ` of `P_S`. -/
theorem exists_heightPower_inv_mul_eq {K : Subgroup (AdelicGroupPoints F G)}
    {S Q : StandardIndex F G fam.i fam.ν} {W : Point} {C : fam.M Q ⟶ fam.M S}
    (hW : IsWeylConjugation (fam.p S) (fam.l S) (fam.p Q) (fam.l Q) W C)
    {π : fam.P Q ⟶ fam.M Q} (hπ : fam.l Q ≫ π = 𝟙 _)
    (hS : IsIwasawaCompact (fam.p S) K) (hQ : IsIwasawaCompact (fam.p Q) K)
    (x : AdelicGroupPoints F G) :
    ∃ u : AdelicGroupPoints F (fam.U Q), ∀ lam : ComplexCharacterParameter F (fam.P S),
      hS.heightPower lam ((innerAdelicPoint F G W)⁻¹ * x) =
        hQ.heightPower (weylParameter (fam.l S) C π lam) x *
          hS.heightPower lam ((innerAdelicPoint F G W)⁻¹ *
            map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) u) := by
  have : IsIso (subgroupMultiplication (fam.l Q) (fam.iU Q)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation Q)
      fam.connectedReductive (fam.isUnipotentRadical Q)
  set Wa := innerAdelicPoint F G W
  obtain ⟨p₀, k, hk, hp₀⟩ := hQ.exists_eq x
  let m₀ : AdelicGroupPoints F (fam.M Q) := leviComponent (fam.l Q) (fam.iU Q) p₀
  let u₀ : AdelicGroupPoints F (fam.U Q) := radicalComponent (fam.l Q) (fam.iU Q) p₀
  have hpFact : map F (fam.M Q) (fam.P Q) (fam.l Q) m₀ * map F (fam.U Q) (fam.P Q) (fam.iU Q) u₀ =
      p₀ := leviComponent_mul_radicalComponent (fam.l Q) (fam.iU Q) p₀
  refine ⟨u₀, fun lam => ?_⟩
  -- conjugation of the Levi factor
  have hconj : Wa⁻¹ * map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m₀ * Wa =
      map F (fam.P S) G (fam.p S) (map F (fam.M Q) (fam.P S) (C ≫ fam.l S) m₀) := by
    rw [← map_comp_apply_of_hom, Category.assoc, hW.comp_eq]
    change _ = m₀ ≫ ((fam.l Q ≫ fam.p Q) ≫ (G.innerIso W).inv).hom.hom
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_inv_adelic]
    rfl
  have hx : Wa⁻¹ * x = map F (fam.P S) G (fam.p S) (map F (fam.M Q) (fam.P S) (C ≫ fam.l S) m₀) *
      (Wa⁻¹ * map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) u₀) * k := by
    rw [← hconj, ← hp₀, ← hpFact, map_mul, map_comp_apply_of_hom, map_comp_apply_of_hom]
    group
  have hsrc : hS.heightPower lam (Wa⁻¹ * x) =
      parameterPower F (fam.P S) lam (map F (fam.M Q) (fam.P S) (C ≫ fam.l S) m₀) *
        hS.heightPower lam (Wa⁻¹ * map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) u₀) := by
    rw [hx, IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower, hS.height_mul_right _ hk,
      hS.height_map_mul, map_add, Complex.exp_add]
    rfl
  have htgt : hQ.heightPower (weylParameter (fam.l S) C π lam) x =
      parameterPower F (fam.P S) lam (map F (fam.M Q) (fam.P S) (C ≫ fam.l S) m₀) := by
    unfold IsIwasawaCompact.heightPower
    rw [hQ.height_eq hk hp₀, ← hpFact, characterLog_mul, characterLog_map F (fam.U Q) (fam.P Q),
      characterLog_eq_zero_of_isUnipotent (fam.isUnipotentRadical Q).1.isUnipotent u₀, map_zero,
      add_zero]
    change parameterPower F (fam.P Q) (weylParameter (fam.l S) C π lam)
      (map F (fam.M Q) (fam.P Q) (fam.l Q) m₀) = _
    rw [weylParameter_power, ← map_comp_apply_of_hom, ← Category.assoc, hπ, Category.id_comp]
  rw [hsrc, htgt]

variable [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]

/-- **Height powers on an elementary step.** Let `S = L ∪ {a}` for a simple root `a ∉ L`, let
`L' ⊆ S`, and let `n` be a rational point of the Levi of `S`. There is a bound `C` such that for
every `v ∈ U_{L'}(𝔸)` the absolute value of the height power `m_{P_L}(n⁻¹ v)^λ` is
`exp(κ · Re B(λ, a ∘ f_L))` for some `κ ≤ C` independent of `λ`, where `B(λ, a ∘ f_L)` is the
complex root form `rootFunctional` of `a ∘ f_L` at `λ`. -/
theorem exists_norm_heightPower_step_eq {K : Subgroup (AdelicGroupPoints F G)}
    (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
    {L L' S : StandardIndex F G fam.i fam.ν} {a : characterLattice fam.T}
    (ha : a ∈ simpleRelativeRoots fam.i fam.ν) (haL : a ∉ L.val) (hS : S.val = insert a L.val)
    (hL'S : L'.val ⊆ S.val) {n : Point} (hn : n ∈ standardLeviPoints fam.i fam.ν S.val) :
    ∃ C : ℝ, ∀ v : AdelicGroupPoints F (fam.U L'), ∃ κ : ℝ, κ ≤ C ∧
      ∀ lam : ComplexCharacterParameter F (fam.P L),
        ‖(hK L).heightPower lam ((innerAdelicPoint F G n)⁻¹ *
            map F (fam.U L') G (fam.iU L' ≫ fam.p L') v)‖ =
          Real.exp (κ * ((fam.rootPresentation L).rootFunctional
            (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 (fam.f L ≫ a) lam).re) := by
  classical
  have := fam.mono_p_left S
  have hLS : L ≤ S := by
    change L.val ⊆ S.val
    rw [hS]
    exact Set.subset_insert _ _
  have hle := (fam.le_iff_range_le L S).mp hLS
  have hle' := (fam.le_iff_range_le L' S).mp hL'S
  set e := SubgroupFunctor.rangeFactor (fam.p L) (fam.p S) hle
  have he : e ≫ fam.p S = fam.p L := SubgroupFunctor.rangeFactor_comp _ _ hle
  set e' := SubgroupFunctor.rangeFactor (fam.p L') (fam.p S) hle'
  have he' : e' ≫ fam.p S = fam.p L' := SubgroupFunctor.rangeFactor_comp _ _ hle'
  obtain ⟨z, hz⟩ := (fam.mem_standardLeviPoints_iff S n).mp hn
  set ρ := (fam.rootPresentation L).realRootFunctional
    (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
    fam.maximalSplit.isSplitSubtorus.1 (fam.f L ≫ a)
  -- the height for `P_S` vanishes on `n⁻¹ U_{L'}(𝔸)`
  have hS0 : ∀ v : AdelicGroupPoints F (fam.U L'), (hK S).height ((innerAdelicPoint F G n)⁻¹ *
      map F (fam.U L') G (fam.iU L' ≫ fam.p L') v) = 0 := by
    intro v
    rw [← hz, innerAdelicPoint_comp, ← map_inv, ← map_inv, map_comp_apply_of_hom (fam.l S),
      (hK S).height_map_mul, characterLog_map, characterLog_rational, map_zero, zero_add, ← he',
      ← Category.assoc, map_comp_apply_of_hom, (hK S).height_map, characterLog_map,
      characterLog_eq_zero_of_isUnipotent (fam.isUnipotentRadical L').1.isUnipotent, map_zero]
  -- hence the real height form of `P_L` is a multiple of the root form of `a ∘ f_L`
  have hform : ∀ v : AdelicGroupPoints F (fam.U L'), ∃ κ : ℝ,
      ∀ lam : ComplexCharacterParameter F (fam.P L),
        ‖(hK L).heightPower lam ((innerAdelicPoint F G n)⁻¹ *
            map F (fam.U L') G (fam.iU L' ≫ fam.p L') v)‖ =
          Real.exp (κ * ((fam.rootPresentation L).rootFunctional
            (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 (fam.f L ≫ a) lam).re) := by
    intro v
    set x := (innerAdelicPoint F G n)⁻¹ * map F (fam.U L') G (fam.iU L' ≫ fam.p L') v
    obtain ⟨κ, hκ⟩ := exists_eq_mul_of_forall_eq_zero ρ
      ((realParameterPairing F (fam.P L)).flip ((hK L).height x)) (fun t₀ ht₀ => by
        obtain ⟨y, rfl⟩ := fam.exists_restrictReal_of_realRootFunctional_eq_zero ha hS e he ht₀
        rw [LinearMap.flip_apply, realParameterPairing_rationalCharacterRestrictReal,
          ← (hK S).height_eq_realCharacterDualMap_of_comp_eq e he (hK L), hS0, map_zero])
    refine ⟨κ, fun lam => ?_⟩
    rw [(hK L).norm_heightPower, fam.re_rootFunctional]
    exact congrArg Real.exp (hκ _)
  -- a uniform bound at one regular parameter bounds `κ` from above
  obtain ⟨Nσ, j, σ, hstab⟩ := Chevalley.exists_line_stabilizer F G (fam.P L) (fam.p L)
    (fam.isCompatible L).parabolic.isClosedSubgroup
  obtain ⟨R₀, hR₀⟩ := (hK L).exists_norm_heightPower_rational_le_projectiveHeight
    (fam.rootPresentation L) (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
    fam.maximalSplit.isSplitSubtorus.1 fam.connectedReductive σ j hstab 0 le_rfl
  obtain ⟨lam₁, hlam₁⟩ := (fam.rootPresentation L).exists_regularParameter
    (fam.isCompatible L).splitComponent.isCentralSplitTorus.1.1
    fam.maximalSplit.isSplitSubtorus.1 (max R₀ 0)
  obtain ⟨k, ⟨coords⟩⟩ := exists_complexParameterEquiv fam.connectedReductive
    (fam.isCompatible L).parabolic
  obtain ⟨B, hB, hBound⟩ := hR₀ k coords.toLinearMap {coords.symm lam₁} isCompact_singleton
    (fun s hs => by
      rw [Set.mem_singleton_iff.mp hs, LinearEquiv.coe_coe, coords.apply_symm_apply]
      exact fun α hα => (le_max_left _ _).trans_lt (hlam₁ α hα))
  obtain ⟨Ω, hΩ, hcov⟩ := AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range F
    (fam.iU L' ≫ fam.p L') (fam.isUnipotentRadical L').1.smooth
    (fam.isUnipotentRadical L').1.connectedSpace (fam.isUnipotentRadical L').1.isUnipotent
  obtain ⟨E, hE, hMult⟩ := (hK L).exists_norm_heightPower_mul_le
    (hΩ.image continuous_subtype_val) coords.toLinearMap (isCompact_singleton (x := coords.symm lam₁))
  set ρ₁ := ρ (parameterRealPart F (fam.P L) lam₁)
  have hρ₁ : 0 < ρ₁ :=
    (le_max_right R₀ 0).trans_lt (hlam₁ _ (fam.restrict_simple_mem_unipotentRoots ha haL))
  refine ⟨Real.log (E * B) / ρ₁, fun v => ?_⟩
  obtain ⟨κ, hκ⟩ := hform v
  refine ⟨κ, ?_, hκ⟩
  -- the bound at `λ₁`
  let y := AdelicSubgroupPoints.adelicRangeMap F (fam.iU L' ≫ fam.p L') v
  obtain ⟨δ, ⟨w, hw⟩, hδy⟩ := hcov y
  let g₀ := (G.constantPoint n ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F F))))⁻¹ *
    (w⁻¹).val
  have hx : (innerAdelicPoint F G n)⁻¹ * map F (fam.U L') G (fam.iU L' ≫ fam.p L') v =
      rational F G g₀ * ((δ * y : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (fam.iU L' ≫ fam.p L'))) : AdelicGroupPoints F G) := by
    have hwδ : rational F G (w⁻¹).val = ((δ⁻¹ : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (fam.iU L' ≫ fam.p L'))) : AdelicGroupPoints F G) := by
      rw [← hw, ← map_inv]
      rfl
    rw [map_mul, innerAdelicPoint_eq_rational, map_inv, mul_assoc, hwδ]
    congr 1
    change _ = ((δ⁻¹ * (δ * y) : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range (fam.iU L' ≫ fam.p L'))) : AdelicGroupPoints F G)
    rw [inv_mul_cancel_left]
    rfl
  have h₁ := hMult (rational F G g₀) _ ⟨δ * y, hδy, rfl⟩ (coords.symm lam₁) (Set.mem_singleton _)
  have h₂ := hBound g₀ (coords.symm lam₁) (Set.mem_singleton _)
  simp only [LinearEquiv.coe_coe, coords.apply_symm_apply, neg_zero, Real.rpow_zero,
    mul_one] at h₁ h₂
  have hbd := (hx ▸ h₁).trans (mul_le_mul_of_nonneg_left h₂ hE.le)
  rw [hκ lam₁, fam.re_rootFunctional] at hbd
  rw [le_div_iff₀ hρ₁]
  calc κ * ρ₁ = Real.log (Real.exp (κ * ρ₁)) := (Real.log_exp _).symm
    _ ≤ Real.log (E * B) := Real.log_le_log (Real.exp_pos _) hbd

/-- **Transport of a simple root form to an inverted root form.** In the setting of
`exists_invertedRoot_weylParameter`, the character `β = χ ∘ f_I` of `A_I`, with
`χ = ([W] u)⁻¹ α`, is a root in `U_I` inverted by `n`, and the root form of `α ∘ f_K` composed
with the Weyl parameter map of `(W, C)` is the root form of `β`. -/
theorem exists_invertedRoot_rootFunctional_weylParameter_eq {I K : StandardIndex F G fam.i fam.ν}
    (n : normalizerPoints fam.i)
    {W : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} (hW : W ∈ normalizerPoints fam.i)
    {C : fam.M K ⟶ fam.M I}
    (hC : IsWeylConjugation (fam.p I) (fam.l I) (fam.p K) (fam.l K) W C)
    {π : fam.P K ⟶ fam.M K} (hπ : fam.l K ≫ π = 𝟙 (fam.M K))
    (hmaps : ∀ β ∈ I.val, relativeWeylLatticeAction fam.i (QuotientGroup.mk ⟨W, hW⟩) β ∈ K.val)
    {α : characterLattice fam.T} (hα : α ∈ simpleRelativeRoots fam.i fam.ν) (hαK : α ∉ K.val)
    {u : relativeWeylGroup fam.i} (hu : u ∈ relativeWeylRestrictionStabilizer fam.i (fam.f I))
    (hpos : schemeWeylCharacterAction fam.i (QuotientGroup.mk ⟨W, hW⟩ * u)⁻¹ α ∈
      positiveRelativeRoots fam.i fam.ν)
    (hinv : schemeWeylCharacterAction fam.i
        ((QuotientGroup.mk n : relativeWeylGroup fam.i) * (QuotientGroup.mk ⟨W, hW⟩ * u)⁻¹) α ∉
      positiveRelativeRoots fam.i fam.ν) :
    ∃ β ∈ fam.invertedRoots I n,
      ∀ ν : ComplexCharacterParameter F (fam.P I),
        (fam.rootPresentation K).rootFunctional
            (fam.isCompatible K).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 (fam.f K ≫ α)
            (weylParameter (fam.l I) C π ν) =
          (fam.rootPresentation I).rootFunctional
            (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
            fam.maximalSplit.isSplitSubtorus.1 β ν := by
  set w : relativeWeylGroup fam.i := QuotientGroup.mk ⟨W, hW⟩
  set g := relativeWeylLatticeAction fam.i w⁻¹ α
  set χ := schemeWeylCharacterAction fam.i (w * u)⁻¹ α
  -- `χ = u⁻¹ g` has the restriction of `g` to the split component of `M_I`.
  have hres : (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ χ) = (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ g) := by
    have e : χ = relativeWeylLatticeAction fam.i u⁻¹ g := by
      change relativeWeylLatticeAction fam.i (w * u)⁻¹ α = _
      rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]
    rw [e]
    exact (Subgroup.inv_mem _ hu) ((1 : ℝ) ⊗ₜ[ℤ] g)
  have hfun := fam.rootFunctional_eq_of_one_tmul_eq I hres
  -- `g` does not restrict to zero on the split component of `M_I`.
  have hg0 : (1 : ℝ) ⊗ₜ[ℤ] (fam.f I ≫ g) ≠ 0 := by
    intro h0
    have hmem : (1 : ℝ) ⊗ₜ[ℤ] g ∈
        Submodule.span ℝ ((fun χ : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] χ) '' I.val) := by
      rw [← fam.ker_restrictReal_splitComponent I, LinearMap.mem_ker]
      exact h0
    have h1 : (relativeWeylRealCharacterAction fam.i w).toLinearMap ((1 : ℝ) ⊗ₜ[ℤ] g) =
        (1 : ℝ) ⊗ₜ[ℤ] α := by
      change relativeWeylRealCharacterAction fam.i w ((1 : ℝ) ⊗ₜ[ℤ] g) = _
      rw [relativeWeylRealCharacterAction_tmul]
      congr 1
      change relativeWeylLatticeAction fam.i w (relativeWeylLatticeAction fam.i w⁻¹ α) = α
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have hmem' := Submodule.mem_map_of_mem
      (f := (relativeWeylRealCharacterAction fam.i w).toLinearMap) hmem
    rw [Submodule.map_span, h1] at hmem'
    apply fam.one_tmul_notMem_span hα hαK
    refine Submodule.span_mono ?_ hmem'
    rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
    exact ⟨_, hmaps χ hχ, (relativeWeylRealCharacterAction_tmul fam.i w 1 χ).symm⟩
  have hne : fam.f I ≫ χ ≠ 0 := by
    intro h0
    apply hg0
    rw [← hres, h0, TensorProduct.tmul_zero]
  have hinv' : schemeWeylCharacterAction fam.i (QuotientGroup.mk n) χ ∉
      positiveRelativeRoots fam.i fam.ν := by
    change schemeWeylCharacterAction fam.i (QuotientGroup.mk n)
      (schemeWeylCharacterAction fam.i (w * u)⁻¹ α) ∉ _
    rw [← LinearEquiv.mul_apply, ← map_mul]
    exact hinv
  refine ⟨fam.f I ≫ χ, ⟨⟨hne, χ, hpos, rfl⟩, χ, hpos, rfl, hinv'⟩, fun ν => ?_⟩
  rw [fam.rootFunctional_weylParameter hW hC hπ α ν, hfun]

set_option maxHeartbeats 1000000 in
/-- **Height powers at `n⁻¹ v` along an elementary chain.** Let `(n, c)` be an element of
`W(P_I, P_I')` given by a rational point `n` normalizing the maximal split torus. There are
finitely many roots `β s` of `A_I` in `U_I` inverted by `n` and bounds `C s` such that, for every
`v ∈ U_{I'}(𝔸)`, the absolute value of the height power `m_{P_I}(n⁻¹ v)^λ` is
`exp (∑ s, κ s · B(Re λ, β s))` for coefficients `κ s ≤ C s` independent of `λ`, where `B` is the
real root form `realRootFunctional`. -/
theorem exists_norm_heightPower_inv_eq_exp_sum {K : Subgroup (AdelicGroupPoints F G)}
    (hK : ∀ J, IsIwasawaCompact (fam.p J) K) {I I' : StandardIndex F G fam.i fam.ν}
    (n : normalizerPoints fam.i) {c : fam.M I' ⟶ fam.M I}
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p I') (fam.l I') n.val c) :
    ∃ (k : ℕ) (β : Fin k → characterLattice (fam.A I)) (Cb : Fin k → ℝ),
      (∀ s, β s ∈ fam.invertedRoots I n) ∧
      ∀ v : AdelicGroupPoints F (fam.U I'), ∃ κ : Fin k → ℝ, (∀ s, κ s ≤ Cb s) ∧
        ∀ lam : ComplexCharacterParameter F (fam.P I),
          ‖(hK I).heightPower lam ((innerAdelicPoint F G n.val)⁻¹ *
              map F (fam.U I') G (fam.iU I' ≫ fam.p I') v)‖ =
            Real.exp (∑ s, κ s * (fam.rootPresentation I).realRootFunctional
              (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 (β s) (parameterRealPart F (fam.P I) lam)) := by
  classical
  -- The Coxeter system of the relative Weyl group.
  obtain ⟨-, hfinB, CM, cs, h⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  have : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  have hWS : ∀ L : Finset (SimpleRoot fam.i fam.ν),
      standardSubgroup cs L = standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν L) :=
    h.2.2.2.2
  obtain ⟨IL, hIL⟩ := fam.exists_rootSet_eq I
  obtain ⟨IM, hIM⟩ := fam.exists_rootSet_eq I'
  have hc₀ : ∀ g, g ∈ standardSubgroup cs IM ↔
      (QuotientGroup.mk n : relativeWeylGroup fam.i)⁻¹ * g * QuotientGroup.mk n ∈
        standardSubgroup cs IL := by
    intro g
    rw [hWS, hWS, hIL, hIM]
    exact fam.mem_standardRelativeWeylGroup_iff_of_isWeylConjugation hw g
  -- The right `W_I`-minimal element `x` of the coset of `n`.
  obtain ⟨x, u, hu, hx₀, hxmin⟩ := exists_right_minimal_decomposition cs IL
    (QuotientGroup.mk n : relativeWeylGroup fam.i)
  have hcx : ∀ g, g ∈ standardSubgroup cs IM ↔ x⁻¹ * g * x ∈ standardSubgroup cs IL := by
    intro g
    rw [hc₀, hx₀]
    constructor
    · intro h'
      have h'' := (standardSubgroup cs IL).mul_mem ((standardSubgroup cs IL).mul_mem hu h')
        ((standardSubgroup cs IL).inv_mem hu)
      simpa [mul_assoc] using h''
    · intro h'
      have h'' := (standardSubgroup cs IL).mul_mem
        ((standardSubgroup cs IL).mul_mem ((standardSubgroup cs IL).inv_mem hu) h') hu
      simpa [mul_assoc] using h''
  have hu' : u ∈ standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν IL) := by
    rw [← hWS]
    exact hu
  have hustab : u ∈ relativeWeylRestrictionStabilizer fam.i (fam.f I) :=
    (fam.rootPresentation I).standardRelativeWeylGroup_le_restrictionStabilizer fam.coroots cs h
      (by change u ∈ standardRelativeWeylGroup fam.i fam.ν I.val; rw [← hIL]; exact hu')
  have hxu : cs.length (x * u) = cs.length x + cs.length u :=
    length_mul_of_right_minimal cs hxmin hu
  obtain ⟨m₀, hm₀, hm₀mk⟩ := (mem_standardRelativeWeylGroup_iff fam.i fam.ν).mp hu'
  let n' : normalizerPoints fam.i := n * m₀⁻¹
  have hn'mk : (QuotientGroup.mk n' : relativeWeylGroup fam.i) = x := by
    change QuotientGroup.mk (n * m₀⁻¹) = x
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hm₀mk, hx₀, mul_inv_cancel_right]
  -- The reduced chain of rank-one steps.
  obtain ⟨m, Ls, as, gs, xs, h0, hlast, hxs0, hxslast, hstep⟩ :=
    hasReducedRankOneChain_of_right_minimal cs (cs.length x) x IL IM rfl hxmin hcx
  let J : Fin m → StandardIndex F G fam.i fam.ν :=
    fun s => ⟨rootSet fam.i fam.ν (Ls s.succ), rootSet_subset fam.i fam.ν _⟩
  have hval : ∀ t : Fin (m + 1),
      ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t).val =
        rootSet fam.i fam.ν (Ls t) := by
    intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · rw [Fin.cons_zero, h0, hIL]
    · rw [Fin.cons_succ]
  -- Lifts of the steps to normalizer points in the Levis of `L_t ∪ {a_t}`.
  have hlift : ∀ t : Fin m, ∃ nt : normalizerPoints fam.i,
      nt.val ∈ standardLeviPoints fam.i fam.ν
          (rootSet fam.i fam.ν (insert (as t) (Ls t.castSucc))) ∧
        (QuotientGroup.mk nt : relativeWeylGroup fam.i) = gs t := by
    intro t
    have hg := (hstep t).1.2.2.1
    rw [hWS] at hg
    exact (mem_standardRelativeWeylGroup_iff fam.i fam.ν).mp hg
  choose ns hns hnsmk using hlift
  have himage : ∀ t : Fin m,
      weylAction fam.i (ns t) ''
          ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val =
        ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ).val := by
    intro t
    rw [hval, hval]
    obtain ⟨-, -, -, hpos, hinto, honto⟩ := (hstep t).1
    exact weylAction_image_rootSet_of_simple_bijection h hpos hinto honto (ns t) (hnsmk t)
  have hcst : ∀ t : Fin m, ∃ c' : fam.M ((Fin.cons I J : Fin (m + 1) → _) t.succ) ⟶
      fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc),
      IsWeylConjugation (fam.p _) (fam.l _) (fam.p _) (fam.l _) (ns t).val c' :=
    fun t => fam.exists_isWeylConjugation_of_image (ns t) (himage t)
  choose cst hcst using hcst
  -- Retractions of the Levi decompositions.
  have hret : ∀ Jx : StandardIndex F G fam.i fam.ν, ∃ πx : fam.P Jx ⟶ fam.M Jx,
      fam.l Jx ≫ πx = 𝟙 _ := by
    intro Jx
    have : IsIso (subgroupMultiplication (fam.l Jx) (fam.iU Jx)) :=
      Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation Jx)
        fam.connectedReductive (fam.isUnipotentRadical Jx)
    exact ⟨leviRetraction (fam.l Jx) (fam.iU Jx) (fam.isUnipotentRadical Jx).1.isNormal,
      levi_comp_leviRetraction _ _ _⟩
  choose πr hπr using hret
  -- Partial composites.
  let Wn : Fin (m + 1) → normalizerPoints fam.i := Fin.induction 1 (fun t Wt => ns t * Wt)
  have hWnsucc : ∀ t : Fin m, Wn t.succ = ns t * Wn t.castSucc := fun t => rfl
  let C : ∀ t : Fin (m + 1),
      fam.M ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ⟶ fam.M I :=
    Fin.induction (𝟙 (fam.M I)) (fun t Ct => cst t ≫ Ct)
  have hWC : ∀ t : Fin (m + 1), IsWeylConjugation (fam.p I) (fam.l I)
      (fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
      (fam.l ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t))
      (Wn t).val (C t) := by
    intro t
    induction t using Fin.induction with
    | zero => exact isWeylConjugation_one_id
    | succ t ih => exact ih.comp (hcst t)
  have hmaps : ∀ t : Fin (m + 1), ∀ β ∈ I.val, weylAction fam.i (Wn t) β ∈
      ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t).val := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro β hβ
      change weylAction fam.i 1 β ∈ I.val
      rw [map_one]
      exact hβ
    | succ t ih =>
      intro β hβ
      rw [hWnsucc, map_mul, LinearEquiv.mul_apply, ← himage t]
      exact Set.mem_image_of_mem _ (ih β hβ)
  have hWnmk : ∀ t : Fin (m + 1), (QuotientGroup.mk (Wn t) : relativeWeylGroup fam.i) = xs t := by
    intro t
    induction t using Fin.induction with
    | zero => exact hxs0.symm
    | succ t ih => rw [hWnsucc, QuotientGroup.mk_mul, ih, hnsmk, (hstep t).2.1]
  -- The composite differs from `n` by a rational point of `M_I`.
  have hlastI : (Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) (Fin.last m) = I' :=
    Subtype.ext (by rw [hval, hlast, hIM])
  have hcent : (n'⁻¹ * Wn (Fin.last m)).val ∈ centralizerPoints fam.i := by
    have he : (QuotientGroup.mk n' : relativeWeylGroup fam.i) =
        QuotientGroup.mk (Wn (Fin.last m)) := by
      rw [hn'mk, hWnmk, hxslast]
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp he)
  have hy : n.val⁻¹ * (Wn (Fin.last m)).val ∈ standardLeviPoints fam.i fam.ν I.val := by
    have e : n.val⁻¹ * (Wn (Fin.last m)).val =
        (m₀.val)⁻¹ * (n'⁻¹ * Wn (Fin.last m)).val := by
      change n.val⁻¹ * (Wn (Fin.last m)).val =
        (m₀.val)⁻¹ * ((n.val * (m₀.val)⁻¹)⁻¹ * (Wn (Fin.last m)).val)
      group
    have h2 : m₀.val ∈ standardLeviPoints fam.i fam.ν I.val := hIL ▸ hm₀
    have h3 : (n'⁻¹ * Wn (Fin.last m)).val ∈ standardLeviPoints fam.i fam.ν I.val :=
      hIL ▸ centralizerPoints_le_levi fam.i fam.ν IL hcent
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h2) h3
  obtain ⟨z, hz⟩ := (fam.mem_standardLeviPoints_iff I _).mp hy
  have hWz : (Wn (Fin.last m)).val = n.val * (z ≫ (fam.l I ≫ fam.p I).hom.hom) := by
    rw [hz, mul_inv_cancel_left]
  -- The height formula along the chain, by induction on the partial composites.
  have hgood : ∀ t : Fin (m + 1), ∃ (k : ℕ) (β : Fin k → characterLattice (fam.A I))
      (Cb : Fin k → ℝ), (∀ s, β s ∈ fam.invertedRoots I n) ∧
      ∀ v : AdelicGroupPoints F
          (fam.U ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)),
        ∃ κ : Fin k → ℝ, (∀ s, κ s ≤ Cb s) ∧
        ∀ lam : ComplexCharacterParameter F (fam.P I),
          ‖(hK I).heightPower lam ((innerAdelicPoint F G (Wn t).val)⁻¹ *
              map F _ G (fam.iU ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t) ≫
                fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t)) v)‖ =
            Real.exp (∑ s, κ s * (fam.rootPresentation I).realRootFunctional
              (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
              fam.maximalSplit.isSplitSubtorus.1 (β s) (parameterRealPart F (fam.P I) lam)) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun v => ⟨Fin.elim0, fun s => s.elim0,
        fun lam => ?_⟩⟩
      have h1 : ∀ v' : AdelicGroupPoints F (fam.U I), ‖(hK I).heightPower lam
          ((innerAdelicPoint F G (1 : Point))⁻¹ * map F (fam.U I) G (fam.iU I ≫ fam.p I) v')‖ =
            1 := by
        intro v'
        rw [innerAdelicPoint, G.constantPoint_one, inv_one, one_mul, IsIwasawaCompact.heightPower,
          map_comp_apply_of_hom, (hK I).height_map, characterLog_map,
          characterLog_eq_zero_of_isUnipotent (fam.isUnipotentRadical I).1.isUnipotent, map_zero,
          map_zero, Complex.exp_zero, norm_one]
      rw [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero]
      exact h1 v
    | succ t ih =>
      obtain ⟨k, β, Cb, hβ, hgd⟩ := ih
      have ha := (as t).property
      have haK : (as t).val ∉
          ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val := by
        rw [hval]
        exact fun hmem => (hstep t).1.1 ((val_mem_rootSet fam.i fam.ν _ _).mp hmem)
      let S : StandardIndex F G fam.i fam.ν :=
        ⟨rootSet fam.i fam.ν (insert (as t) (Ls t.castSucc)), rootSet_subset fam.i fam.ν _⟩
      have hS : S.val = insert (as t).val
          ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.castSucc).val := by
        rw [hval]
        exact rootSet_insert _ _
      have hL'S : ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν) t.succ).val ⊆
          S.val := by
        rw [hval]
        exact (rootSet_subset_iff fam.i fam.ν _ _).mpr (hstep t).1.2.1
      obtain ⟨C', hC'⟩ := fam.exists_norm_heightPower_step_eq hK ha haK hS hL'S (hns t)
      -- The step root pulls back to a root inverted by `n`.
      have hmk : (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ :
          relativeWeylGroup fam.i) = xs t.castSucc := hWnmk t.castSucc
      have hlt := length_lt_simple_mul_mul_of_reducedSteps cs hstep hxu t
      have hpos : schemeWeylCharacterAction fam.i
          (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ * u)⁻¹ (as t).val ∈
            positiveRelativeRoots fam.i fam.ν := by
        rw [hmk]
        apply (h.2.2.1 _ _).mp
        rw [cs.length_inv, show (xs t.castSucc * u)⁻¹ * cs.simple (as t) =
          (cs.simple (as t) * (xs t.castSucc * u))⁻¹ by
            simp only [mul_inv_rev, cs.inv_simple, mul_assoc],
          cs.length_inv]
        exact hlt
      have hinv : schemeWeylCharacterAction fam.i
          ((QuotientGroup.mk n : relativeWeylGroup fam.i) *
            (QuotientGroup.mk ⟨(Wn t.castSucc).val, (Wn t.castSucc).property⟩ * u)⁻¹) (as t).val ∉
            positiveRelativeRoots fam.i fam.ν := by
        rw [hmk, hx₀, show x * u * (xs t.castSucc * u)⁻¹ = x * (xs t.castSucc)⁻¹ by group]
        intro hp
        have h1 := (h.2.2.1 _ _).mpr hp
        have h2 := (hstep t).2.2.2
        omega
      obtain ⟨β', hβ', hβ'eq⟩ := fam.exists_invertedRoot_rootFunctional_weylParameter_eq n
        (Wn t.castSucc).property (hWC t.castSucc) (hπr _) (hmaps t.castSucc) ha haK hustab hpos
        hinv
      refine ⟨k + 1, Fin.cons β' β, Fin.cons C' Cb, Fin.cases hβ' hβ, fun v => ?_⟩
      obtain ⟨κ', hκ'C, hκ'⟩ := hC' v
      obtain ⟨w₀, hw₀⟩ := fam.exists_heightPower_inv_mul_eq (hWC t.castSucc) (hπr _) (hK I)
        (hK _) ((innerAdelicPoint F G (ns t).val)⁻¹ *
          map F _ G (fam.iU ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν)
            t.succ) ≫ fam.p ((Fin.cons I J : Fin (m + 1) → StandardIndex F G fam.i fam.ν)
            t.succ)) v)
      obtain ⟨κ, hκC, hκ⟩ := hgd w₀
      refine ⟨Fin.cons κ' κ, Fin.cases hκ'C hκC, fun lam => ?_⟩
      have hW : (innerAdelicPoint F G (Wn t.succ).val)⁻¹ =
          (innerAdelicPoint F G (Wn t.castSucc).val)⁻¹ *
            (innerAdelicPoint F G (ns t).val)⁻¹ := by
        rw [hWnsucc, Subgroup.coe_mul, innerAdelicPoint, G.constantPoint_mul, mul_inv_rev]
      rw [hW, mul_assoc, hw₀ lam, norm_mul, hκ lam, hκ' _, hβ'eq, fam.re_rootFunctional,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, ← Real.exp_add]
      simp only [Fin.cons_succ]
  -- The end of the chain.
  obtain ⟨k, β, Cb, hβ, hgd⟩ := hgood (Fin.last m)
  rw [hlastI] at hgd
  refine ⟨k, β, Cb, hβ, fun v => ?_⟩
  obtain ⟨κ, hκC, hκ⟩ := hgd v
  refine ⟨κ, hκC, fun lam => ?_⟩
  rw [← hκ lam]
  have hn : (innerAdelicPoint F G n.val)⁻¹ = innerAdelicPoint F G (z ≫ (fam.l I ≫ fam.p I).hom.hom) *
      (innerAdelicPoint F G (Wn (Fin.last m)).val)⁻¹ := by
    rw [hWz]
    simp only [innerAdelicPoint, G.constantPoint_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [hn, mul_assoc]
  unfold IsIwasawaCompact.heightPower
  rw [innerAdelicPoint_comp, map_comp_apply_of_hom (fam.l I), (hK I).height_map_mul,
    characterLog_map, characterLog_rational, map_zero, zero_add]

end StandardParabolicFamily

end Langlands.Global
