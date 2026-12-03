import Langlands.Shimura.PEL.HarrisTaylorCMCentralTwistProof
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Noetherian.Basic

/-! # Restoring relative cohomology along the Harris split central line -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

section Pullback

variable {K K' L L' U U' : Type*} [Group K] [Group K']
  [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  {P : HarishChandraPair K L} {Q : HarishChandraPair K' L'}
  {ρ : Representation ℂ K U} {π : L →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ρ' : Representation ℂ K' U'} {π' : L' →ₗ⁅ℂ⁆ Module.End ℂ U'}

/-- Precomposition along maps of the pair data and postcomposition on coefficients. -/
private structure RelativePullback (P : HarishChandraPair K L) (Q : HarishChandraPair K' L')
    (ρ : Representation ℂ K U) (π : L →ₗ⁅ℂ⁆ Module.End ℂ U)
    (ρ' : Representation ℂ K' U') (π' : L' →ₗ⁅ℂ⁆ Module.End ℂ U') where
  compact : K' →* K
  lie : L' →ₗ⁅ℂ⁆ L
  coeff : U →ₗ[ℂ] U'
  mem_compactLie : ∀ x ∈ Q.kAlgebra, lie x ∈ P.kAlgebra
  ad_eq : ∀ k x, lie (Q.ad k x) = P.ad (compact k) (lie x)
  compact_eq : ∀ k u, ρ' k (coeff u) = coeff (ρ (compact k) u)
  lie_eq : ∀ x u, π' x (coeff u) = coeff (π (lie x) u)

namespace RelativePullback

variable (f : RelativePullback P Q ρ π ρ' π') {q : ℕ}

private def alternating (z : L [⋀^Fin q]→ₗ[ℂ] U) : L' [⋀^Fin q]→ₗ[ℂ] U' :=
  f.coeff.compAlternatingMap (z.compLinearMap f.lie.toLinearMap)

private theorem cochains {z : L [⋀^Fin q]→ₗ[ℂ] U} (hz : z ∈ P.cochains ρ π q) :
    f.alternating z ∈ Q.cochains ρ' π' q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    change f.coeff (z (f.lie ∘ x)) = 0
    rw [hz.1.1 _ i (f.mem_compactLie _ hi), map_zero]
  · intro y hy x
    change π' y (f.coeff (z (f.lie ∘ x))) =
      ∑ i, f.coeff (z (f.lie ∘ Function.update x i ⁅y, x i⁆))
    rw [f.lie_eq, hz.1.2 _ (f.mem_compactLie _ hy), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_update, LieHom.map_lie]
    rfl
  · intro k x
    change f.coeff (z (fun i => f.lie (Q.ad k (x i)))) = ρ' k (f.coeff (z (f.lie ∘ x)))
    simp only [f.ad_eq, f.compact_eq]
    exact congrArg f.coeff (hz.2 (f.compact k) (f.lie ∘ x))

private theorem differential (z : L [⋀^Fin q]→ₗ[ℂ] U) (x : Fin (q + 1) → L') :
    chevalleyEilenbergDifferential π' q (f.alternating z) x =
      f.coeff (chevalleyEilenbergDifferential π q z (f.lie ∘ x)) := by
  simp only [chevalleyEilenbergDifferential_apply, alternating, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap, map_add, map_sum, map_zsmul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [f.lie_eq]
    rfl
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    change ((-1 : ℤ) ^ (j : ℕ)) • f.coeff
      (z (f.lie ∘ Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆)) = _
    rw [Function.comp_update, LieHom.map_lie]
    rfl

private def cocyclesMap (q : ℕ) : P.cocycles ρ π q →ₗ[ℂ] Q.cocycles ρ' π' q where
  toFun z := ⟨f.alternating z.val, f.cochains z.2.1, by
    change chevalleyEilenbergDifferential π' q (f.alternating z.val) = 0
    funext x
    rw [f.differential, LinearMap.mem_ker.mp z.2.2]
    exact f.coeff.map_zero⟩
  map_add' z w := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change f.coeff (z.val (f.lie ∘ x) + w.val (f.lie ∘ x)) = _
    exact f.coeff.map_add _ _
  map_smul' c z := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change f.coeff (c • z.val (f.lie ∘ x)) = _
    exact f.coeff.map_smul c _

private theorem mem_coboundaries {z : P.cocycles ρ π q} (hz : z ∈ P.coboundaries ρ π q) :
    f.cocyclesMap q z ∈ Q.coboundaries ρ' π' q := by
  cases q with
  | zero =>
    change z ∈ (⊥ : Submodule ℂ (P.cocycles ρ π 0)) at hz
    rw [Submodule.mem_bot] at hz
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨w, hw, hdiff⟩ := hz
    refine ⟨f.alternating w, f.cochains hw, ?_⟩
    funext x
    change chevalleyEilenbergDifferential π' q (f.alternating w) x =
      f.coeff (z.val (f.lie ∘ x))
    rw [f.differential, congrFun hdiff (f.lie ∘ x)]

private def cohomologyMap (q : ℕ) : P.cohomology ρ π q →ₗ[ℂ] Q.cohomology ρ' π' q :=
  (P.coboundaries ρ π q).mapQ (Q.coboundaries ρ' π' q) (f.cocyclesMap q)
    (fun _ hz => f.mem_coboundaries hz)

private theorem cocyclesMap_apply (z : P.cocycles ρ π q) (x : Fin q → L') :
    (f.cocyclesMap q z : L' [⋀^Fin q]→ₗ[ℂ] U') x =
      f.coeff ((z : L [⋀^Fin q]→ₗ[ℂ] U) (f.lie ∘ x)) :=
  rfl

private theorem cohomologyMap_mk (z : P.cocycles ρ π q) :
    f.cohomologyMap q (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.cocyclesMap q z) :=
  rfl

end RelativePullback

private theorem alternating_sum_apply {ι : Type*} {q : ℕ} (s : Finset ι)
    (g : ι → L [⋀^Fin q]→ₗ[ℂ] U) (x : Fin q → L) : (∑ m ∈ s, g m) x = ∑ m ∈ s, g m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

end Pullback

section WeightProjection

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ (HarrisRealGroup n I d) W}
  {ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (h : HasHarrisCentralWeightDecomposition τ ξ)

local notation "Wgt" => harrisSplitCentralWeightSpace τ

private def weightProjection (m : ℤ) : W →ₗ[ℂ] W :=
  (Wgt m).subtype.comp ((DirectSum.component ℂ ℤ (fun j => Wgt j) m).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Wgt) h.1).symm.toLinearMap)

private theorem weightProjection_mem (m : ℤ) (w : W) : weightProjection h m w ∈ Wgt m :=
  ((LinearEquiv.ofBijective (DirectSum.coeLinearMap Wgt) h.1).symm w m).property

private theorem weightProjection_of_mem (m j : ℤ) {w : W} (hw : w ∈ Wgt j) :
    weightProjection h m w = if m = j then w else 0 := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap Wgt) h.1).symm w m : Wgt m) : W) = _
  split_ifs with hm
  · subst m
    rw [h.1.ofBijective_coeLinearMap_of_mem hw]
  · rw [h.1.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hm) hw, Submodule.coe_zero]

private theorem weightProjection_comm (m : ℤ) (a : W →ₗ[ℂ] W)
    (ha : ∀ j w, w ∈ Wgt j → a w ∈ Wgt j) (w : W) :
    a (weightProjection h m w) = weightProjection h m (a w) := by
  have hw : w ∈ ⨆ j, Wgt j := by rw [h.1.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction Wgt
    (motive := fun v => a (weightProjection h m v) = weightProjection h m (a v)) hw ?_ ?_ ?_
  · intro j v hv
    rw [weightProjection_of_mem h m j hv, weightProjection_of_mem h m j (ha j v hv)]
    split_ifs <;> simp only [map_zero]
  · simp
  · intro v u hv hu
    simp only [map_add, hv, hu]

private theorem sum_weightProjection [Module.Finite ℂ W] :
    ∃ s : Finset ℤ, ∀ w : W, ∑ m ∈ s, weightProjection h m w = w := by
  classical
  have hfin := Submodule.finite_ne_bot_of_iSupIndep h.1.submodule_iSupIndep
  let s := hfin.toFinset
  refine ⟨s, fun w => ?_⟩
  have hw : w ∈ ⨆ j, Wgt j := by rw [h.1.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction Wgt (motive := fun v => ∑ m ∈ s, weightProjection h m v = v)
    hw ?_ ?_ ?_
  · intro j v hv
    rw [Finset.sum_eq_single j]
    · rw [weightProjection_of_mem h j j hv, ite_eq_left rfl]
    · intro m _ hm
      rw [weightProjection_of_mem h m j hv, ite_eq_right hm]
    · intro hj
      have hb : Wgt j = ⊥ := by
        by_contra hn
        exact hj (hfin.mem_toFinset.mpr hn)
      rw [hb, Submodule.mem_bot] at hv
      rw [hv, map_zero]
  · simp
  · intro v u hv hu
    simp only [map_add, Finset.sum_add_distrib, hv, hu]

end WeightProjection

section HarrisCohomology

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (hn : 0 < n)
  (πK : Representation ℂ (harrisUnitaryCompact n I d) V)
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (τ : Representation ℂ (HarrisRealGroup n I d) W)
  (ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)

local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤" => HarrisLieAlgebra n I
local notation "P" => harrisPair n I d
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "j" => AlgebraInvolution.unitaryInclusion (harrisArchimedeanInvolution n I d)
local notation "ιK" => harrisUnitaryCompactInclusion n I d
local notation "ιL" => harrisUnitaryLieInclusion n I
local notation "pK" => harrisKInfinityUnitaryProjection n I d hn
local notation "pL" => harrisUnitaryLieProjection n I
local notation "Z" => harrisSplitCentralLieGenerator n I
local notation "ρc" =>
  Representation.tprod πK (MonoidHom.comp τ (MonoidHom.comp j (Subgroup.subtype Kc)))
local notation "πc" => lieTensorRepresentation π (LieHom.comp ξ ιL)
local notation "ρ∞[" m "]" =>
  Representation.tprod (harrisCentralTwistCompact hn m πK) (MonoidHom.comp τ (Subgroup.subtype K∞))
local notation "π∞[" m "]" => lieTensorRepresentation (harrisCentralTwistLie m π) ξ

variable (h : HasHarrisCentralWeightDecomposition τ ξ)

private theorem tensor_weight_projection_compact (m : ℤ) (k : K∞) :
    (ρ∞[m] k).comp ((weightProjection h m).lTensor V) =
      ((weightProjection h m).lTensor V).comp (ρc (pK k)) := by
  apply TensorProduct.ext'
  intro v w
  let r := harrisAbsMultiplierRoot n I d k.val
  let u := pK k
  let e := weightProjection h m
  have hr : 0 < (r : ℝ) := Real.sqrt_pos.mpr (abs_pos.mpr (Units.ne_zero _))
  have he : τ k.val (e w) = ((r : ℝ) : ℂ) ^ m • e (τ (j u.val) w) := by
    rw [← harrisKInfinity_scalar_mul_projection hn k, map_mul, Module.End.mul_apply]
    change τ (harrisSplitCentralScalar n I d r) (τ (j u.val) (e w)) = _
    rw [weightProjection_comm h m (τ (j u.val))
      (fun a z hz => harrisSplitCentralWeightSpace_invariant τ a (j u.val) z hz)]
    exact (weightProjection_mem h m (τ (j u.val) w)) r hr
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    LinearMap.lTensor_tmul, harrisCentralTwistCompact_apply]
  change ((((r : ℝ) ^ (-m) : ℝ) : ℂ) • πK u v) ⊗ₜ[ℂ] τ k.val (e w) =
    πK u v ⊗ₜ[ℂ] e (τ (j u.val) w)
  have hnz : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Units.ne_zero r
  rw [he, TensorProduct.smul_tmul_smul, Complex.ofReal_zpow, ← zpow_add₀ hnz,
    neg_add_cancel, zpow_zero, one_smul]

private theorem tensor_weight_projection_lie (m : ℤ) (x : 𝔤) :
    (π∞[m] x).comp ((weightProjection h m).lTensor V) =
      ((weightProjection h m).lTensor V).comp (πc (pL x)) := by
  apply TensorProduct.ext'
  intro v w
  let e := weightProjection h m
  let c := x.factor / 2
  have he : ξ x (e w) = e (ξ (ιL (pL x)) w) + (c * (m : ℂ)) • e w := by
    conv_lhs => rw [← harrisUnitaryLieInclusion_add_scalar x]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [weightProjection_comm h m (ξ (ιL (pL x))) (fun a z hz => h.2.1 a _ z hz),
      h.2.2 m _ (weightProjection_mem h m w), smul_smul]
  simp only [LinearMap.comp_apply, lieTensorRepresentation_tmul, LinearMap.lTensor_tmul,
    harrisCentralTwistLie_apply, map_add]
  change (π (pL x) v + (-(m : ℂ) * c) • v) ⊗ₜ[ℂ] e w + v ⊗ₜ[ℂ] ξ x (e w) =
    π (pL x) v ⊗ₜ[ℂ] e w + v ⊗ₜ[ℂ] e (ξ (ιL (pL x)) w)
  rw [he, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  have hc : (-(m : ℂ) * c) • (v ⊗ₜ[ℂ] e w) + (c * (m : ℂ)) • (v ⊗ₜ[ℂ] e w) = 0 := by
    rw [← add_smul, show -(m : ℂ) * c + c * (m : ℂ) = 0 by ring, zero_smul]
  calc
    _ = (π (pL x) v ⊗ₜ[ℂ] e w + v ⊗ₜ[ℂ] e (ξ (ιL (pL x)) w)) +
        ((-(m : ℂ) * c) • (v ⊗ₜ[ℂ] e w) + (c * (m : ℂ)) • (v ⊗ₜ[ℂ] e w)) := by abel
    _ = _ := by rw [hc, add_zero]

private def extendWeight (m : ℤ) : RelativePullback Pc P ρc πc ρ∞[m] π∞[m] where
  compact := pK
  lie := pL
  coeff := (weightProjection h m).lTensor V
  mem_compactLie := fun _ hx => harrisUnitaryLieProjection_mem_kAlgebra hx
  ad_eq := harrisUnitaryLieProjection_ad hn
  compact_eq := fun k => LinearMap.congr_fun
    (tensor_weight_projection_compact (hn := hn) (πK := πK) (τ := τ) (ξ := ξ) (h := h) m k)
  lie_eq := fun x => LinearMap.congr_fun
    (tensor_weight_projection_lie (π := π) (τ := τ) (ξ := ξ) (h := h) m x)

private def restrictWeight (m : ℤ) : RelativePullback P Pc ρ∞[m] π∞[m] ρc πc where
  compact := ιK
  lie := ιL
  coeff := LinearMap.id
  mem_compactLie := fun _ hx => hx
  ad_eq := fun k x => harrisUnitaryLieInclusion_ad n I d k.val x
  compact_eq k := by
    have he : ρc k = ρ∞[m] (ιK k) := by
      apply TensorProduct.ext'
      intro v w
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
        harrisCentralTwistCompact_inclusion]
      rfl
    simpa only [LinearMap.id_apply] using LinearMap.congr_fun he
  lie_eq x := by
    have he : πc x = π∞[m] (ιL x) := by
      apply TensorProduct.ext'
      intro v w
      simp only [lieTensorRepresentation_tmul, LieHom.comp_apply, harrisCentralTwistLie_inclusion]
    simpa only [LinearMap.id_apply] using LinearMap.congr_fun he

private theorem weight_sum_lTensor [Module.Finite ℂ W] {s : Finset ℤ}
    (hs : ∀ w : W, ∑ m ∈ s, weightProjection h m w = w) (u : V ⊗[ℂ] W) :
    ∑ m ∈ s, (weightProjection h m).lTensor V u = u := by
  have he : (∑ m ∈ s, (weightProjection h m).lTensor V) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    simp only [LinearMap.lTensor_tmul]
    rw [← TensorProduct.tmul_sum, hs]
  have hu := LinearMap.congr_fun he u
  rw [LinearMap.sum_apply, LinearMap.id_apply] at hu
  exact hu

private theorem restoration_sum [Module.Finite ℂ W] (i : ℕ) :
    ∃ s : Finset ℤ, ∀ c : (Pc).cohomology ρc πc i,
      ∑ m ∈ s, (restrictWeight hn πK π τ ξ m).cohomologyMap i
        ((extendWeight hn πK π τ ξ h m).cohomologyMap i c) = c := by
  obtain ⟨s, hs⟩ := sum_weightProjection h
  refine ⟨s, fun c => ?_⟩
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    have hz : ∑ m ∈ s, (restrictWeight hn πK π τ ξ m).cocyclesMap i
        ((extendWeight hn πK π τ ξ h m).cocyclesMap i z) = z := by
      apply Subtype.ext
      apply AlternatingMap.ext
      intro x
      rw [Submodule.coe_sum, alternating_sum_apply]
      have hx : pL ∘ (ιL ∘ x) = x := by
        funext a
        exact harrisUnitaryLieProjection_inclusion n I (x a)
      have hterm (m : ℤ) : ((restrictWeight hn πK π τ ξ m).cocyclesMap i
          ((extendWeight hn πK π τ ξ h m).cocyclesMap i z)).val x =
          (weightProjection h m).lTensor V (z.val x) := by
        rw [RelativePullback.cocyclesMap_apply, RelativePullback.cocyclesMap_apply]
        change (weightProjection h m).lTensor V (z.val (pL ∘ (ιL ∘ x))) = _
        rw [hx]
      simp only [hterm]
      exact weight_sum_lTensor τ ξ h hs _
    simp only [RelativePullback.cohomologyMap_mk]
    conv_rhs => rw [← hz]
    rw [← Submodule.mkQ_apply, map_sum]
    rfl

/-- A nonzero norm-one cohomology class survives the actual central restoration for one
contributing scalar weight. -/
theorem harrisCentralTensorCohomology_nontrivial [Module.Finite ℂ W]
    (h : HasHarrisCentralWeightDecomposition τ ξ) (i : ℕ)
    (hc : Nontrivial ((Pc).cohomology ρc πc i)) :
    ∃ m : ℤ, Nontrivial (harrisTensorCohomology (harrisCentralTwistCompact hn m πK)
      (harrisCentralTwistLie m π) τ ξ i) := by
  classical
  obtain ⟨c, hne⟩ := exists_ne (0 : (Pc).cohomology ρc πc i)
  obtain ⟨s, hs⟩ := restoration_sum hn πK π τ ξ h i
  have hex : ∃ m ∈ s, (restrictWeight hn πK π τ ξ m).cohomologyMap i
        ((extendWeight hn πK π τ ξ h m).cohomologyMap i c) ≠ 0 := by
    by_contra! hzero
    exact hne ((hs c).symm.trans (Finset.sum_eq_zero hzero))
  obtain ⟨m, _, hm⟩ := hex
  have hnonzero : (extendWeight hn πK π τ ξ h m).cohomologyMap i c ≠ 0 := by
    intro hzero
    exact hm (by rw [hzero, map_zero])
  exact ⟨m, nontrivial_of_ne _ _ hnonzero⟩

end HarrisCohomology

/-- Compatibility, module and unitarity properties, and nonvanishing after restoring the
split central direction of the Harris pair. -/
theorem harrisCentralCohomologyRestoration (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (d : I) : HarrisCentralCohomologyRestorationStatement n I d := by
  intro hn
  refine ⟨harrisPair_isCompatible, harrisUnitaryStabilizerPair_isCompatible hn, ?_⟩
  intro V _ _ πK π hGK hu
  refine ⟨fun m => ⟨harrisCentralTwist_isGKModule hn m hGK,
    harrisCentralTwist_isEssentiallyUnitarizable hn m hu⟩, ?_⟩
  intro W _ _ _ τ ξ _hξ h i hc
  exact harrisCentralTensorCohomology_nontrivial hn πK π τ ξ h i hc

end Langlands.Shimura
