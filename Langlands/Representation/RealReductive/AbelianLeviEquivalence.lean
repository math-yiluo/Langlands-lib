import Langlands.Representation.RealReductive.InducedCharacterFiniteDimensionalDistribution
import Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
import Langlands.Representation.RealReductive.TraceSubquotient
import Langlands.Representation.RealReductive.CentralAdjoint
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Langlands.Representation.RealReductive.LeviInnerType

/-! # Equivalent inductions from an abelian Levi subgroup -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem sums_match {H I : Type*} [Group H] (S : Finset I) (hne : S.Nonempty)
    (f g : I → H →* ℂ) (heq : ∀ x, ∑ i ∈ S, f i x = ∑ i ∈ S, g i x) :
    ∃ i j, f i = g j := by
  classical
  let c (a : I → H →* ℂ) := ∑ i ∈ S, Finsupp.single (a i) (1 : ℂ)
  have hc : c f = c g := by
    apply linearIndependent_iff_injective_finsuppLinearCombination.mp
      (linearIndependent_monoidHom H ℂ)
    simp only [c, _root_.map_sum, Finsupp.linearCombination_single, one_smul]
    funext x
    simp only [Finset.sum_apply, heq]
  obtain ⟨i, hi⟩ := hne
  by_contra! h
  have hz := DFunLike.congr_fun hc (f i)
  simp only [c, Finsupp.finsetSum_apply, Finsupp.single_apply,
    show ∀ j, g j ≠ f i from fun j => Ne.symm (h i j), ite_false, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hz
  exact (Finset.card_pos.mpr (show (S.filter fun j => f j = f i).Nonempty from
    ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)).ne' (by exact_mod_cast hz)

open RealReductiveGroup
open private exists_weylDiscriminantCoefficient_ne_zero from
  Langlands.Representation.RealReductive.Regular

private theorem abelian_disc (hc : ∀ x y : P.leviSubgroup, x * y = y * x) :
    ∃ D : ℂ, D ≠ 0 ∧ ∀ l : P.leviSubgroup,
      (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) = D := by
  classical
  let L := P.leviGroup
  obtain ⟨g, -, hg⟩ := Nat.find_spec (exists_weylDiscriminantCoefficient_ne_zero L)
  have hreg : L.weylDiscriminant g ≠ 0 := hg
  have had (x : P.leviSubgroup) : L.adjoint x = 1 :=
    L.adjoint_eq_one_of_mem_center (Subgroup.mem_center_iff.mpr fun y => hc y x)
  refine ⟨_, Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hreg)), fun l => ?_⟩
  change (Real.sqrt |L.weylDiscriminant l| : ℂ) = _
  unfold RealReductiveGroup.weylDiscriminant weylDiscriminantCoefficients
  rw [had, had]

private def traceFn (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) :
    P.zeroLevi.zeroGroup → ℂ := fun m => operatorTrace (δ.action (m : P.zeroLeviSubgroup))

private theorem traceFn_term (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (l : P.leviSubgroup) :
    P.inducingCharacterTerm (traceFn P δ) ν l =
      (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
      (Complex.exp (ν (P.splitCoord l)) * operatorTrace (δ.action (P.zeroLeviPart l))) := by
  classical
  have hmem : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup :=
    P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _
  change (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
    (if hm : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup then traceFn P δ ⟨P.zeroLeviPart l, hm⟩ else 0) *
    Complex.exp (ν (P.splitCoord l)) = _
  rw [dite_eq_left hmem]
  unfold traceFn
  ring

private theorem term_conj (hc : ∀ x y : P.leviSubgroup, x * y = y * x)
    (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (x y : P.leviSubgroup) :
    P.inducingCharacterTerm (traceFn P δ) ν (y * x * y⁻¹) =
      P.inducingCharacterTerm (traceFn P δ) ν x := by
  rw [hc y x, mul_inv_cancel_right]

private theorem traceFn_distribution (hR : R.IsConnectedRealPoints)
    (hc : ∀ x y : P.leviSubgroup, x * y = y * x)
    (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) [FiniteDimensional ℂ δ.Space]
    (ν : P.ComplexDual) (hδ : δ.IsUnitary) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (f : TestFunction R 1) :
    Integrable (fun g : R.zeroGroup => f.val (g : G) * P.inducedCharacter (traceFn P δ) ν g) μ ∧
      HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
        (∫ g : R.zeroGroup, f.val (g : G) * P.inducedCharacter (traceFn P δ) ν g ∂μ) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace P.leviSlice := P.isClosed_leviSlice.locallyCompactSpace
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  let μL : Measure P.leviSlice := haar
  let μN : Measure P.nilradicalSubgroup := haar
  let a := P.finiteDimensionalInducingClassFunction δ ν
  let ha := P.finiteDimensionalInducingClassFunction_conj δ ν
  let w : R.zeroGroup → ℂ := fun g => f.val (g : G)
  let F := P.leviConjugationFiberSum a ha w
  have heq : F =ᵐ[μ] fun g => w g * P.inducedCharacter (traceFn P δ) ν g :=
    (R.ae_isStronglyRegular_zeroGroup hR μ).mono fun _ hg =>
      P.leviConjugationFiberSum_eq_inducedCharacter hR hg _ ν (term_conj P hc δ ν)
        a ha (fun z _ => traceFn_term P δ ν ⟨z.val, z.property⟩) w
  obtain ⟨hi, ht⟩ := P.hasTraceOn_leviConjugationFiberSum δ ν hR hδ μ μL μN f
  exact ⟨hi.congr heq, integral_congr_ae heq ▸ ht⟩

variable (hR : R.IsConnectedRealPoints) (hc : ∀ x y : P.leviSubgroup, x * y = y * x)
  (δ δ' : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  [FiniteDimensional ℂ δ.Space] [FiniteDimensional ℂ δ'.Space]
  (ν ν' : P.ComplexDual) (hδ : δ.IsUnitary) (hδ' : δ'.IsUnitary)
  (he : (P.normalizedInduction δ ν).IsEquivalent (P.normalizedInduction δ' ν'))

include hR hc hδ hδ' he in
private theorem induced_ae_eq (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    P.inducedCharacter (traceFn P δ) ν =ᵐ[μ] P.inducedCharacter (traceFn P δ') ν' := by
  obtain ⟨e, he⟩ := he
  refine ae_eq_of_hasTraceOn (connectedRealPointsInnerType A G R hR)
    (P.normalizedInduction δ' ν') 1 continuous_const μ ?_
    (fun f hf => traceFn_distribution P hR hc δ' ν' hδ' μ ⟨f, hf⟩)
  intro f hf
  obtain ⟨hi, ht⟩ := traceFn_distribution P hR hc δ ν hδ μ ⟨f, hf⟩
  exact ⟨hi, hasTraceOn_of_continuousLinearEquiv _ _ _ _ _ _ e (fun g x => (he g x).symm) ht⟩

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (H : Set R.zeroGroup)

private def cartanHom (n : N) : H →* P.leviSubgroup where
  toFun := P.cartanLeviConjugate hSplit n
  map_one' := Subtype.ext (by rw [P.coe_cartanLeviConjugate]; simp)
  map_mul' x y := Subtype.ext (by
    simp only [P.coe_cartanLeviConjugate, Subgroup.coe_mul]
    group)

private theorem continuous_cartanHom (n : N) : Continuous (cartanHom P hSplit n) := by
  apply continuous_induced_rng.2
  change Continuous fun h : H => ((R.cartanConj 𝔥 n⁻¹ h : H) : G)
  exact continuous_subtype_val.comp (continuous_subtype_val.comp (R.continuous_cartanConj n⁻¹))

include hR hc hδ hδ' he h𝔥 in
private theorem induced_cartan_ae_eq (μH : Measure H) [μH.IsHaarMeasure] :
    ∀ᵐ h : H ∂μH, P.inducedCharacter (traceFn P δ) ν h =
      P.inducedCharacter (traceFn P δ') ν' h := by
  let := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := haar
  let Θ := P.inducedCharacter (traceFn P δ) ν
  let Θ' := P.inducedCharacter (traceFn P δ') ν'
  have hae : (fun _ => (0 : ℂ)) =ᵐ[μ] fun g => Θ g - Θ' g :=
    (induced_ae_eq P hR hc δ δ' ν ν' hδ hδ' he μ).mono fun _ h => (sub_eq_zero.mpr h).symm
  have hconj (g y : R.zeroGroup) : Θ (y * g * y⁻¹) - Θ' (y * g * y⁻¹) = Θ g - Θ' g := by
    unfold Θ Θ'
    rw [P.inducedCharacter_conj _ _ hR (term_conj P hc δ ν),
      P.inducedCharacter_conj _ _ hR (term_conj P hc δ' ν')]
  filter_upwards [ae_cartanSubgroup_of_ae_eq hR h𝔥 μ μH continuousOn_const hconj hae,
    R.ae_isRegular_cartanSubgroup hR h𝔥.1 μH] with h hh hreg
  exact sub_eq_zero.mp (hh hreg).symm

variable (ψ ψ' : P.leviSubgroup →* ℂ) (hψ : Continuous ψ) (hψ' : Continuous ψ')
  (ha : ∀ l : P.leviSubgroup, Complex.exp (ν (P.splitCoord l)) *
    operatorTrace (δ.action (P.zeroLeviPart l)) = ψ l)
  (ha' : ∀ l : P.leviSubgroup, Complex.exp (ν' (P.splitCoord l)) *
    operatorTrace (δ'.action (P.zeroLeviPart l)) = ψ' l)

include hR hc hδ hδ' he h𝔥 hψ hψ' ha ha' in
/-- For a commutative Levi subgroup, equivalence of induced representations forces the
inducing characters on the attaching Cartan to be conjugate by a normalizer element. -/
theorem exists_cartanLeviConjugate_eq_of_equivalent :
    ∃ n : N, ∀ h : H, ψ (P.cartanLeviConjugate hSplit 1 h) =
      ψ' (P.cartanLeviConjugate hSplit n h) := by
  classical
  let := R.locallyCompactSpace_zeroGroup
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure H := haar
  obtain ⟨S, hne, hrep⟩ :=
    P.exists_ae_isLeviClassRepresentatives_cartanLeviConjugate hSplit hR h𝔥 μH
  obtain ⟨D, hD, hd⟩ := abelian_disc P hc
  let F (φ : P.leviSubgroup →* ℂ) (h : H) := ∑ n ∈ S, φ (P.cartanLeviConjugate hSplit n h)
  have hcF {φ : P.leviSubgroup →* ℂ} (hφ : Continuous φ) : Continuous (F φ) :=
    continuous_finsetSum _ fun n _ => hφ.comp (continuous_cartanHom P hSplit n)
  have heq : F ψ =ᵐ[μH] F ψ' := by
    filter_upwards [hrep, R.ae_isRegular_cartanSubgroup hR h𝔥.1 μH,
      induced_cartan_ae_eq P hR hc δ δ' ν ν' hδ hδ' he h𝔥 μH] with h hs hreg ht
    obtain ⟨hs, hinj⟩ := hs hreg
    have hneG : (Real.sqrt |R.weylDiscriminant (h : G)| : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hreg))
    rw [P.inducedCharacter_eq _ _ (term_conj P hc δ ν) hreg hs,
        P.inducedCharacter_eq _ _ (term_conj P hc δ' ν') hreg hs,
        Finset.sum_image hinj, Finset.sum_image hinj] at ht
    apply mul_left_cancel₀ hD
    apply mul_left_cancel₀ (inv_ne_zero hneG)
    simp only [traceFn_term, hd, ha, ha', ← Finset.mul_sum] at ht
    exact ht
  have hevery := Measure.eq_of_ae_eq heq (hcF hψ) (hcF hψ')
  obtain ⟨i, j, hij⟩ := sums_match S hne (fun n => ψ.comp (cartanHom P hSplit n))
    (fun n => ψ'.comp (cartanHom P hSplit n)) (congrFun hevery)
  refine ⟨j * i⁻¹, fun h => ?_⟩
  have ht := DFunLike.congr_fun hij (R.cartanConj 𝔥 i h)
  change ψ (P.cartanLeviConjugate hSplit i (R.cartanConj 𝔥 i h)) =
    ψ' (P.cartanLeviConjugate hSplit j (R.cartanConj 𝔥 i h)) at ht
  convert ht using 2
  · apply Subtype.ext
    simp only [P.coe_cartanLeviConjugate, coe_cartanConj, Subgroup.coe_one,
      Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · apply Subtype.ext
    simp only [P.coe_cartanLeviConjugate, coe_cartanConj, Subgroup.coe_mul, Subgroup.coe_inv]
    group

open private commute_of_forall_commute_exp from
  Langlands.Representation.RealReductive.CartanSubgroupNormalizer

include hc in
private theorem commute_levi (l : P.leviSubgroup) (Y : P.leviGroup.lieAlgebra) :
    Commute (P.leviGroup.toUnits l : A) (Y : A) := by
  apply (P.leviGroup.adjoint_eq_self_iff_commute l Y).mp
  rw [P.leviGroup.adjoint_eq_one_of_mem_center
    (Subgroup.mem_center_iff.mpr fun y => hc y l)]
  rfl

include hc in
private theorem abelian_cartan : ∃ t : LieSubalgebra ℝ R.lieAlgebra,
    R.IsThetaStableCartan t ∧
    P.splitPart = (t.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype ∧
    ∀ X ∈ t, (X : A) ∈ P.leviGroup.lieAlgebra := by
  have hcomm (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart)
      (Y : R.lieAlgebra) (hY : Y ∈ P.splitLiePart) : ⁅X, Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (P.commute (X : A) hX (Y : A) hY))
  have hD (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart) : R.daggerLie X ∈ P.splitLiePart :=
    (show R.daggerLie X = X from Subtype.ext (P.dagger_eq X hX)).symm ▸ hX
  obtain ⟨t, ht, hat⟩ := exists_thetaStableCartan_of_abelian_of_dagger_stable hcomm hD
  have hL (X : R.lieAlgebra) (hX : X ∈ t) : (X : A) ∈ P.leviGroup.lieAlgebra := by
    refine P.mem_lieAlgebra_leviGroup.mpr ⟨X.property, fun Z hZ => ?_⟩
    exact R.commute_of_mem_thetaStableCartan ht (x := ⟨Z, P.splitPart_le hZ⟩) (hat hZ) hX
  refine ⟨t, ht, le_antisymm ?_ ?_, hL⟩
  · intro X hX
    exact ⟨⟨X, P.splitPart_le hX⟩, ⟨hat hX, R.mem_pSpace.mpr (P.dagger_eq X hX)⟩, rfl⟩
  rintro _ ⟨X, ⟨hX, hXp⟩, rfl⟩
  refine P.mem_splitPart X X.property (R.mem_pSpace.mp hXp) ?_
  intro Y hY hYZ
  apply Commute.eq
  apply commute_of_forall_commute_exp
  intro r
  have h := commute_levi P hc (P.leviGroup.exp (r • (⟨X, hL X hX⟩ : P.leviGroup.lieAlgebra)))
    ⟨Y, P.mem_lieAlgebra_leviGroup.mpr ⟨hY, hYZ⟩⟩
  rw [P.leviGroup.coe_toUnits_exp] at h
  exact h

include hR hc hδ hδ' he hψ hψ' ha ha' in
/-- When the ambient norm-one subgroup is the full group, the character comparison
holds on the entire commutative Levi subgroup. -/
theorem exists_levi_conjugation_of_equivalent (h₀ : R.zeroGroup = ⊤) :
    ∃ g : G, ∀ l : P.leviSubgroup, ∃ l' : P.leviSubgroup,
      (l' : G) = g * (l : G) * g⁻¹ ∧ ψ l = ψ' l' := by
  obtain ⟨t, ht, hs, hL⟩ := abelian_cartan P hc
  obtain ⟨n, hn⟩ := P.exists_cartanLeviConjugate_eq_of_equivalent hR hc δ δ' ν ν' hδ hδ'
    he ht hs ψ ψ' hψ hψ' ha ha'
  refine ⟨(n : G), fun l => ?_⟩
  have hm : (l : G) ∈ R.zeroGroup := h₀ ▸ Subgroup.mem_top _
  have hh : (⟨l, hm⟩ : R.zeroGroup) ∈ R.cartanSubgroup t := by
    refine R.mem_cartanSubgroup.mpr fun X hX => (R.adjoint_eq_self_iff_commute _ X).mpr ?_
    exact commute_levi P hc l ⟨X, hL X hX⟩
  let h : R.cartanSubgroup t := ⟨⟨l, hm⟩, hh⟩
  have heq : P.cartanLeviConjugate hs 1 h = l := by
    apply Subtype.ext
    rw [P.coe_cartanLeviConjugate]
    simp only [Subgroup.coe_one, one_mul, inv_one, mul_one]
    rfl
  exact ⟨P.cartanLeviConjugate hs n h, P.coe_cartanLeviConjugate hs n h, heq ▸ hn h⟩

end Langlands.RealReductive.ParabolicPair
