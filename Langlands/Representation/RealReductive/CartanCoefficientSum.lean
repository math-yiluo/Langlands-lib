import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.CartanZeroCoverParameter
import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Finite sums of characters on the ρ-cover -/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

private theorem dense_rootCharacter_ne_one (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    Dense {x : R.rhoCover h P | (R.cartanRootCharacter h α x.val.1 : ℂ) ≠ 1} := by
  let hI := connectedRealPointsInnerType A G R hR
  have hDirection : ∃ Y : R.cartanZeroLieAlgebra h, α (R.cartanZeroToCartan h Y) ≠ 0 := by
    by_contra! hVanishing
    apply hα.1
    ext X
    have he := hVanishing
      (R.zeroCartanToCartanZeroLieAlgebra hI h (R.zeroCartanProjection hI hh.1 X))
    rw [R.cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra] at he
    exact (LinearMap.congr_fun (R.cartanRoot_eq_comp_zeroCartanProjection hI hh.1 hα) X).trans he
  obtain ⟨Y, hY⟩ := hDirection
  let z := α (R.cartanZeroToCartan h Y)
  let ξ (x : R.rhoCover h P) : ℂ := R.cartanRootCharacter h α x.val.1
  change Dense {x | ξ x = 1}ᶜ
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let e := R.rhoCoverExp hR hh hP
  let f (t : ℝ) := x * e (t • Y)
  have he₀ : e 0 = 1 := by
    have he := R.rhoCoverExp_add hR hh hP 0 0
    rw [zero_add] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  have hf₀ : f 0 = x := by simp [f, he₀]
  have hf : Continuous f :=
    continuous_const.mul ((R.continuous_rhoCoverExp hR hh hP).comp
      (continuous_id.smul continuous_const))
  have hx' : {x | ξ x = 1} ∈ 𝓝 (f 0) := hf₀ ▸ mem_interior_iff_mem_nhds.mp hx
  have hlocal : (fun t => ξ (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
    hf.continuousAt.preimage_mem_nhds hx'
  have hformula (t : ℝ) : ξ (f t) = ξ x * Complex.exp (t • z) := by
    change (R.cartanRootCharacter h α
      (x.val.1 * R.cartanZeroExpToSubgroup hR hh.1 (t • Y)) : ℂ) = _
    rw [map_mul, Units.val_mul, R.cartanRootCharacter_cartanZeroExp hR hh hα,
      map_smul, map_smul]
  have hder : HasDerivAt (fun t : ℝ => ξ x * Complex.exp (t • z)) (ξ x * z) 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).smul_const z).cexp.const_mul (ξ x))
  have hzero : (fun t : ℝ => ξ x * Complex.exp (t • z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [hlocal] with t ht
    exact (hformula t).symm.trans ht
  exact mul_ne_zero (Units.ne_zero _) hY (hder.deriv.symm.trans (by simpa using hzero.deriv_eq))

/-- The regular points are dense in the ρ-cover of a θ-stable Cartan subgroup. -/
theorem dense_rhoCoverRegularSet (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P) :
    Dense (R.rhoCoverRegularSet h P) := by
  classical
  have hs (s : Finset (h →ₗ[ℝ] ℂ)) (hs : s ⊆ P) :
      Dense {x : R.rhoCover h P | ∀ α ∈ s, (R.cartanRootCharacter h α x.val.1 : ℂ) ≠ 1} := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      let ξ (x : R.rhoCover h P) : ℂ := R.cartanRootCharacter h α x.val.1
      have hξ : Continuous ξ := Units.continuous_val.comp
        ((R.continuous_cartanRootCharacter h α).comp
          (continuous_fst.comp continuous_subtype_val))
      have hopen : IsOpen {x | ξ x ≠ 1} := (isClosed_eq hξ continuous_const).isOpen_compl
      have hd := dense_rootCharacter_ne_one hR hh hP
        ((hP.1 α).mpr (Or.inl (hs (Finset.mem_insert_self _ _))))
      simpa only [Finset.forall_mem_insert, Set.ofPred_and, ξ] using
        hd.inter_of_isOpen_left (ih (fun _ hb => hs (Finset.mem_insert_of_mem hb)))
          hopen
  exact hs P (fun _ ha => ha)

variable (R h P) in
/-- Evaluate a finitely supported family of coefficients as a sum of continuous ρ-cover
characters. -/
def rhoCoverCharacterSum :
    ((R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ) →ₗ[ℂ] (R.rhoCover h P → ℂ) :=
  Finsupp.linearCombination ℂ fun χ x => (χ x : ℂ)

/-- The value of the character sum is the sum over the coefficient support. -/
theorem rhoCoverCharacterSum_apply (a : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ)
    (x : R.rhoCover h P) :
    R.rhoCoverCharacterSum h P a x = ∑ χ ∈ a.support, a χ * (χ x : ℂ) := by
  simp only [rhoCoverCharacterSum, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem rhoCoverCharacterSum_single (χ : R.rhoCover h P →ₜ* ℂˣ) (c : ℂ)
    (x : R.rhoCover h P) :
    R.rhoCoverCharacterSum h P (Finsupp.single χ c) x = c * (χ x : ℂ) := by
  rw [rhoCoverCharacterSum, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]

/-- A finite sum of continuous characters is continuous on the whole cover. -/
theorem continuous_rhoCoverCharacterSum (a : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ) :
    Continuous (R.rhoCoverCharacterSum h P a) := by
  rw [show R.rhoCoverCharacterSum h P a =
    (fun x => ∑ χ ∈ a.support, a χ * (χ x : ℂ)) from funext (rhoCoverCharacterSum_apply a)]
  refine continuous_finsetSum _ fun χ _ => ?_
  have hχ : Continuous (fun x : R.rhoCover h P => (χ x : ℂˣ)) := map_continuous χ
  exact continuous_const.mul (Units.continuous_val.comp hχ)

/-- Finite coefficient families are determined by their character sums on the regular set. -/
theorem eq_of_eqOn_rhoCoverCharacterSum (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {a b : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ}
    (he : Set.EqOn (R.rhoCoverCharacterSum h P a) (R.rhoCoverCharacterSum h P b)
      (R.rhoCoverRegularSet h P)) : a = b := by
  let toComplex (χ : R.rhoCover h P →ₜ* ℂˣ) : R.rhoCover h P →* ℂ :=
    (Units.coeHom ℂ).comp χ.toMonoidHom
  have hi : Function.Injective toComplex := by
    intro χ χ' hχ
    apply ContinuousMonoidHom.ext
    intro x
    exact Units.ext (DFunLike.congr_fun hχ x)
  have hli := (linearIndependent_monoidHom (R.rhoCover h P) ℂ).comp toComplex hi
  apply hli.finsuppLinearCombination_injective
  funext x
  exact (he.closure (continuous_rhoCoverCharacterSum a) (continuous_rhoCoverCharacterSum b))
    (by rw [(dense_rhoCoverRegularSet hR hh hP).closure_eq]; trivial)

/-- A coefficient at a continuous character is its value in a finitely supported family
whose sum gives the Weyl-denominator multiple of `Θ` on the regular points. -/
theorem isRhoCoverCoefficient_iff_exists_characterSum {Θ : R.zeroGroup → ℂ}
    {η : R.rhoCover h P →ₜ* ℂˣ} {c : ℂ} :
    R.IsRhoCoverCoefficient h P Θ η.toMonoidHom c ↔
      ∃ a : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ, a η = c ∧
        ∀ x ∈ R.rhoCoverRegularSet h P,
          R.weylDenominator h P x * Θ x.val.1.val = R.rhoCoverCharacterSum h P a x := by
  classical
  constructor
  · rintro ⟨s, a, hη, hs, hEq⟩
    let lift (χ : s) : R.rhoCover h P →ₜ* ℂˣ := ⟨χ.val, hs χ.val χ.property⟩
    let b : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ :=
      ∑ χ ∈ s.attach, Finsupp.single (lift χ) (a χ.val)
    have hb : b η = 0 := by
      change (∑ χ ∈ s.attach, Finsupp.single (lift χ) (a χ.val)) η = 0
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun χ _ => ?_
      have hne : lift χ ≠ η := fun he => hη
        (congrArg ContinuousMonoidHom.toMonoidHom he ▸ χ.property)
      simp [hne]
    refine ⟨Finsupp.single η c + b, by simp [hb], fun x hx => ?_⟩
    rw [map_add, Pi.add_apply, rhoCoverCharacterSum_single, hEq x hx]
    congr 1
    simp only [b, map_sum, Finset.sum_apply, rhoCoverCharacterSum_single]
    exact (Finset.sum_attach s (fun χ => a χ * (χ x : ℂ))).symm
  · rintro ⟨a, rfl, hEq⟩
    let s := (insert η a.support).erase η
    let coeff (χ : R.rhoCover h P →* ℂˣ) :=
      if hχ : Continuous χ then a ⟨χ, hχ⟩ else 0
    have hcoeff (χ : R.rhoCover h P →ₜ* ℂˣ) : coeff χ.toMonoidHom = a χ := by
      dsimp only [coeff]
      rw [dite_eq_left (show Continuous χ.toMonoidHom from map_continuous χ)]
    refine ⟨s.image ContinuousMonoidHom.toMonoidHom, coeff, ?_, ?_, fun x hx => ?_⟩
    · intro hη
      obtain ⟨χ, hχ, hχη⟩ := Finset.mem_image.mp hη
      exact Finset.notMem_erase η _ (ContinuousMonoidHom.toMonoidHom_injective hχη ▸ hχ)
    · intro χ hχ
      obtain ⟨χ', _, rfl⟩ := Finset.mem_image.mp hχ
      exact map_continuous χ'
    · rw [hEq x hx, rhoCoverCharacterSum_apply, Finset.sum_image
        (fun _ _ _ _ h => ContinuousMonoidHom.toMonoidHom_injective h)]
      simp_rw [hcoeff]
      rw [Finset.sum_subset (Finset.subset_insert η a.support)
        (fun χ _ hχ => by rw [Finsupp.notMem_support_iff.mp hχ, zero_mul])]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_insert_self η a.support), add_comm]
      rfl

/-- A continuous character has at most one coefficient in a given numerator. -/
theorem eq_of_isRhoCoverCoefficient (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {Θ : R.zeroGroup → ℂ} {η : R.rhoCover h P →ₜ* ℂˣ} {c d : ℂ}
    (hc : R.IsRhoCoverCoefficient h P Θ η.toMonoidHom c)
    (hd : R.IsRhoCoverCoefficient h P Θ η.toMonoidHom d) : c = d := by
  obtain ⟨a, rfl, ha⟩ := isRhoCoverCoefficient_iff_exists_characterSum.mp hc
  obtain ⟨b, rfl, hb⟩ := isRhoCoverCoefficient_iff_exists_characterSum.mp hd
  have hab := eq_of_eqOn_rhoCoverCharacterSum hR hh hP (fun x hx => (ha x hx).symm.trans (hb x hx))
  rw [hab]

/-- In a finite sum of functions with character expansions, a nonzero coefficient of
the sum occurs with a nonzero coefficient in at least one summand. -/
theorem exists_nonzero_rhoCoverCoefficient_of_sum (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {ι : Type*} (s : Finset ι) (Θi : ι → R.zeroGroup → ℂ) {Θ : R.zeroGroup → ℂ}
    (hSum : ∀ x ∈ R.rhoCoverRegularSet h P, Θ x.val.1.val = ∑ i ∈ s, Θi i x.val.1.val)
    (hExpansion : ∀ i ∈ s, ∃ a : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ,
      ∀ x ∈ R.rhoCoverRegularSet h P,
        R.weylDenominator h P x * Θi i x.val.1.val = R.rhoCoverCharacterSum h P a x)
    {η : R.rhoCover h P →ₜ* ℂˣ} {c : ℂ} (hc : c ≠ 0)
    (hCoeff : R.IsRhoCoverCoefficient h P Θ η.toMonoidHom c) :
    ∃ i ∈ s, ∃ d : ℂ, d ≠ 0 ∧ R.IsRhoCoverCoefficient h P (Θi i) η.toMonoidHom d := by
  obtain ⟨a, haη, ha⟩ := isRhoCoverCoefficient_iff_exists_characterSum.mp hCoeff
  choose b hb using fun i : s => hExpansion i.val i.property
  have hab : a = ∑ i ∈ s.attach, b i := by
    apply eq_of_eqOn_rhoCoverCharacterSum hR hh hP
    intro x hx
    rw [← ha x hx, hSum x hx, Finset.mul_sum, map_sum, Finset.sum_apply]
    rw [← Finset.sum_attach s (fun i => R.weylDenominator h P x * Θi i x.val.1.val)]
    exact Finset.sum_congr rfl fun i _ => hb i x hx
  have hFound : ∃ i : s, b i η ≠ 0 := by
    by_contra! hZero
    apply hc
    rw [← haη, hab, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => hZero i
  obtain ⟨i, hi⟩ := hFound
  exact ⟨i.val, i.property, b i η, hi,
    isRhoCoverCoefficient_iff_exists_characterSum.mpr ⟨b i, rfl, hb i⟩⟩

end Langlands.RealReductive.RealReductiveGroup
