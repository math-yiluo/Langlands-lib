import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies

/-! # Twisted unramified parameters and geometric averages -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : HeightImage M.α ≃+ Λ)

local notation "M₀" => rationalPoints M.G
local notation "β₀" => rationalPoints.mapEquiv M.α

abbrev parameters (M : SourceSpace F) :=
  unramifiedCharacters (fun ψ => (rationalNormCharacters M.G ψ).toMul)

theorem kernel_iff (m : M₀) : m ∈ rationalCommonNormKernel M.G ↔
    ∀ ψ, (localHeight M.G m).toAdd ψ = 0 := by
  unfold rationalCommonNormKernel
  rw [mem_commonNormKernel]
  apply forall_congr'
  intro ψ
  rw [← Real.exp_eq_one_iff, exp_localHeight, ← rationalNormCharacters_val]
  exact ⟨fun h => by rw [h]; rfl, fun h => Units.ext (NNReal.eq h)⟩

theorem kernel_height {m : M₀} (hm : m ∈ rationalCommonNormKernel M.G) :
    (twistedHeight M.α).height m = 0 := by
  apply Subtype.ext
  funext ψ
  rw [twistedHeight_val]
  exact (kernel_iff m).mp hm ψ.val

/-- Multiplicative notation for the realized height projection. -/
def heightHom : M₀ →* Multiplicative Λ where
  toFun m := Multiplicative.ofAdd (e ((twistedHeight M.α).height m))
  map_one' := by rw [height_one,map_zero]; rfl
  map_mul' m n := by rw [twistedHeight_mul,map_add]; rfl

omit [Module ℝ E] in
theorem height_surj : Function.Surjective (heightHom e) := by
  intro x
  obtain ⟨m,hm⟩ := (e.symm x.toAdd).property
  refine ⟨m.toMul, ?_⟩
  have he : (twistedHeight M.α).height m.toMul = e.symm x.toAdd := by
    simp only [HeightChart.height, twistedHeight, zero_add]
    exact Subtype.ext hm
  change Multiplicative.ofAdd (e _) = x
  rw [he, AddEquiv.apply_symm_apply]
  rfl

/-- Pullback from the complex torus of the twisted height lattice. -/
def lift (z : ComplexTwist Λ) : parameters M :=
  ⟨⟨z.comp (heightHom e), ((height_lc M).comp (fun x => z (Multiplicative.ofAdd (e x)))).continuous⟩,
    fun m hm => by
      change z (Multiplicative.ofAdd (e ((twistedHeight M.α).height m))) = 1
      rw [kernel_height hm,map_zero]
      exact map_one z⟩

omit [Module ℝ E] in
theorem lift_apply (z : ComplexTwist Λ) (m : M₀) :
    ((lift e z).val m : ℂ) = twistValues z (e ((twistedHeight M.α).height m)) := rfl

omit [Module ℝ E] in
theorem continuous_lift : Continuous (lift e) := by
  apply continuous_induced_rng.mpr
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro a
  have hl := ((height_lc M).comp_continuous
    (continuous_snd : Continuous (Prod.snd : ComplexTwist Λ × M₀ → M₀))).eventually_eq a
  refine ((continuous_twist (e ((twistedHeight M.α).height a.2))).comp continuous_fst).continuousAt
    |>.congr ?_
  filter_upwards [hl] with b hb
  change (twistedHeight M.α).height b.2 = _ at hb
  change twistValues b.1 _ = twistValues b.1 (e ((twistedHeight M.α).height b.2))
  rw [hb]
  rfl

theorem norm_translate (z : ComplexTwist Λ) (s : RealTorus Λ) (m : M₀) :
    ‖((lift e (z * unitary s)).val m : ℂ)‖ = ‖((lift e z).val m : ℂ)‖ := by
  rw [lift_apply,lift_apply,val_mul,val_unitary,norm_mul,show ‖phase _ s‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _,mul_one]

/-! ## Periodicity and averaging -/

/-- The same positive power fixes every rational character. -/
theorem periodic (M : SourceSpace F) : ∃ k : ℕ, 0 < k ∧ ∀ ψ : rationalCharacters M.G,
    (characterRestrict M.α.hom)^[k] ψ = ψ := by
  let b := toAlgebraicClosure F
  let B := GroupScheme.baseChange b
  obtain ⟨k,hk,t,ht⟩ := M.D.finiteOrder
  refine ⟨k,hk,fun ψ => ?_⟩
  apply Additive.toMul.injective
  apply B.map_injective
  have eq (n : ℕ) (χ : rationalCharacters M.G) :
      B.map (((characterRestrict M.α.hom)^[n] χ).toMul) =
      ((fun a => a ≪≫ B.mapIso M.α)^[n] (Iso.refl _)).hom ≫ B.map χ.toMul := by
    induction n generalizing χ with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih, Iso.trans_hom,
        Category.assoc]
      change _ ≫ B.map (M.α.hom ≫ χ.toMul) = _
      rw [Functor.map_comp]
      rfl
  rw [eq, show (fun a => a ≪≫ B.mapIso M.α)^[k] (Iso.refl _) = _ from ht,
    GroupScheme.innerIso_hom_comp]
  let T := (CommGroupScheme.baseChange b).obj (Gm (Spec (CommRingCat.of F)))
  exact (congrArg (fun f => B.map ψ.toMul ≫ f)
    (FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm T
      (t ≫ (B.map ψ.toMul).hom.hom))).trans (Category.comp_id _)

private def orbit (m : M₀) : ℕ → M₀
  | 0 => 1
  | n+1 => orbit m n * β₀^[n] m

private theorem orbit_height (m : M₀) (n : ℕ) (ψ : rationalCharacters M.G) :
    (localHeight M.G (orbit m n)).toAdd ψ =
    (localHeight M.G m).toAdd (∑ i ∈ Finset.range n, (characterRestrict M.α.hom)^[i] ψ) := by
  have step (j : ℕ) (φ : rationalCharacters M.G) :
      (localHeight M.G (β₀^[j] m)).toAdd φ =
      (localHeight M.G m).toAdd ((characterRestrict M.α.hom)^[j] φ) := by
    induction j generalizing φ with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih, localHeight_restrict]
      rfl
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, map_mul, Finset.sum_range_succ, map_add, ← ih, ← step]
    rfl

private theorem orbit_kernel (k : ℕ)
    (hk : ∀ ψ : rationalCharacters M.G, (characterRestrict M.α.hom)^[k] ψ = ψ)
    (m : M₀) (hm : (twistedHeight M.α).height m = 0) : orbit m k ∈ rationalCommonNormKernel M.G := by
  rw [kernel_iff]
  intro ψ
  let f := characterRestrict M.α.hom
  let φ := ∑ i ∈ Finset.range k, f^[i] ψ
  have hf : f φ = φ := by
    have h := Finset.sum_range_succ' (fun i => f^[i] ψ) k
    rw [Finset.sum_range_succ, show f^[k] ψ = ψ from hk ψ] at h
    unfold φ
    rw [map_sum]
    simp only [Function.iterate_succ_apply'] at h
    exact add_right_cancel h.symm
  rw [orbit_height]
  change (localHeight M.G m).toAdd (⟨φ,hf⟩ : FixedCharacter M.α).val = 0
  rw [← twistedHeight_val,hm]
  rfl

private theorem orbit_eval (χ : parameters M) (m : M₀) (k : ℕ) :
    ‖(χ.val (orbit m k) : ℂ)‖ = ∏ i ∈ Finset.range k, ‖(χ.val (β₀^[i] m) : ℂ)‖ := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => rw [orbit,map_mul,Units.val_mul,norm_mul,ih,Finset.prod_range_succ]

private def mean (χ : parameters M) (k : ℕ) : M₀ →* ℂˣ where
  toFun m := Units.mk0 (↑(‖(χ.val (orbit m k) : ℂ)‖ ^ (k : ℝ)⁻¹) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Units.ne_zero _)) _).ne')
  map_one' := by
    apply Units.ext
    simp [orbit_eval, Function.iterate_fixed (map_one β₀)]
  map_mul' m n := by
    have h (i : ℕ) : β₀^[i] (m * n) = β₀^[i] m * β₀^[i] n := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [Function.iterate_succ_apply', ih, map_mul]
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, orbit_eval, h, map_mul, norm_mul,
      Finset.prod_mul_distrib]
    rw [Real.mul_rpow (by positivity) (by positivity), Complex.ofReal_mul]

omit [Module ℝ E] in
/-- The geometric mean of an unramified character's absolute values over
one period of the twist descends to the twisted height lattice. -/
theorem average (χ : parameters M) : ∃ k : ℕ, 0 < k ∧ ∃ z : ComplexTwist Λ, ∀ m : M₀,
    ‖((lift e z).val m : ℂ)‖ ^ k = ∏ i ∈ Finset.range k, ‖(χ.val (β₀^[i] m) : ℂ)‖ := by
  obtain ⟨k,hk,hper⟩ := periodic M
  have hg : (heightHom e).ker ≤ (mean χ k).ker := by
    intro m hm
    have h : (twistedHeight M.α).height m = 0 := e.injective (by
      rw [map_zero]
      exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hm))
    have he : χ.val (orbit m k) = 1 := χ.property (orbit_kernel k hper m h)
    apply Units.ext
    simp [mean,he]
  let z := (heightHom e).liftOfRightInverseAux _ (Function.surjInv_eq (height_surj e)) (mean χ k) hg
  refine ⟨k,hk,z,fun m => ?_⟩
  change ‖(z (heightHom e m) : ℂ)‖ ^ k = _
  rw [show z (heightHom e m) = mean χ k m from MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _,
    ← orbit_eval]
  change ‖(↑(‖(χ.val (orbit m k) : ℂ)‖ ^ (k : ℝ)⁻¹) : ℂ)‖ ^ k = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne']

omit [Module ℝ E] in
theorem regular_pullback {G : Type*} [Group G] [TopologicalSpace G]
    {I : Type*} {ν : I → (G →* ℝ≥0ˣ)} (p : ComplexTwist Λ → unramifiedCharacters ν)
    (hp : ∀ g, ∃ x : Λ, ∀ z, ((p z).val g : ℂ) = twistValues z x)
    (a : unramifiedRegularFunctions ν) : FiniteExpansion (fun z => a.val (p z)) := by
  refine Algebra.adjoin_induction (p := fun f _ => FiniteExpansion (fun z => f (p z)))
    ?_ ?_ ?_ ?_ a.property
  · rintro _ ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := hp g
    simpa only [unramifiedEvaluation, hx, smul_eq_mul, mul_one] using (FiniteExpansion.term x (1 : ℂ))
  · intro c
    exact FiniteExpansion.const c
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro f g _ _ hf hg
    exact hf.smul hg

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
