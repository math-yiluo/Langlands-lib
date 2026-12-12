import Langlands.Representation.RealReductive.PolynomialEnvelope
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private complexLeft complexLeft_injective from
  Langlands.Representation.RealReductive.IdentityComponentDerivedCenter

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Complex-valued polynomials in the real linear coordinates. -/
def complexPolynomialFunctions (A : Type*) [AddCommGroup A] [Module ℝ A] : Subring (A → ℂ) where
  carrier := {f | (fun x => (f x).re) ∈ polynomialFunctions A ∧
    (fun x => (f x).im) ∈ polynomialFunctions A}
  zero_mem' := ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
  one_mem' := ⟨const_mem_polynomialFunctions _, const_mem_polynomialFunctions _⟩
  neg_mem' := by
    rintro f ⟨hr, hi⟩
    simp only [Set.mem_ofPred, Pi.neg_apply, Complex.neg_re, Complex.neg_im]
    exact ⟨Subalgebra.neg_mem _ hr, Subalgebra.neg_mem _ hi⟩
  add_mem' := by
    rintro f g ⟨hr, hi⟩ ⟨hs, hj⟩
    simp only [Set.mem_ofPred, Pi.add_apply, Complex.add_re, Complex.add_im]
    exact ⟨Subalgebra.add_mem _ hr hs, Subalgebra.add_mem _ hi hj⟩
  mul_mem' := by
    rintro f g ⟨hr, hi⟩ ⟨hs, hj⟩
    simp only [Set.mem_ofPred, Pi.mul_apply, Complex.mul_re, Complex.mul_im]
    exact ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hr hs) (Subalgebra.mul_mem _ hi hj),
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ hr hj) (Subalgebra.mul_mem _ hi hs)⟩

private theorem polynomial_det {A V : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : A → Module.End ℂ V)
    (h : ∀ (l : V →ₗ[ℂ] ℂ) (v : V), ∃ k : A →ₗ[ℝ] ℂ, ∀ x, k x = l (F x v))
    : (fun x => LinearMap.det (F x)) ∈ complexPolynomialFunctions A := by
  let b := Module.finBasis ℂ V
  have hentry (i j : Fin (Module.finrank ℂ V)) :
      (fun x => b.coord i (F x (b j))) ∈ complexPolynomialFunctions A := by
    obtain ⟨l, hl⟩ := h (b.coord i) (b j)
    simp_rw [← hl]
    exact ⟨dual_mem_polynomialFunctions (Complex.reLm.comp l),
      dual_mem_polynomialFunctions (Complex.imLm.comp l)⟩
  let M := Matrix.of fun i j => (⟨_, hentry i j⟩ : complexPolynomialFunctions A)
  have he : (fun x => LinearMap.det (F x)) = M.det.val := by
    funext x
    let φ := (Pi.evalRingHom (fun _ : A => ℂ) x).comp (complexPolynomialFunctions A).subtype
    have hM : φ.mapMatrix M = LinearMap.toMatrix b b (F x) := by
      ext i j
      rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
      rfl
    change LinearMap.det (F x) = φ M.det
    rw [RingHom.map_det, hM, LinearMap.det_toMatrix]
  rw [he]
  exact M.det.property

/-- Every determinant of the complex regular representation restricted to an invariant
subspace is one on the polynomial envelope of the derived subgroup. -/
theorem det_restrict_eq_one_of_mem_derivedEnvelope
    (W : Submodule ℂ (ℂ ⊗[ℝ] 𝔸))
    (hW : ∀ g : G, ∀ v ∈ W, complexLeft (R.toUnits g : 𝔸) v ∈ W)
    {z : G} (hz : z ∈ R.polynomialEnvelope (commutator G)) :
    LinearMap.det ((complexLeft (R.toUnits z : 𝔸)).restrict (hW z)) = 1 := by
  let V := ℂ ⊗[ℝ] 𝔸
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let P := W.projectionOnto U hU
  let F (a : 𝔸) := P.comp ((complexLeft a).comp W.subtype)
  have hpoly : (fun a => LinearMap.det (F a)) ∈ complexPolynomialFunctions 𝔸 := by
    apply polynomial_det
    intro l v
    let L : 𝔸 →ₗ[ℝ] V := Algebra.TensorProduct.includeRight.toLinearMap
    refine ⟨((l.comp P).restrictScalars ℝ).comp ((LinearMap.mulRight ℝ (v : V)).comp L),
      fun x => rfl⟩
  let ρ : G →* Module.End ℂ W :=
    { toFun := fun g => (complexLeft (R.toUnits g : 𝔸)).restrict (hW g)
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp [Module.End.mul_apply, LinearMap.restrict_apply] }
  have he (g : G) : F (R.toUnits g) = ρ g := by
    refine LinearMap.ext fun v => ?_
    exact W.projectionOnto_apply_left hU (ρ g v)
  have hp := (complexPolynomialFunctions 𝔸).sub_mem hpoly (complexPolynomialFunctions 𝔸).one_mem
  have hd (g : G) (hg : g ∈ commutator G) : LinearMap.det (F (R.toUnits g)) - 1 = 0 := by
    rw [he, sub_eq_zero]
    have h := Abelianization.commutator_subset_ker (LinearMap.det.comp ρ).toHomUnits hg
    rw [MonoidHom.mem_ker] at h
    exact congrArg Units.val h
  have h : LinearMap.det (F (R.toUnits z)) - 1 = 0 := by
    exact Complex.ext (hz _ hp.1 fun g hg => congrArg Complex.re (hd g hg))
      (hz _ hp.2 fun g hg => congrArg Complex.im (hd g hg))
  rw [he, sub_eq_zero] at h
  exact h

/-- The polynomial envelope of the commutator subgroup meets the centre in a finite group. -/
theorem finite_center_inter_derivedEnvelope :
    Finite {z : G // z ∈ R.polynomialEnvelope (commutator G) ∧ z ∈ Subgroup.center G} := by
  classical
  let ι := {z : G // z ∈ R.polynomialEnvelope (commutator G) ∧ z ∈ Subgroup.center G}
  let V := ℂ ⊗[ℝ] 𝔸
  let L : 𝔸 →+* Module.End ℂ V := complexLeft
  let val : G → 𝔸 := fun g => ((R.toUnits g : 𝔸ˣ) : 𝔸)
  have hPcomm (z : ι) (g : G) : Commute (val z.1) (val g) :=
    ((show Commute z.1 g from (Subgroup.mem_center_iff.mp z.2.2 g).symm).map R.toUnits).units_val
  have hdag (i j : ι) : Commute (val i.1) (R.dagger (val j.1)) := by
    simpa only [val, map_inv, toUnits_cartan, cartanUnits_apply, inv_inv,
      Langlands.Shimura.AlgebraInvolution.units_val] using hPcomm i (R.cartan j.1)⁻¹
  let f : ι → Module.End ℂ V := fun z => L (val z.1)
  have hcomm (i j : ι) : Commute (f i) (f j) := (hPcomm i j.1).map L
  let W : (ι → ℂ) → Submodule ℂ V := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have htop : ⨆ χ, W χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => hcomm i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hind : iSupIndep W :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  let : Fintype {χ // W χ ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  have hmaps (χ : ι → ℂ) (g : G) :
      ∀ v ∈ W χ, L (val g) v ∈ W χ := by
    intro v hv
    simp only [W, Submodule.mem_iInf] at hv ⊢
    intro i
    exact Module.End.mapsTo_maxGenEigenspace_of_comm ((hPcomm i g).map L) (χ i) (hv i)
  have hm (χ : ι → ℂ) (i : ι) :
      ∀ v ∈ W χ, (f i - algebraMap ℂ (Module.End ℂ V) (χ i)) v ∈ W χ := by
    intro v hv
    exact (W χ).sub_mem (hmaps χ i.1 v hv) ((W χ).smul_mem (χ i) hv)
  have hnil (χ : ι → ℂ) (i : ι) :
      IsNilpotent ((f i - algebraMap ℂ (Module.End ℂ V) (χ i)).restrict (hm χ i)) :=
    Module.End.isNilpotent_restrict_of_le (q := (f i).maxGenEigenspace (χ i))
      (iInf_le (fun j => (f j).maxGenEigenspace (χ j)) i)
      (Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (f i) (χ i))
  -- The joint eigenvalues are roots of unity.
  have hpow (χ : ι → ℂ) (i : ι) : χ i ^ Module.finrank ℂ (W χ) = 1 := by
    let ρ (g : G) := (L (val g)).restrict (hmaps χ g)
    have h1 : LinearMap.det (ρ i.1) = 1 :=
      R.det_restrict_eq_one_of_mem_derivedEnvelope (W χ) (hmaps χ) i.2.1
    have hρ : ρ i.1 = (-1 : ℂ) • (algebraMap ℂ (Module.End ℂ (W χ)) (-χ i) -
        (f i - algebraMap ℂ (Module.End ℂ V) (χ i)).restrict (hm χ i)) := by
      ext w
      simp [ρ, f, val, LinearMap.restrict_apply]
    rw [hρ, LinearMap.det_smul, ← LinearMap.eval_charpoly,
      (hnil χ i).charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow,
      neg_one_mul, neg_neg] at h1
    exact h1
  set n := Module.finrank ℂ V
  let T : Finset ℂ :=
    (Finset.range (n + 1)).biUnion fun d => (Polynomial.nthRoots d (1 : ℂ)).toFinset
  have hT (χ : ι → ℂ) (hχ : W χ ≠ ⊥) (i : ι) : χ i ∈ T := by
    have hd : 0 < Module.finrank ℂ (W χ) :=
      Nat.pos_of_ne_zero (fun h => hχ (Submodule.finrank_eq_zero.mp h))
    simp only [T, Finset.mem_biUnion, Finset.mem_range, Multiset.mem_toFinset]
    exact ⟨_, Nat.lt_succ_of_le (Submodule.finrank_le _), (Polynomial.mem_nthRoots hd).mpr
      (hpow χ i)⟩
  let Φ : ι → ({χ // W χ ≠ ⊥} → T) := fun i χ => ⟨χ.1 i, hT χ.1 χ.2 i⟩
  refine Finite.of_injective Φ ?_
  intro i j hij
  have hχ (χ : ι → ℂ) (hχ : W χ ≠ ⊥) : χ i = χ j :=
    congrArg Subtype.val (congrFun hij ⟨χ, hχ⟩)
  -- `f i - f j` is nilpotent.
  have hW (χ : ι → ℂ) : W χ ≤ (f i - f j).maxGenEigenspace 0 := by
    by_cases h : W χ = ⊥
    · rw [h]
      exact bot_le
    have hmij : ∀ v ∈ W χ, (f i - f j) v ∈ W χ := fun v hv =>
      (W χ).sub_mem (hmaps χ i.1 v hv) (hmaps χ j.1 v hv)
    have hsub : (f i - algebraMap ℂ (Module.End ℂ V) (χ i)).restrict (hm χ i) -
        (f j - algebraMap ℂ (Module.End ℂ V) (χ j)).restrict (hm χ j) =
          (f i - f j).restrict hmij := by
      ext w
      simp [hχ χ h, LinearMap.restrict_apply]
    have hcr : Commute ((f i - algebraMap ℂ (Module.End ℂ V) (χ i)).restrict (hm χ i))
        ((f j - algebraMap ℂ (Module.End ℂ V) (χ j)).restrict (hm χ j)) :=
      LinearMap.restrict_commute
        (((hcomm i j).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
          (Algebra.commute_algebraMap_left _ _)) _ _
    have hnilij : IsNilpotent ((f i - f j).restrict hmij) := by
      rw [← hsub]
      exact Commute.isNilpotent_sub (R := Module.End ℂ (W χ)) hcr (hnil χ i) (hnil χ j)
    obtain ⟨k, hk⟩ := hnilij
    rw [Module.End.pow_restrict] at hk
    intro w hw
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨k, ?_⟩
    have := congrArg (fun T : Module.End ℂ (W χ) => ((T ⟨w, hw⟩ : W χ) : V)) hk
    simpa [LinearMap.restrict_apply] using this
  have hzero : (f i - f j) ^ n = 0 := by
    have htop' : ⊤ ≤ (f i - f j).maxGenEigenspace 0 := htop ▸ iSup_le hW
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ (f i - f j).maxGenEigenspace 0 := htop' Submodule.mem_top
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
      zero_smul, sub_zero] at hv
    simpa using hv
  set m := val i.1 - val j.1
  have hmn : m ^ n = 0 := by
    apply complexLeft_injective
    rw [map_pow, map_sub, map_zero]
    exact hzero
  have hmdag : Commute (R.dagger m) m := by
    simp only [m, map_sub]
    refine Commute.sub_left (Commute.sub_right ?_ ?_) (Commute.sub_right ?_ ?_)
    · exact (hdag i i).symm
    · exact (hdag j i).symm
    · exact (hdag i j).symm
    · exact (hdag j j).symm
  have htr : LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ (R.dagger m * m)) = 0 := by
    apply IsNilpotent.eq_zero
    apply LinearMap.isNilpotent_trace_of_isNilpotent
    refine ⟨n, ?_⟩
    rw [LinearMap.pow_mulLeft, hmdag.mul_pow, hmn, mul_zero, LinearMap.mulLeft_zero_eq_zero]
  have hm0 : m = 0 := by
    by_contra hm0
    have := R.dagger_isPositive m hm0
    linarith
  apply Subtype.ext
  apply R.toUnits_injective
  exact Units.ext (sub_eq_zero.mp hm0)

end Langlands.RealReductive.RealReductiveGroup
