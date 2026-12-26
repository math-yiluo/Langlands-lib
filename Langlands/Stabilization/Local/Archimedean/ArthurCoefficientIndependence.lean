import Langlands.Stabilization.Local.Archimedean.ArthurCoefficientWall
import Langlands.Stabilization.Local.Archimedean.ArthurDecomposition
import Langlands.LinearAlgebra.GMFamilySmoothExtension
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Algebra.Polynomial.Roots

/-! # Arthur's constants `c^G_M(Y)` do not depend on the regular point `ν` -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.GMFamily Langlands.Algebra.HarishChandra Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Evaluation

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

/-- Along a family of points `ν x`, the values of the homogeneous components of `s ∈ Sym(𝔞)` lie in
every algebra of functions that contains the coordinates `x ↦ ν x a`. -/
theorem homogeneousEvaluation_mem {X : Type*} (𝒮 : Subalgebra ℂ (X → ℂ))
    {A : LieSubalgebra ℂ L} (ν : X → (A →ₗ[ℂ] ℂ)) (hν : ∀ a, (fun x => ν x a) ∈ 𝒮)
    (s : SymmetricAlgebra ℂ A) (n : ℕ) : (fun x => homogeneousEvaluation n (ν x) s) ∈ 𝒮 := by
  induction s using SymmetricAlgebra.induction generalizing n with
  | algebraMap r =>
    have e : (fun x => homogeneousEvaluation n (ν x) (algebraMap ℂ _ r)) =
        algebraMap ℂ (X → ℂ) ((Polynomial.C r).coeff n) := by
      funext x
      simp [homogeneousEvaluation]
    rw [e]
    exact 𝒮.algebraMap_mem _
  | ι a =>
    have e : (fun x => homogeneousEvaluation n (ν x) (SymmetricAlgebra.ι ℂ A a)) =
        (fun x => ν x a) * algebraMap ℂ (X → ℂ) ((Polynomial.X : Polynomial ℂ).coeff n) := by
      funext x
      simp [homogeneousEvaluation, SymmetricAlgebra.lift_ι_apply]
    rw [e]
    exact 𝒮.mul_mem (hν a) (𝒮.algebraMap_mem _)
  | mul s t hs ht =>
    have e : (fun x => homogeneousEvaluation n (ν x) (s * t)) =
        ∑ p ∈ Finset.antidiagonal n, (fun x => homogeneousEvaluation p.1 (ν x) s) *
          (fun x => homogeneousEvaluation p.2 (ν x) t) := by
      funext x
      simp [homogeneousEvaluation, Polynomial.coeff_mul, Finset.sum_apply]
    rw [e]
    exact 𝒮.sum_mem fun p _ => 𝒮.mul_mem (hs p.1) (ht p.2)
  | add s t hs ht =>
    have e : (fun x => homogeneousEvaluation n (ν x) (s + t)) =
        (fun x => homogeneousEvaluation n (ν x) s) + (fun x => homogeneousEvaluation n (ν x) t) := by
      funext x
      simp [homogeneousEvaluation]
    rw [e]
    exact 𝒮.add_mem (hs n) (ht n)

/-- The component of degree `n` is homogeneous of degree `n`: `⟨s_n, wν⟩ = wⁿ ⟨s_n, ν⟩`. -/
theorem homogeneousEvaluation_smul {A : LieSubalgebra ℂ L} (w : ℂ) (ν : A →ₗ[ℂ] ℂ)
    (s : SymmetricAlgebra ℂ A) (n : ℕ) :
    homogeneousEvaluation n (w • ν) s = w ^ n * homogeneousEvaluation n ν s := by
  induction s using SymmetricAlgebra.induction generalizing n with
  | algebraMap r =>
    simp only [homogeneousEvaluation, AlgHom.commutes, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  | ι a =>
    simp only [homogeneousEvaluation, SymmetricAlgebra.lift_ι_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, Polynomial.coeff_smul, Polynomial.coeff_X, smul_eq_mul]
    split_ifs with h
    · rw [← h, pow_one]
      ring
    · simp
  | mul s t hs ht =>
    simp only [homogeneousEvaluation] at hs ht ⊢
    rw [map_mul, map_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hs p.1, ht p.2, ← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  | add s t hs ht =>
    simp only [homogeneousEvaluation] at hs ht ⊢
    rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, hs, ht, mul_add]

end Evaluation

section Functions

/-- The smooth complex-valued functions on a real normed space, as a complex subalgebra. -/
def smoothFun (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.mul hg
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ fun _ : X => c)

theorem mem_smoothFun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℂ) :
    f ∈ smoothFun X ↔ ContDiff ℝ ∞ f := Iff.rfl

/-- The polynomial functions `ℂ → ℂ`, as a complex subalgebra. -/
def polyFun : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z}
  mul_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p * q, fun z => by simp [hp, hq]⟩
  add_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun z => by simp [hp, hq]⟩
  algebraMap_mem' c := ⟨Polynomial.C c, fun z => by simp⟩

theorem mem_polyFun (f : ℂ → ℂ) : f ∈ polyFun ↔ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z :=
  Iff.rfl

/-- Clearing denominators in `∑ pᵢ qᵢ⁻¹`. -/
theorem sum_mul_prod_erase_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (p q : ι → ℂ)
    (hq : ∀ i ∈ s, q i ≠ 0) :
    ∑ i ∈ s, p i * ∏ j ∈ s.erase i, q j = (∑ i ∈ s, p i * (q i)⁻¹) * ∏ j ∈ s, q j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase s q hi, mul_assoc, ← mul_assoc (q i)⁻¹, inv_mul_cancel₀ (hq i hi),
    one_mul]

end Functions

section Theta

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `θ_P(tΛ) = t^{|Δ_P|} θ_P(Λ)`. -/
theorem theta_smul (a : Submodule ℝ E) (S : Finset E) (t : ℝ) (Λ : StrongDual ℝ a) :
    theta a S (t • Λ) = (t : ℂ) ^ (simpleRoots a S).card * theta a S Λ := by
  simp only [theta, thetaOf, smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (∏ i : simpleRoots a S, Complex.I * ((t : ℂ) * (Λ (i : a) : ℂ))) =
      ∏ i : simpleRoots a S, ((t : ℂ) * (Complex.I * (Λ (i : a) : ℂ))) from
      Finset.prod_congr rfl fun _ _ => by ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  ring

/-- A chamber has `dim 𝔞_M − dim 𝔞_G` simple roots. -/
theorem card_simpleRoots {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {S : Finset E} (hS : S ∈ parabolics R a) :
    (simpleRoots a S).card = Module.finrank ℝ a - Module.finrank ℝ (centralSpace R) := by
  obtain ⟨hli, hspan⟩ := simpleRoots_basis hR ha hS
  have h1 := finrank_span_eq_card hli
  rw [hspan, Fintype.card_coe] at h1
  have h2 := Submodule.finrank_add_inf_finrank_orthogonal (centralSpace_le_of_isLeviSpace ha)
  rw [inf_comm] at h2
  omega

end Theta

section LeviDatum

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RealLeviDatum

variable (D : RealLeviDatum L H E)

/-- A complex subspace of `A` that contains the image of `𝔞_M` is all of `A`. -/
theorem eq_top_of_ι_mem (K : Submodule ℂ D.A) (hK : ∀ x : D.a, ⟨_, D.ι_mem_A x⟩ ∈ K) :
    K = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  have hz' : z ∈ Submodule.span ℂ (Set.range fun x : D.a => ((D.ι x : H) : L)) := by
    rw [D.span_eq]
    exact hz
  have hA : ∀ y ∈ Submodule.span ℂ (Set.range fun x : D.a => ((D.ι x : H) : L)), y ∈ D.A :=
    fun y hy => by
      rw [D.span_eq] at hy
      exact hy
  revert hz
  induction hz' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact fun _ => hK x
  | zero => exact fun _ => K.zero_mem
  | add y w hy hw ihy ihw => exact fun _ => K.add_mem (ihy (hA y hy)) (ihw (hA w hw))
  | smul c y hy ihy => exact fun _ => K.smul_mem c (ihy (hA y hy))

/-- Two linear forms on `A` that agree on `𝔞_M` are equal. -/
theorem ext_A {f g : D.A →ₗ[ℂ] ℂ}
    (h : ∀ x : D.a, f ⟨_, D.ι_mem_A x⟩ = g ⟨_, D.ι_mem_A x⟩) : f = g := by
  have hK := D.eq_top_of_ι_mem (LinearMap.ker (f - g)) fun x => by
    simp [LinearMap.mem_ker, h x]
  ext z
  have hz : z ∈ LinearMap.ker (f - g) := hK ▸ Submodule.mem_top
  simpa [sub_eq_zero] using hz

/-- If the coordinates `p ↦ ν_p(x)`, `x ∈ 𝔞_M`, of a family of points of `𝔞^*_{M,ℂ}` lie in an
algebra of functions, then so do all coordinates `p ↦ ν_p(z)`, `z ∈ A`. -/
theorem coord_mem {X : Type*} (𝒮 : Subalgebra ℂ (X → ℂ)) (ν : X → (D.A →ₗ[ℂ] ℂ))
    (h : ∀ x : D.a, (fun p => ν p ⟨_, D.ι_mem_A x⟩) ∈ 𝒮) (z : D.A) : (fun p => ν p z) ∈ 𝒮 := by
  let K : Submodule ℂ D.A :=
    { carrier := {z | (fun p => ν p z) ∈ 𝒮}
      add_mem' := fun {z w} hz hw => by
        have e : (fun p => ν p (z + w)) = (fun p => ν p z) + (fun p => ν p w) := by
          funext p
          simp
        simp only [Set.mem_ofPred_eq] at hz hw ⊢
        rw [e]
        exact 𝒮.add_mem hz hw
      zero_mem' := by
        have e : (fun p => ν p 0) = 0 := by
          funext p
          simp
        simp only [Set.mem_ofPred_eq]
        rw [e]
        exact 𝒮.zero_mem
      smul_mem' := fun c z hz => by
        have e : (fun p => ν p (c • z)) = algebraMap ℂ (X → ℂ) c * (fun p => ν p z) := by
          funext p
          simp
        simp only [Set.mem_ofPred_eq] at hz ⊢
        rw [e]
        exact 𝒮.mul_mem (𝒮.algebraMap_mem c) hz }
  have hK := D.eq_top_of_ι_mem K h
  have hz : z ∈ K := hK ▸ Submodule.mem_top
  exact hz

/-- Along a family of points of `𝔞^*_{M,ℂ}`, the values `θ_P(ν_p)` lie in every algebra of
functions that contains the coordinates of the family. -/
theorem theta_mem {X : Type*} (𝒮 : Subalgebra ℂ (X → ℂ)) (ν : X → (D.A →ₗ[ℂ] ℂ))
    (hν : ∀ z, (fun p => ν p z) ∈ 𝒮) (S : Finset E) : (fun p => D.theta S (ν p)) ∈ 𝒮 := by
  have e : (fun p => D.theta S (ν p)) =
      algebraMap ℂ (X → ℂ) ((gramVolume fun v : simpleRoots D.a S => ((v : D.a) : E) : ℝ) : ℂ)⁻¹ *
        ∏ v : simpleRoots D.a S, (fun p => ν p ⟨((D.ι (v : D.a) : H) : L), D.ι_mem_A (v : D.a)⟩) := by
    funext p
    simp [RealLeviDatum.theta, Finset.prod_apply]
  rw [e]
  exact 𝒮.mul_mem (𝒮.algebraMap_mem _) (𝒮.prod_mem fun v _ => hν _)

/-- The point `ν_Λ ∈ 𝔞^*_{M,ℂ}` attached to `Λ ∈ 𝔞_M^*`, with `ν_Λ(x) = iΛ(x)` for `x ∈ 𝔞_M`:
`ν_Λ(z) = i B(z, h_Λ)`, where `h_Λ ∈ 𝔞_M` represents `Λ` for the inner product. -/
def pointOf (Λ : StrongDual ℝ D.a) : D.A →ₗ[ℂ] ℂ :=
  Complex.I • (D.B.flip ((D.ι ((InnerProductSpace.toDual ℝ D.a).symm Λ) : H) : L)).comp
    (D.A.incl : D.A →ₗ[ℂ] L)

@[simp]
theorem pointOf_ι (Λ : StrongDual ℝ D.a) (x : D.a) :
    D.pointOf Λ ⟨_, D.ι_mem_A x⟩ = Complex.I * Λ x := by
  simp only [pointOf, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
  change Complex.I * D.B ((D.ι x : H) : L)
    ((D.ι ((InnerProductSpace.toDual ℝ D.a).symm Λ) : H) : L) = _
  rw [D.B_real,
    ← Submodule.coe_inner, real_inner_comm, InnerProductSpace.toDual_symm_apply]

theorem pointOf_smul (t : ℝ) (Λ : StrongDual ℝ D.a) :
    D.pointOf (t • Λ) = (t : ℂ) • D.pointOf Λ :=
  D.ext_A fun x => by
    simp only [pointOf_ι, smul_apply, smul_eq_mul, LinearMap.smul_apply,
      Complex.ofReal_mul]
    ring

theorem theta_pointOf (S : Finset E) (Λ : StrongDual ℝ D.a) :
    D.theta S (D.pointOf Λ) = GMFamily.theta D.a S Λ := by
  simp [RealLeviDatum.theta, GMFamily.theta, thetaOf]

theorem ιA_add (x y : D.a) :
    (⟨_, D.ι_mem_A (x + y)⟩ : D.A) = ⟨_, D.ι_mem_A x⟩ + ⟨_, D.ι_mem_A y⟩ :=
  Subtype.ext (by simp)

theorem ιA_smul (c : ℝ) (x : D.a) :
    (⟨_, D.ι_mem_A (c • x)⟩ : D.A) = (c : ℂ) • ⟨_, D.ι_mem_A x⟩ :=
  Subtype.ext (by simp [Complex.coe_smul])

/-- The real linear form `x ↦ g(ν(x))` on `𝔞_M`, for a point `ν ∈ 𝔞^*_{M,ℂ}` and a real linear
form `g` on `ℂ`. -/
def realPart (g : ℂ →ₗ[ℝ] ℝ) (ν : D.A →ₗ[ℂ] ℂ) : StrongDual ℝ D.a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => g (ν ⟨_, D.ι_mem_A x⟩)
      map_add' := fun x y => by rw [D.ιA_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [D.ιA_smul, map_smul, smul_eq_mul, ← Complex.real_smul, map_smul, RingHom.id_apply] }

@[simp]
theorem realPart_apply (g : ℂ →ₗ[ℝ] ℝ) (ν : D.A →ₗ[ℂ] ℂ) (x : D.a) :
    D.realPart g ν x = g (ν ⟨_, D.ι_mem_A x⟩) := rfl

/-- The `(G, M)`-family obtained by evaluating the degree-`d` projections of `Y` at `iΛ`,
with `c_P(Λ) = ⟨μ_{P,d}(Y), ν_Λ⟩`. -/
def family (Y : UniversalEnvelopingAlgebra ℂ L) (S : Finset E) (Λ : StrongDual ℝ D.a) : ℂ :=
  homogeneousEvaluation D.codim (D.pointOf Λ) (arthurProjection (D.P₁ S) D.A (D.V S) Y)

/-- The functions `c_P(Λ) = ⟨μ_{P,d}(Y), ν_Λ⟩` form a `(G, M)`-family. -/
theorem isFamily (hdec : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    [FiniteDimensional ℂ L] (Y : UniversalEnvelopingAlgebra ℂ L) :
    IsFamily D.R D.a (D.family Y) := by
  refine ⟨fun S _ => ?_, fun S hS S' hS' v hadj Λ hΛ => ?_⟩
  · have hcoord : ∀ z : D.A,
        (fun Λ : StrongDual ℝ D.a => D.pointOf Λ z) ∈ smoothFun (StrongDual ℝ D.a) :=
      D.coord_mem _ (fun Λ => D.pointOf Λ) fun x => by
        rw [mem_smoothFun]
        have e : (fun Λ : StrongDual ℝ D.a => D.pointOf Λ ⟨_, D.ι_mem_A x⟩) =
            fun Λ => Complex.I * (Complex.ofRealCLM.comp
              (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ D.a →L[ℝ] ℝ) Λ) := by
          funext Λ
          simp
        rw [e]
        exact contDiff_const.mul (ContinuousLinearMap.contDiff _)
    exact homogeneousEvaluation_mem _ (fun Λ => D.pointOf Λ) hcoord _ D.codim
  · exact D.homogeneousEvaluation_eq_of_adjacent hdec hC hS hS' hadj _ (by simp [hΛ]) _ Y

theorem card_simpleRoots_eq_codim {S : Finset E} (hS : S ∈ parabolics D.R D.a) :
    (simpleRoots D.a S).card = D.codim :=
  card_simpleRoots D.isRootSet D.isLeviSpace hS

theorem arthurConstant_pointOf_eq_cM (Y : UniversalEnvelopingAlgebra ℂ L) (Λ : StrongDual ℝ D.a) :
    D.arthurConstant (D.pointOf Λ) Y = cM D.R D.a (D.family Y) Λ := by
  simp only [arthurConstant, cM, family, theta_pointOf]

/-- `c_M(tΛ) = c_M(Λ)` for `t ≠ 0`: both `c_P` and `θ_P` are homogeneous of degree `d`. -/
theorem cM_family_smul (Y : UniversalEnvelopingAlgebra ℂ L) {t : ℝ} (ht : t ≠ 0)
    (Λ : StrongDual ℝ D.a) : cM D.R D.a (D.family Y) (t • Λ) = cM D.R D.a (D.family Y) Λ := by
  simp only [cM]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [family, pointOf_smul, homogeneousEvaluation_smul, theta_smul,
    D.card_simpleRoots_eq_codim hS]
  have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a * c)⁻¹ = b * c⁻¹ := fun a b c ha => by
    rw [mul_inv, show a * b * (a⁻¹ * c⁻¹) = (a * a⁻¹) * (b * c⁻¹) by ring, mul_inv_cancel₀ ha,
      one_mul]
  exact key _ _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht))

/-- At the points `ν_Λ = iΛ`, the constant `c^G_M(Y)` takes a single value: it is the value at
`0` of the smooth extension of `c_M`, because `c_M` is homogeneous of degree `0`. -/
theorem exists_arthurConstant_pointOf (hdec : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) [FiniteDimensional ℂ L] (Y : UniversalEnvelopingAlgebra ℂ L) :
    ∃ C : ℂ, ∀ Λ : StrongDual ℝ D.a, (∀ S ∈ parabolics D.R D.a, GMFamily.theta D.a S Λ ≠ 0) →
      D.arthurConstant (D.pointOf Λ) Y = C := by
  obtain ⟨f, hf, hfc⟩ :=
    smoothExtension D.R D.a D.isRootSet D.isLeviSpace _ (D.isFamily hdec hC Y)
  refine ⟨f 0, fun Λ hΛ => ?_⟩
  rw [D.arthurConstant_pointOf_eq_cM]
  have hcont : Continuous fun t : ℝ => f (t • Λ) :=
    hf.continuous.comp (continuous_id.smul continuous_const)
  have h1 : Tendsto (fun t : ℝ => f (t • Λ)) (𝓝[≠] 0) (𝓝 (f 0)) := by
    have h := hcont.tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => f (t • Λ)) (𝓝[≠] 0) (𝓝 (cM D.R D.a (D.family Y) Λ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hreg : ∀ S ∈ parabolics D.R D.a, GMFamily.theta D.a S (t • Λ) ≠ 0 := fun S hS => by
      rw [theta_smul]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht')) (hΛ S hS)
    rw [hfc _ hreg, D.cM_family_smul Y ht']
  exact tendsto_nhds_unique h2 h1

/-- If `c^G_M(Y)` is constant on the regular points `ν_Λ = iΛ`, then it takes the same value at
every regular point `ν`: along the complex line through `ν_{Λ₁}` and `ν_{Λ₁} + ν_{Λ₂}`, which
passes through `ν`, clearing denominators gives a polynomial that vanishes at all but finitely many
real points. -/
theorem arthurConstant_eq_of_pointOf (Y : UniversalEnvelopingAlgebra ℂ L) {C₀ : ℂ}
    (hC₀ : ∀ Λ : StrongDual ℝ D.a, (∀ S ∈ parabolics D.R D.a, GMFamily.theta D.a S Λ ≠ 0) →
      D.arthurConstant (D.pointOf Λ) Y = C₀)
    (ν : D.A →ₗ[ℂ] ℂ) (hν : ∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0) :
    D.arthurConstant ν Y = C₀ := by
  classical
  let Λ₁ := D.realPart Complex.imLm ν
  let Λ₂ := D.realPart (-Complex.reLm) ν
  let νz : ℂ → (D.A →ₗ[ℂ] ℂ) := fun z => D.pointOf Λ₁ + z • D.pointOf Λ₂
  have hI : νz Complex.I = ν := D.ext_A fun x => by
    simp only [νz, Λ₁, Λ₂, LinearMap.add_apply, LinearMap.smul_apply, pointOf_ι, realPart_apply,
      Complex.imLm_coe, LinearMap.neg_apply, Complex.reLm_coe, smul_eq_mul, Complex.ofReal_neg]
    conv_rhs => rw [← Complex.re_add_im (ν ⟨_, D.ι_mem_A x⟩)]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hreal : ∀ t : ℝ, νz t = D.pointOf (Λ₁ + t • Λ₂) := fun t => D.ext_A fun x => by
    simp only [νz, LinearMap.add_apply, LinearMap.smul_apply, pointOf_ι,
      add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  have hcoord : ∀ a : D.A, (fun z => νz z a) ∈ polyFun := D.coord_mem polyFun νz fun x => by
    rw [mem_polyFun]
    exact ⟨Polynomial.C (D.pointOf Λ₁ ⟨_, D.ι_mem_A x⟩) +
      Polynomial.X * Polynomial.C (D.pointOf Λ₂ ⟨_, D.ι_mem_A x⟩), fun z => by simp [νz]⟩
  choose P hP using fun S : Finset E => (mem_polyFun _).mp
    (homogeneousEvaluation_mem polyFun νz hcoord (arthurProjection (D.P₁ S) D.A (D.V S) Y) D.codim)
  choose T hT using fun S : Finset E => (mem_polyFun _).mp (D.theta_mem polyFun νz hcoord S)
  have hTne : ∀ S ∈ parabolics D.R D.a, T S ≠ 0 := fun S hS h =>
    hν S hS (by rw [← hI, hT, h, Polynomial.eval_zero])
  have hQ : (∏ S ∈ parabolics D.R D.a, T S) ≠ 0 := Finset.prod_ne_zero_iff.mpr hTne
  obtain ⟨G, hGeval⟩ : ∃ G : Polynomial ℂ, ∀ z, G.eval z =
      ∑ S ∈ parabolics D.R D.a, (P S).eval z * ∏ S' ∈ (parabolics D.R D.a).erase S, (T S').eval z -
        C₀ * ∏ S ∈ parabolics D.R D.a, (T S).eval z :=
    ⟨∑ S ∈ parabolics D.R D.a, P S * ∏ S' ∈ (parabolics D.R D.a).erase S, T S' -
      Polynomial.C C₀ * ∏ S ∈ parabolics D.R D.a, T S,
      fun z => by simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]⟩
  have harthur : ∀ z, D.arthurConstant (νz z) Y =
      ∑ S ∈ parabolics D.R D.a, (P S).eval z * ((T S).eval z)⁻¹ := by
    intro z
    simp only [arthurConstant, hP, hT]
  have hroot : ∀ t : ℝ, (∏ S ∈ parabolics D.R D.a, T S).eval (t : ℂ) ≠ 0 → G.IsRoot t := by
    intro t ht
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at ht
    have hreg : ∀ S ∈ parabolics D.R D.a, GMFamily.theta D.a S (Λ₁ + t • Λ₂) ≠ 0 :=
      fun S hS => by
        rw [← D.theta_pointOf, ← hreal, hT]
        exact ht S hS
    have h := hC₀ _ hreg
    rw [← hreal, harthur] at h
    rw [Polynomial.IsRoot, hGeval, sum_mul_prod_erase_eq _ _ _ ht, h, sub_self]
  have hG : G = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : (Set.range ((↑) : ℝ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    refine (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hQ)).mono ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    exact hroot t ht
  have hTI : ∀ S ∈ parabolics D.R D.a, (T S).eval Complex.I ≠ 0 := fun S hS => by
    rw [← hT, hI]
    exact hν S hS
  have h0 := hGeval Complex.I
  rw [hG, Polynomial.eval_zero, sum_mul_prod_erase_eq _ _ _ hTI, ← harthur, hI, eq_comm,
    sub_eq_zero] at h0
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hTI) h0

/-- Under Arthur's decomposition, `c^G_M(Y)` takes the same value at all regular points. -/
theorem arthurConstant_eq (hdec : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    [FiniteDimensional ℂ L] (Y : UniversalEnvelopingAlgebra ℂ L) {ν ν' : D.A →ₗ[ℂ] ℂ}
    (hν : ∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0)
    (hν' : ∀ S ∈ parabolics D.R D.a, D.theta S ν' ≠ 0) :
    D.arthurConstant ν Y = D.arthurConstant ν' Y := by
  obtain ⟨C, hC'⟩ := D.exists_arthurConstant_pointOf hdec hC Y
  rw [D.arthurConstant_eq_of_pointOf Y hC' ν hν, D.arthurConstant_eq_of_pointOf Y hC' ν' hν']

end RealLeviDatum

end LeviDatum

theorem arthurConstantIndependence_of_decomposition (hdec : ArthurDecompositionStatement.{v}) :
    ArthurConstantIndependenceStatement.{v} := by
  intro L _ _ _ H hC E _ _ _ D ν ν' hν hν' Y
  exact D.arthurConstant_eq hdec hC Y hν hν'

/-- The constant `c^G_M(Y)` takes the same value at all points `ν` where every `θ_P(ν)` is
nonzero (Mœglin–Waldspurger IX.1.6, p. 993). Arthur (1988), (12.5), treats invariant `Xᵢ`
and imaginary parameters. -/
theorem arthurConstantIndependence : ArthurConstantIndependenceStatement.{v} :=
  arthurConstantIndependence_of_decomposition arthurDecomposition

end Langlands.Stabilization.Local.Archimedean
