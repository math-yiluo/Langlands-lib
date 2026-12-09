import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryInfinitesimalCharacter
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryRootPairing
import Langlands.Representation.Archimedean.RightVermaCharacter
import Langlands.Representation.Archimedean.UpperVermaCharacter
import Langlands.Representation.Archimedean.GLBurnside
import Langlands.Representation.Archimedean.DiagonalEnvelopingFactors
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal

/-! # The Harish-Chandra parameter of a Harris matrix realization in coordinates

Let `R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`, with
diagonal compact Cartan subalgebra `𝔱 = harrisDiagonalCartan n` and `𝔤_ℂ ≅ ∏_{Unit} 𝔤𝔩_n(ℂ)`
(`harrisZeroLieEquiv n`). Let `T` be a Harris matrix realization with nonzero finite vectors whose
Harish-Chandra module has the infinitesimal character of the diagonal form of `w : Fin n → ℂ`
(for the roots positive on that form). Let `c : Fin n → ℤ` be an injective grading ordered like
`Re w`, and let `v` be a highest weight vector of weight `ν` for the order of `c` in a
finite-dimensional `∏_{Unit} 𝔤𝔩_n(ℂ)`-module with the infinitesimal character of `T`. Then
`w = ν + ρ_c` (`harrisDiagonalForm_eq_add_gradingRho`), where `ρ_c = ½ Σ_{c b < c a} (e_a - e_b)`
(`gradingRho`).

The ingredients are the central character of a highest weight vector for the reordered upper
triangular order (`upperCharacter_action_perm`), the `𝔰𝔩₂` integrality of highest weights in
finite-dimensional modules, the comparison of central characters in coordinates
(`eq_add_gradingRho_of_central`), and the transport of root spaces, half sums and the centre of
the enveloping algebra along `𝔤_ℂ ≅ ∏_{Unit} 𝔤𝔩_n(ℂ)`.
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.VermaShifted

open VermaGL InfinitesimalCharacter
open ComplexGenericLarge (conjLieB conjLieB_apply)

variable (n : ℕ)

/-- The reordered form of `upperCharacter_action`: a vector killed by the matrix units
`E_{π p, π q}` with `p < q` and of weight `mu ∘ π⁻¹` has central character
`upperCharacter n mu`. -/
theorem upperCharacter_action_perm (π : Equiv.Perm (Fin n)) (mu : Fin n → ℂ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (A : glU n →ₐ[ℂ] Module.End ℂ V) (v : V)
    (hu : ∀ p q : Fin n, p < q → A (unitU n (π p) (π q)) v = 0)
    (hd : ∀ p : Fin n, A (unitU n (π p) (π p)) v = mu p • v) (z : center n) :
    A z v = upperCharacter n mu z • v := by
  let A' := A.comp (envMap (conjLieB (permUnit n π)))
  have hA' (p q : Fin n) : A' (unitU n p q) = A (unitU n (π p) (π q)) := by
    change A (envMap (conjLieB (permUnit n π)) (UniversalEnvelopingAlgebra.ι ℂ _)) = _
    rw [envMap_ι, conjLieB_permUnit_single]
  have h := upperCharacter_action n mu A' v (fun p q hpq => by rw [hA']; exact hu p q hpq)
    (fun p => by rw [hA']; exact hd p) z
  change A (envMap (conjLieB (permUnit n π)) z) v = _ at h
  rwa [envMap_conjLieB_permUnit] at h

end Langlands.Archimedean.VermaShifted

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

variable {n : ℕ}

/-- A permutation listing an injective grading `c` in decreasing order. -/
def gradingSortPerm (c : Fin n → ℤ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun j => -c j

/-- For injective `c`, the grading listed by `gradingSortPerm c` is strictly decreasing. -/
theorem gradingSortPerm_strictAnti {c : Fin n → ℤ} (hc : Function.Injective c) :
    StrictAnti (c ∘ gradingSortPerm c) := by
  have hmono : Monotone ((fun j => -c j) ∘ gradingSortPerm c) := Tuple.monotone_sort _
  have hanti : Antitone (c ∘ gradingSortPerm c) := fun p q hpq => by
    have := hmono hpq
    simp only [Function.comp_apply, neg_le_neg_iff] at this
    exact this
  exact hanti.strictAnti_of_injective (hc.comp (gradingSortPerm c).injective)

/-- **The half sum `ρ_c` of the positive roots of a grading** `c`, in coordinates:
`½ Σ_{c b < c a} (e_a - e_b)`. -/
def gradingRho (c : Fin n → ℤ) : Fin n → ℂ :=
  (2⁻¹ : ℂ) • ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => c p.2 < c p.1),
    (Pi.single p.1 1 - Pi.single p.2 1)

/-- The `j`-th coordinate of `ρ_c` is `½ (#{b | c b < c j} - #{a | c j < c a})`. -/
theorem gradingRho_apply (c : Fin n → ℤ) (j : Fin n) :
    gradingRho c j = 2⁻¹ * (((Finset.univ.filter fun b => c b < c j).card : ℂ) -
      ((Finset.univ.filter fun a => c j < c a).card : ℂ)) := by
  rw [gradingRho, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h : ∀ a b : Fin n, (if c b < c a then
      (Pi.single a (1:ℂ) - Pi.single b 1 : Fin n → ℂ) j else 0) =
      (if a = j then (if c b < c j then (1:ℂ) else 0) else 0) -
        (if b = j then (if c j < c a then (1:ℂ) else 0) else 0) := by
    intro a b
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hab : c b < c a <;>
      subst_vars <;> simp_all [eq_comm]
    all_goals split_ifs <;> simp_all
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_boole]

/-- In the decreasing order of `c`, `ρ_c` is the standard `ρ`: its `p`-th entry is
`(n - 1)/2 - p`. -/
theorem gradingRho_gradingSortPerm {c : Fin n → ℤ} (hc : Function.Injective c) (p : Fin n) :
    gradingRho c (gradingSortPerm c p) = Automorphic.ComplexPlaceParameter.rho n p := by
  set σ := gradingSortPerm c
  have hlt : ∀ q r, c (σ q) < c (σ r) ↔ r < q := fun q r =>
    (gradingSortPerm_strictAnti hc).lt_iff_gt
  have h1 : (Finset.univ.filter fun b => c b < c (σ p)).card = n - 1 - p := by
    rw [← Fin.card_Ioi, ← Finset.filter_lt_eq_Ioi]
    exact (Finset.card_equiv σ (fun q => by simp [hlt])).symm
  have h2 : (Finset.univ.filter fun a => c (σ p) < c a).card = p := by
    rw [← Fin.card_Iio p, ← Finset.filter_gt_eq_Iio]
    exact (Finset.card_equiv σ (fun q => by simp [hlt])).symm
  rw [gradingRho_apply, h1, h2, Automorphic.ComplexPlaceParameter.rho]
  have hp := p.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring


/-! ## Integrality and sorted lists -/

/-- **`𝔰𝔩₂` integrality of highest weights.** In a finite-dimensional `𝔤𝔩_n(ℂ)`-module, a
nonzero vector of weight `ν` killed by `E_ab` (`a ≠ b`) has `ν a - ν b ∈ ℕ`. -/
theorem exists_nat_sub_eq_of_single_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) {v : V}
    (hv : v ≠ 0) {ν : Fin n → ℂ} (hd : ∀ a, σ (Matrix.single a a 1) v = ν a • v)
    {a b : Fin n} (hab : a ≠ b) (hx : σ (Matrix.single a b 1) v = 0) :
    ∃ k : ℕ, ν a - ν b = k := by
  obtain ⟨h1, h2, h3⟩ := GLReynolds.sl2_rel (GLReynolds.isGlFamily_famOf σ) hab
  refine (GLReynolds.sl2_nat h1 h2 h3 hv ?_ hx).1
  simp only [LinearMap.sub_apply, GLReynolds.famOf_apply, hd, sub_smul]

/-- Two lists of complex numbers with strictly decreasing real parts that are permutations of
each other are equal. -/
theorem eq_of_perm_ofFn_of_strictAnti_re {f g : Fin n → ℂ}
    (h : (List.ofFn f).Perm (List.ofFn g)) (hf : StrictAnti fun i => (f i).re)
    (hg : StrictAnti fun i => (g i).re) : f = g := by
  apply List.ofFn_injective
  refine List.Perm.eq_of_pairwise (le := fun x y : ℂ => y.re < x.re)
    (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) ?_ ?_ h
  · exact List.pairwise_ofFn.2 fun i j hij => hf hij
  · exact List.pairwise_ofFn.2 fun i j hij => hg hij

/-! ## Enveloping algebras along Lie algebra equivalences -/

open Langlands.Algebra in
/-- Acting through `U(e) : U(𝔩) ≅ U(𝔩')` and then `π` is acting through `π ∘ e`. -/
theorem lift_enveloping_apply {L L' A : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L']
    [LieAlgebra ℂ L'] [Ring A] [Algebra ℂ A] (e : L ≃ₗ⁅ℂ⁆ L') (π : L' →ₗ⁅ℂ⁆ A)
    (u : UniversalEnvelopingAlgebra ℂ L) :
    UniversalEnvelopingAlgebra.lift ℂ π (LieEnvelopingEquiv.enveloping e u) =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp e.toLieHom) u := by
  have h : (UniversalEnvelopingAlgebra.lift ℂ π).comp (LieEnvelopingEquiv.enveloping e).toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp e.toLieHom) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun X => ?_
    change UniversalEnvelopingAlgebra.lift ℂ π
        (LieEnvelopingEquiv.enveloping e (UniversalEnvelopingAlgebra.ι ℂ X)) =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp e.toLieHom) (UniversalEnvelopingAlgebra.ι ℂ X)
    rw [LieEnvelopingEquiv.enveloping_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun h u

variable (n) in
/-- The Lie algebra `∏_{i ∈ Unit} 𝔤𝔩_n(ℂ)` is `𝔤𝔩_n(ℂ)`. -/
def harrisUnitLieEquiv : HarrisUnitaryLieAlgebra n Unit ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
  Kostant.unitMatrixLieEquiv n

open Bridge in
/-- The matrix unit `E_ab` corresponds to `harrisRootVector () a b`. -/
theorem harrisUnitLieEquiv_symm_single (a b : Fin n) :
    (harrisUnitLieEquiv n).symm (Matrix.single a b 1) = harrisRootVector () a b := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  cases i
  simp [harrisRootVector, harrisUnitLieEquiv, Kostant.unitMatrixLieEquiv,
    HarrisUnitaryLieAlgebra.mk, HarrisUnitaryLieAlgebra.matrices]
  rfl

/-! ## The infinitesimal character in coordinates -/

open Langlands.Algebra Bridge VermaShifted in
/-- **The coordinates of a Harish-Chandra parameter from a common central character.** Let
`c : Fin n → ℤ` be injective, with `c b < c a → Re w_b < Re w_a` for all `a, b`. Let `ρ` be a
`𝔤𝔩_n(ℂ)`-module with a nonzero vector `w₀` killed by the `E_ab` with `c b < c a` and of weight
`w - ρ_c`, and let `v` be a highest weight vector of weight `ν` for the order `c` in a
finite-dimensional module `ξ`. If the centre of `U(𝔤𝔩_n(ℂ))` acts on `w₀` and `v` by the same
scalars, then `w = ν + ρ_c`. -/
theorem eq_add_gradingRho_of_central {c : Fin n → ℤ} (hc : Function.Injective c)
    {w ν : Fin n → ℂ} (hw : ∀ a b, c b < c a → (w b).re < (w a).re)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W) {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hu : ∀ a b, c b < c a → ρ (harrisRootVector () a b) w₀ = 0)
    (hd : ∀ a, ρ (harrisRootVector () a a) w₀ = (w a - gradingRho c a) • w₀)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V) {v : V}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ : Unit => n) ξ
      (fun _ j => (c j : ℝ)) (fun _ => ν) v)
    (hcent : ∀ z ∈ Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Unit)),
      ∃ s : ℂ, UniversalEnvelopingAlgebra.lift ℂ ξ z v = s • v ∧
        UniversalEnvelopingAlgebra.lift ℂ ρ z w₀ = s • w₀) :
    w = ν + gradingRho c := by
  set ψ := harrisUnitLieEquiv n
  set σ := gradingSortPerm c
  have hs := gradingSortPerm_strictAnti hc
  have hξu : ∀ a b, c b < c a → ξ (harrisRootVector () a b) v = 0 := by
    intro a b hab
    apply hv.2.1
    intro i a' b' h
    cases i
    simp only [harrisRootVector, HarrisUnitaryLieAlgebra.mk, Pi.single_eq_same,
      Matrix.single_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact absurd h (not_le.2 (show (c b : ℝ) < c a by exact_mod_cast hab))
    · rfl
  have hξd : ∀ a, ξ (harrisRootVector () a a) v = ν a • v := by
    intro a
    refine (hv.2.2 (harrisRootVector () a a) ?_).trans ?_
    rotate_left
    · congr 1
      simp [harrisRootVector, HarrisUnitaryLieAlgebra.mk, Matrix.single_apply]
    · intro i a' b' h
      cases i
      simp only [harrisRootVector, HarrisUnitaryLieAlgebra.mk, Pi.single_eq_same,
        Matrix.single_apply]
      split_ifs with h'
      · exact absurd (h'.1.symm.trans h'.2) h
      · rfl
  have key : upperCharacter n (fun p => ν (σ p)) =
      upperCharacter n (fun p => w (σ p) - gradingRho c (σ p)) := by
    ext ζ
    obtain ⟨s, h1, h2⟩ :=
      hcent _ (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping ψ.symm) ζ).2
    rw [LieEnvelopingEquiv.center_apply] at h1 h2
    erw [lift_enveloping_apply] at h1 h2
    have e1 := upperCharacter_action_perm n σ (fun p => ν (σ p))
      (UniversalEnvelopingAlgebra.lift ℂ (ξ.comp ψ.symm.toLieHom)) v
      (fun p q hpq => by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
          harrisUnitLieEquiv_symm_single]
        exact hξu _ _ (hs hpq))
      (fun p => by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
          harrisUnitLieEquiv_symm_single]
        exact hξd _) ζ
    have e2 := upperCharacter_action_perm n σ (fun p => w (σ p) - gradingRho c (σ p))
      (UniversalEnvelopingAlgebra.lift ℂ (ρ.comp ψ.symm.toLieHom)) w₀
      (fun p q hpq => by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
          harrisUnitLieEquiv_symm_single]
        exact hu _ _ (hs hpq))
      (fun p => by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
          harrisUnitLieEquiv_symm_single]
        exact hd _) ζ
    rw [h1] at e1
    rw [h2] at e2
    exact (smul_left_injective ℂ hv.1 e1).symm.trans (smul_left_injective ℂ hw₀ e2)
  have hρσ : ∀ p, gradingRho c (σ p) = Automorphic.ComplexPlaceParameter.rho n p :=
    gradingRho_gradingSortPerm hc
  rw [upperCharacter_eq_iff] at key
  simp only [hρσ, sub_add_cancel] at key
  have heq := eq_of_perm_ofFn_of_strictAnti_re key ?_ ?_
  · funext j
    have hj := congrFun heq (σ.symm j)
    simp only [Equiv.apply_symm_apply] at hj
    rw [Pi.add_apply, ← hj, ← hρσ, Equiv.apply_symm_apply]
  · intro p q hpq
    have hne : σ p ≠ σ q := σ.injective.ne (ne_of_lt hpq)
    obtain ⟨k, hk⟩ := exists_nat_sub_eq_of_single_apply_eq_zero (ξ.comp ψ.symm.toLieHom) hv.1
      (fun a => by
        rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, harrisUnitLieEquiv_symm_single]
        exact hξd a) hne
      (by
        rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, harrisUnitLieEquiv_symm_single]
        exact hξu _ _ (hs hpq))
    have hk' : (ν (σ p)).re - (ν (σ q)).re = k := by
      have := congrArg Complex.re hk
      simpa using this
    have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
    simp only [Automorphic.ComplexPlaceParameter.rho, Complex.add_re, Complex.sub_re,
      Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · intro p q hpq
    exact hw _ _ (hs hpq)


/-! ## The Harish-Chandra parameter of a Harris matrix realization -/

section Parameter

universe h

open Bridge

local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)
local notation "𝔱" => harrisDiagonalCartan n
local notation "Vfin " T:max =>
  (FiniteVectors.subrepresentation
    (harrisMatrixCompactAction n Unit () (HarrisMatrixRealRepresentation.action T))).toSubmodule

/-- A root vector for `𝔱` is a root vector for `𝔱 ∩ 𝔨` of the restricted form. -/
theorem harris_mem_rootSpace_compactPart {α : 𝔱 →ₗ[ℝ] ℂ} {Y : (R₀).complexLieAlgebra}
    (hY : Y ∈ (R₀).rootSpace 𝔱 α) :
    Y ∈ (R₀).rootSpace (𝔱 ⊓ (R₀).realKAlgebra) (α ∘ₗ (R₀).compactPartInclusion 𝔱) := by
  rw [RealReductiveGroup.mem_rootSpace] at hY ⊢
  intro X
  exact hY ((R₀).compactPartInclusion 𝔱 X)

/-- Since `𝔱 ⊆ 𝔨`, the inclusion `𝔱 ∩ 𝔨 → 𝔱` is onto. -/
theorem harris_compactPartInclusion_surjective :
    Function.Surjective ((R₀).compactPartInclusion 𝔱) :=
  RealReductiveGroup.compactPartInclusion_surjective _ (isCompactCartan_harrisDiagonalCartan n).2

/-- The half sum `ρ` commutes with restriction of forms along a surjective linear map. -/
theorem _root_.Langlands.RealReductive.RealReductiveGroup.rho_image_comp {𝔟 𝔥 : Type*}
    [AddCommGroup 𝔟] [Module ℝ 𝔟] [AddCommGroup 𝔥] [Module ℝ 𝔥] {f : 𝔟 →ₗ[ℝ] 𝔥}
    (hf : Function.Surjective f) {Δ : Set (𝔥 →ₗ[ℝ] ℂ)} (hΔ : Δ.Finite) :
    RealReductiveGroup.rho ((· ∘ₗ f) '' Δ) = RealReductiveGroup.rho Δ ∘ₗ f := by
  have hinj : Set.InjOn (· ∘ₗ f) Δ := fun β _ β' _ h =>
    LinearMap.ext fun Z => by
      obtain ⟨X, rfl⟩ := hf Z
      exact LinearMap.congr_fun h X
  have hmap := AddMonoidHom.map_finsum_mem (fun α => α)
    (AddMonoidHom.mk' (fun α : 𝔥 →ₗ[ℝ] ℂ => α ∘ₗ f) fun _ _ => LinearMap.add_comp _ _ _) hΔ
  simp only [AddMonoidHom.mk'_apply] at hmap
  rw [RealReductiveGroup.rho, RealReductiveGroup.rho, LinearMap.smul_comp, hmap,
    finsum_mem_image hinj]

/-- If `𝔥 ⊆ 𝔨`, then `ρ` of the restrictions to `𝔥 ∩ 𝔨` of a finite set `Δ` of forms on `𝔥` is
the restriction of `ρ Δ`. -/
theorem _root_.Langlands.RealReductive.RealReductiveGroup.rho_image_compactPartInclusion_apply
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : 𝔥 ≤ R.realKAlgebra) {Δ : Set (𝔥 →ₗ[ℝ] ℂ)} (hΔ : Δ.Finite)
    (X : (𝔥 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra)) :
    RealReductiveGroup.rho ((· ∘ₗ R.compactPartInclusion 𝔥) '' Δ) X =
      RealReductiveGroup.rho Δ (R.compactPartInclusion 𝔥 X) :=
  LinearMap.congr_fun
    (RealReductiveGroup.rho_image_comp (R.compactPartInclusion_surjective h) hΔ) X

/-- The roots of `𝔱` positive on the diagonal form of `w` are the `e_a - e_b` with `c b < c a`, for
a grading `c` ordered like `Re w`. -/
theorem harris_positiveRootsOfForm_eq {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re) :
    (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) =
      (fun p : Fin n × Fin n => harrisDiagonalRoot n p.1 p.2) ''
        ↑(Finset.univ.filter fun p : Fin n × Fin n => c p.2 < c p.1) := by
  ext α
  rw [mem_positiveRootsOfForm_harrisDiagonalForm]
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    Prod.exists, hcw]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, rfl⟩

/-- The roots of `𝔱` positive on a diagonal form are finitely many. -/
theorem harris_positiveRootsOfForm_finite (w : Fin n → ℂ) :
    ((R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)).Finite := by
  rw [positiveRootsOfForm_harrisDiagonalForm]
  exact (Finset.finite_toSet _).image _

/-- `ρ` of the roots positive on the diagonal form of `w` is the diagonal form of `ρ_c`, for an
injective grading `c` ordered like `Re w`. -/
theorem harris_rho_positiveRootsOfForm {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re) :
    RealReductiveGroup.rho ((R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)) =
      harrisDiagonalForm n (gradingRho c) := by
  rw [harris_positiveRootsOfForm_eq hcw, rho_image_harrisDiagonalRoot n _ fun p hp => ?_]
  · rfl
  · intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [h] at hp
    exact lt_irrefl _ hp

set_option maxHeartbeats 1600000 in
/-- At the element of `𝔱 ∩ 𝔨` over `diag(i e_a)`, the restricted parameter minus `ρ` of the
restricted positive roots is `(w_a - (ρ_c)_a) i`. -/
theorem harris_parameter_sub_rho_apply {w : Fin n → ℂ} {c : Fin n → ℤ}
    (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re) (a : Fin n)
    (X : (𝔱 ⊓ (R₀).realKAlgebra : LieSubalgebra ℝ (R₀).lieAlgebra))
    (hX : (R₀).compactPartInclusion 𝔱 X = harrisDiagonalElement n (Pi.single a 1)) :
    (harrisDiagonalForm n w ∘ₗ (R₀).compactPartInclusion 𝔱) X -
        RealReductiveGroup.rho ((· ∘ₗ (R₀).compactPartInclusion 𝔱) ''
          (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w)) X =
      (w a - gradingRho c a) * Complex.I := by
  have hr := LinearMap.congr_fun (harris_rho_positiveRootsOfForm (n := n) hcw)
    (harrisDiagonalElement n (Pi.single a 1))
  rw [LinearMap.comp_apply, RealReductiveGroup.rho_image_compactPartInclusion_apply _
    (isCompactCartan_harrisDiagonalCartan n).2 (harris_positiveRootsOfForm_finite w) X, hX, hr,
    harrisDiagonalForm_element, harrisDiagonalForm_element,
    Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
    Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp only [Pi.single_eq_same, Complex.ofReal_one]
  ring

/-- `diag(i e_a)` goes to `i E_aa` in `𝔤𝔩_n(ℂ)`. -/
theorem harrisZeroLieHom_one_tmul_harrisDiagonalElement_single (a : Fin n) :
    harrisZeroLieHom n ((1 : ℂ) ⊗ₜ[ℝ]
        ((harrisDiagonalElement n (Pi.single a 1) : 𝔱) : (R₀).lieAlgebra)) =
      Complex.I • harrisRootVector () a a := by
  rw [harrisZeroLieHom_one_tmul]
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  cases i
  show harrisDiagonalMatrix n (harrisDiagonalElement n (Pi.single a 1)) = _
  rw [harrisDiagonalMatrix_element, HarrisUnitaryLieAlgebra.matrices_smul, harrisRootVector,
    HarrisUnitaryLieAlgebra.matrices_mk, Pi.smul_apply, Pi.single_eq_same]
  ext p q
  rw [Matrix.smul_apply, Matrix.single_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq]
    by_cases hpa : p = a
    · subst hpa
      simp
    · rw [Pi.single_eq_of_ne hpa, ite_eq_right fun h => hpa h.1.symm]
      simp
  · rw [Matrix.diagonal_apply_ne _ hpq, ite_eq_right fun h => hpq (h.1.symm.trans h.2), smul_zero]

/-- `E_aa` corresponds to `-i ⊗ diag(i e_a)` in `𝔤_ℂ`. -/
theorem harrisZeroLieEquiv_symm_harrisRootVector_self (a : Fin n) :
    (harrisZeroLieEquiv n).symm (harrisRootVector () a a) =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ]
        ((harrisDiagonalElement n (Pi.single a 1) : 𝔱) : (R₀).lieAlgebra)) := by
  have h : harrisZeroLieEquiv n ((-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ]
      ((harrisDiagonalElement n (Pi.single a 1) : 𝔱) : (R₀).lieAlgebra))) =
        harrisRootVector () a a := by
    simp only [map_smul, harrisZeroLieEquiv_apply,
      harrisZeroLieHom_one_tmul_harrisDiagonalElement_single, smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
  rw [← h, LieEquiv.symm_apply_apply]

set_option maxHeartbeats 1600000 in
/-- Through `𝔤_ℂ ≅ 𝔤𝔩_n(ℂ)`, the enveloping action on the Harish-Chandra module is that of `T`,
conjugated by the identification of the Harish-Chandra space with the finite vectors. -/
theorem lift_harrisZeroLieAction_comp_symm (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    UniversalEnvelopingAlgebra.lift ℂ
        ((harrisZeroLieAction T).comp (harrisZeroLieEquiv n).symm.toLieHom) =
      ((harrisZeroHarishChandraEquiv T).symm.conjAlgEquiv ℂ).toAlgHom.comp
        (UniversalEnvelopingAlgebra.lift ℂ T.lie) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun Y => ?_
  change UniversalEnvelopingAlgebra.lift ℂ _ (UniversalEnvelopingAlgebra.ι ℂ Y) =
    (harrisZeroHarishChandraEquiv T).symm.conjAlgEquiv ℂ
      (UniversalEnvelopingAlgebra.lift ℂ T.lie (UniversalEnvelopingAlgebra.ι ℂ Y))
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LieHom.comp_apply, coe_harrisZeroLieAction_apply, LieEquiv.coe_toLieHom,
    ← harrisZeroLieEquiv_apply, LieEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply]
  rfl

set_option maxHeartbeats 1600000 in
open Langlands.Algebra Bridge in
/-- If the centre of `U(𝔤_ℂ)` acts on the Harish-Chandra module of `T` by `χ`, and a central `z`
of `U(𝔤𝔩_n(ℂ))` acts on the finite vectors of `T` by `s`, then `χ` takes the value `s` at the
element corresponding to `z`. -/
theorem apply_center_enveloping_harrisZeroLieEquiv_symm
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) [Nontrivial (Vfin T)]
    (χ : (R₀).envelopingCenter →ₐ[ℂ] ℂ)
    (hT : ∀ z : (R₀).envelopingCenter,
      Langlands.Archimedean.envelopingAction (harrisZeroLieAction T) z =
        algebraMap ℂ (Module.End ℂ _) (χ z))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Unit)))
    {s : ℂ} (hs : UniversalEnvelopingAlgebra.lift ℂ T.lie z = s • 1) :
    χ (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (harrisZeroLieEquiv n).symm) z) =
      s := by
  have h3 := hT (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping
    (harrisZeroLieEquiv n).symm) z)
  change UniversalEnvelopingAlgebra.lift ℂ (harrisZeroLieAction T)
    (LieEnvelopingEquiv.enveloping (harrisZeroLieEquiv n).symm z) = _ at h3
  rw [lift_enveloping_apply, lift_harrisZeroLieAction_comp_symm, AlgHom.comp_apply, hs] at h3
  obtain ⟨x, hx⟩ := exists_ne (0 : Vfin T)
  have h4 := LinearMap.congr_fun h3 ((harrisZeroHarishChandraEquiv T).symm x)
  simp only [Module.algebraMap_end_apply, map_smul, map_one, LinearMap.smul_apply,
    Module.End.one_apply] at h4
  exact smul_left_injective ℂ ((harrisZeroHarishChandraEquiv T).symm.map_ne_zero_iff.2 hx) h4.symm

open Langlands.Algebra Bridge in
/-- **The Harish-Chandra parameter of a Harris matrix realization in coordinates.** Let `T` have
nonzero finite vectors, and let `χ` be the infinitesimal character of the diagonal form of `w`
(for the positive roots of that form), by which the centre of `U(𝔤_ℂ)` acts on the
Harish-Chandra module of `T`. Let `ξ` be a finite-dimensional module of `∏_{Unit} 𝔤𝔩_n(ℂ)` with
the infinitesimal character of `T`, `c` an injective grading ordered like `Re w`, and `v` a
highest weight vector of `ξ` of weight `ν` for the order of `c`. Then `w = ν + ρ_c`. -/
theorem harrisDiagonalForm_eq_add_gradingRho (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    [Nontrivial (Vfin T)] (w : Fin n → ℂ) (χ : (R₀).envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : (R₀).IsInfinitesimalCharacterOfParameter 𝔱
      ((· ∘ₗ (R₀).compactPartInclusion 𝔱) '' (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w))
      (harrisDiagonalForm n w ∘ₗ (R₀).compactPartInclusion 𝔱) 0 χ)
    (hT : ∀ z : (R₀).envelopingCenter,
      Langlands.Archimedean.envelopingAction (harrisZeroLieAction T) z =
        algebraMap ℂ (Module.End ℂ _) (χ z))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hξ : HasCommonInfinitesimalCharacter ξ T.lie)
    {c : Fin n → ℤ} (hc : Function.Injective c) (hcw : ∀ a b, c b < c a ↔ (w b).re < (w a).re)
    {v : V} {ν : Fin n → ℂ}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ : Unit => n) ξ
      (fun _ j => (c j : ℝ)) (fun _ => ν) v) :
    w = ν + gradingRho c := by
  obtain ⟨-, -, W, _, _, ρ, w₀, hw₀, hroot, hcart, -, hcent⟩ := hχ
  refine eq_add_gradingRho_of_central hc (fun a b h => (hcw a b).1 h)
    (ρ.comp (harrisZeroLieEquiv n).symm.toLieHom) hw₀ ?_ ?_ ξ hv ?_
  · intro a b hab
    have hne : a ≠ b := fun h => lt_irrefl _ (h ▸ hab)
    have hα : harrisDiagonalRoot n a b ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) :=
      (mem_positiveRootsOfForm_harrisDiagonalForm n w _).2 ⟨a, b, (hcw a b).1 hab, rfl⟩
    refine hroot _ ⟨_, hα, rfl⟩ _ (harris_mem_rootSpace_compactPart ?_)
    rw [mem_rootSpace_harrisDiagonalRoot_iff n hne]
    exact ⟨1, by rw [one_smul]; exact (harrisZeroLieEquiv n).apply_symm_apply _⟩
  · intro a
    obtain ⟨X, hX⟩ := harris_compactPartInclusion_surjective (n := n)
      (harrisDiagonalElement n (Pi.single a 1))
    have hXv : (X : (R₀).lieAlgebra) =
        ((harrisDiagonalElement n (Pi.single a 1) : 𝔱) : (R₀).lieAlgebra) :=
      congrArg Subtype.val hX
    show ρ ((harrisZeroLieEquiv n).symm (harrisRootVector () a a)) w₀ = _
    rw [harrisZeroLieEquiv_symm_harrisRootVector_self, ← hXv]
    simp only [map_smul, LinearMap.smul_apply]
    rw [hcart X, smul_smul, harris_parameter_sub_rho_apply hcw a X hX]
    congr 1
    linear_combination (-(w a - gradingRho c a)) * Complex.I_mul_I
  · intro z hz
    obtain ⟨s, h1, h2⟩ := hξ ⟨z, hz⟩
    refine ⟨s, ?_, ?_⟩
    · rw [h1]
      simp
    · rw [← lift_enveloping_apply]
      exact (hcent (LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping
        (harrisZeroLieEquiv n).symm) ⟨z, hz⟩)).trans
        (by rw [apply_center_enveloping_harrisZeroLieEquiv_symm T χ hT ⟨z, hz⟩ h2])

end Parameter

end Langlands.RealReductive
