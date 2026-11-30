import Langlands.Representation.Hecke.DoubleCoset
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Langlands.Representation.Unitary.CommutingFixedVector
import Langlands.Representation.Unitary.SelfAdjointCommutant

/-! # Hecke characters on the fixed vectors of an irreducible unitary subrepresentation

Let `G` be a Hausdorff topological group with a Haar measure `μ` and a compact open subgroup `K`,
let `σ` be a representation of a group `A` on a complex Hilbert space `E` by maps preserving the
inner product, and let `ι : G →* A` be such that every element of `A` is a product `b * ι g`
with `b` commuting with the image of `ι`. If the Hecke corner algebra of `K`-bi-invariant
test functions on `G` is commutative, and an irreducible closed `σ`-invariant subspace `P`
contains a nonzero `K`-fixed vector, then the corner algebra acts on the `K`-fixed vectors of
`P` through a single character (`exists_cornerCharacter_of_isIrreducibleSubrepresentation`).

The proof applies Schur's lemma for a set of bounded operators closed under adjoints
(`Langlands.Analysis.exists_eq_scalar_of_commute_of_star_mem`) on the Hilbert space
`P^K` of `K`-fixed vectors of `P`, to the set made of the double-coset operators, the
restrictions of the operators `σ b` for `b` commuting with the image of `ι`, and their
adjoints. The adjoint of the operator of the double coset `K g K` is a positive real multiple
of the operator of `K g⁻¹ K` (`star_fixedCornerOperator_doubleCoset`), and a closed subspace of
`P^K` invariant under these operators is `0` or `P^K` (`fixedIn_irreducible`). The commutativity
hypothesis is the one that Getz–Hahn, *An Introduction to Automorphic Representations*,
Theorem 5.5.2, states for spherical Hecke algebras; Schur's lemma follows Folland, *A Course in
Abstract Harmonic Analysis*, Theorem 3.5(a). The paired Markdown gives the argument. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Hecke

section Integrals

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : Representation ℂ G E)

/-- The vector of the smooth part of `ρ` fixed by `K` defined by a `K`-fixed vector `v`. -/
def toSmoothFixed (v : E) (hv : ∀ k ∈ (K : Set G), ρ k v = v) :
    fixedVectors (smoothPart ρ) K.toSubgroup :=
  ⟨⟨v, ⟨K, fun k => hv k k.2⟩⟩, fun k => Subtype.ext (hv k k.2)⟩

omit [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem coe_toSmoothFixed (v : E) (hv : ∀ k ∈ (K : Set G), ρ k v = v) :
    ((toSmoothFixed K ρ v hv : smoothVectors ρ) : E) = v := rfl

omit [MeasurableSpace G] [BorelSpace G] in
/-- The vector of `E` underlying a `K`-fixed vector of the smooth part of `ρ` is fixed by `K`. -/
theorem smoothFixed_fixed (x : fixedVectors (smoothPart ρ) K.toSubgroup) (k : G)
    (hk : k ∈ (K : Set G)) : ρ k ((x : smoothVectors ρ) : E) = ((x : smoothVectors ρ) : E) :=
  congrArg Subtype.val (x.2 ⟨k, hk⟩)

/-- The corner action on the smooth part, paired with a vector `y`: the pairing of `y` with the
action of `f` on `x` is the integral of `f g` times the pairing of `y` with `ρ g x`. -/
theorem inner_cornerAction_smoothPart (f : HeckeAlgebra.Corner μ K hK)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) (y : E) :
    ⟪y, ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f x :
      smoothVectors ρ) : E)⟫_ℂ =
      ∫ g, f g * ⟪y, ρ g ((x : smoothVectors ρ) : E)⟫_ℂ ∂μ :=
  integratedAction_dual μ (smoothPart ρ) (isSmooth_smoothPart ρ) _ (x : smoothVectors ρ)
    ((innerₛₗ ℂ y).comp (smoothVectors ρ).subtype)

/-- An element of the corner algebra is an integrable function. -/
theorem corner_integrable (f : HeckeAlgebra.Corner μ K hK) : Integrable (fun g => f g) μ :=
  (HarmonicAnalysis.SchwartzBruhat.continuous
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f))).integrable_of_hasCompactSupport
    (HarmonicAnalysis.SchwartzBruhat.hasCompactSupport _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A representation preserving the inner product preserves norms. -/
theorem norm_map_of_inner_map_map (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (v : E) : ‖ρ g v‖ = ‖v‖ :=
  (LinearMap.isometryOfInner (ρ g) (hρ g)).norm_map v

/-- For a representation preserving the inner product, the corner action of `f` on the smooth
part has norm at most the `L¹` norm of `f`. -/
theorem norm_cornerAction_smoothPart_le
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (f : HeckeAlgebra.Corner μ K hK)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    ‖((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f x : smoothVectors ρ) : E)‖ ≤
      (∫ g, ‖f g‖ ∂μ) * ‖((x : smoothVectors ρ) : E)‖ := by
  set z : E := ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f x :
    smoothVectors ρ) : E)
  set v : E := ((x : smoothVectors ρ) : E)
  have hint := (corner_integrable μ K hK f).norm
  have hbound : ‖⟪z, z⟫_ℂ‖ ≤ (∫ g, ‖f g‖ ∂μ) * ‖v‖ * ‖z‖ := by
    rw [inner_cornerAction_smoothPart]
    calc ‖∫ g, f g * ⟪z, ρ g v⟫_ℂ ∂μ‖ ≤ ∫ g, ‖f g‖ * (‖z‖ * ‖v‖) ∂μ := by
          refine norm_integral_le_of_norm_le (hint.mul_const _) (Filter.Eventually.of_forall ?_)
          intro g
          rw [norm_mul]
          gcongr
          calc ‖⟪z, ρ g v⟫_ℂ‖ ≤ ‖z‖ * ‖ρ g v‖ := norm_inner_le_norm _ _
            _ = ‖z‖ * ‖v‖ := by rw [norm_map_of_inner_map_map ρ hρ]
      _ = (∫ g, ‖f g‖ ∂μ) * ‖v‖ * ‖z‖ := by
          rw [integral_mul_const]
          ring
  have hzz : ‖⟪z, z⟫_ℂ‖ = ‖z‖ ^ 2 := by
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
  rw [hzz] at hbound
  have hC : 0 ≤ ∫ g, ‖f g‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hC (norm_nonneg _)
  · nlinarith

/-- The corner action on the smooth part preserves a closed `ρ`-invariant subspace. -/
theorem cornerAction_smoothPart_mem [CompleteSpace E] {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    (f : HeckeAlgebra.Corner μ K hK) (x : fixedVectors (smoothPart ρ) K.toSubgroup)
    (hx : ((x : smoothVectors ρ) : E) ∈ P) :
    ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f x : smoothVectors ρ) : E) ∈
      P := by
  have : CompleteSpace P := hPc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal P, Submodule.mem_orthogonal]
  intro y hy
  rw [inner_cornerAction_smoothPart]
  have h0 : ∀ g, f g * ⟪y, ρ g ((x : smoothVectors ρ) : E)⟫_ℂ = 0 := fun g => by
    rw [Submodule.inner_left_of_mem_orthogonal (hPinv g _ hx) hy, mul_zero]
  simp only [h0, integral_zero]

variable [T2Space G]

omit [BorelSpace G] [T2Space G] in
include hK in
/-- The double coset `K g K` has positive finite Haar measure. -/
theorem measureReal_doubleCosetSet_pos (g : G) :
    0 < μ.real (TestFunction.doubleCosetSet K g) := by
  have hmem : g ∈ TestFunction.doubleCosetSet K g :=
    (TestFunction.mem_doubleCosetSet K g g).mpr ⟨1, K.one_mem, 1, K.one_mem, by simp⟩
  exact ENNReal.toReal_pos
    ((TestFunction.isOpen_doubleCosetSet K g).measure_pos μ ⟨g, hmem⟩).ne'
    (TestFunction.isCompact_doubleCosetSet K hK g).measure_lt_top.ne

/-- **The double-coset operator paired with a `K`-fixed vector.** For a representation preserving
the inner product and a `K`-fixed vector `y`, the pairing of `y` with the action of the double
coset element of `K g K` on `x` is `μ(K)⁻¹ μ(K g K)` times the pairing of `y` with `ρ g x`. -/
theorem inner_cornerAction_doubleCoset
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (g : G)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) {y : E}
    (hy : ∀ k ∈ (K : Set G), ρ k y = y) :
    ⟪y, ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK
      (HeckeAlgebra.Corner.doubleCoset K hK μ g) x : smoothVectors ρ) : E)⟫_ℂ =
      (((μ.real (K : Set G))⁻¹ * μ.real (TestFunction.doubleCosetSet K g) : ℝ) : ℂ) *
        ⟪y, ρ g ((x : smoothVectors ρ) : E)⟫_ℂ := by
  set v : E := ((x : smoothVectors ρ) : E)
  have hv : ∀ k ∈ (K : Set G), ρ k v = v := smoothFixed_fixed K ρ x
  rw [inner_cornerAction_smoothPart]
  have hcongr : (fun h => HeckeAlgebra.Corner.doubleCoset K hK μ g h * ⟪y, ρ h v⟫_ℂ) =
      (TestFunction.doubleCosetSet K g).indicator
        (fun _ => ((μ.real (K : Set G) : ℂ))⁻¹ * ⟪y, ρ g v⟫_ℂ) := by
    funext h
    rw [HeckeAlgebra.Corner.doubleCoset_apply]
    by_cases hh : h ∈ TestFunction.doubleCosetSet K g
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, mul_one]
      obtain ⟨a, ha, b, hb, rfl⟩ := (TestFunction.mem_doubleCosetSet K g h).mp hh
      have hya : ρ a⁻¹ y = y := hy _ (K.inv_mem ha)
      congr 1
      simp only [map_mul, Module.End.mul_apply]
      rw [hv b hb]
      calc ⟪y, ρ a (ρ g v)⟫_ℂ = ⟪ρ a (ρ a⁻¹ y), ρ a (ρ g v)⟫_ℂ := by
            rw [Representation.self_inv_apply]
        _ = ⟪y, ρ g v⟫_ℂ := by rw [hρ, hya]
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, mul_zero, zero_mul]
  change ∫ h, HeckeAlgebra.Corner.doubleCoset K hK μ g h * ⟪y, ρ h v⟫_ℂ ∂μ = _
  rw [hcongr, integral_indicator_const _ (TestFunction.isOpen_doubleCosetSet K g).measurableSet,
    Complex.real_smul]
  push_cast
  ring

end Integrals

section Operators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Langlands.Analysis

/-- A `K`-fixed vector of a subspace `P`, as a `K`-fixed vector of the smooth part of `ρ`. -/
def fixedInToSmoothFixed (ρ : Representation ℂ G E) (P : Submodule ℂ E) :
    fixedIn ρ P (K : Set G) →ₗ[ℂ] fixedVectors (smoothPart ρ) K.toSubgroup where
  toFun v := toSmoothFixed K ρ v v.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
@[simp] theorem coe_fixedInToSmoothFixed (ρ : Representation ℂ G E) (P : Submodule ℂ E)
    (v : fixedIn ρ P (K : Set G)) :
    ((fixedInToSmoothFixed K ρ P v : smoothVectors ρ) : E) = v := rfl

/-- The corner algebra acting on the Hilbert space of `K`-fixed vectors of a closed invariant
subspace `P`, by bounded operators. -/
def fixedCornerOperator (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    (f : HeckeAlgebra.Corner μ K hK) :
    fixedIn ρ P (K : Set G) →L[ℂ] fixedIn ρ P (K : Set G) :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict (fixedIn ρ P (K : Set G))
      ((smoothVectors ρ).subtype ∘ₗ (fixedVectors (smoothPart ρ) K.toSubgroup).subtype ∘ₗ
        cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f ∘ₗ
          fixedInToSmoothFixed K ρ P)
      (fun v => ⟨cornerAction_smoothPart_mem μ K hK ρ hPc hPinv f _ v.2.1,
        fun k hk => smoothFixed_fixed K ρ (cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ)
          K hK f (fixedInToSmoothFixed K ρ P v)) k hk⟩))
    (∫ g, ‖f g‖ ∂μ)
    (fun _ => norm_cornerAction_smoothPart_le μ K hK ρ hρ f _)

@[simp] theorem coe_fixedCornerOperator_apply (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    (f : HeckeAlgebra.Corner μ K hK) (v : fixedIn ρ P (K : Set G)) :
    ((fixedCornerOperator μ K hK ρ hρ hPc hPinv f v : fixedIn ρ P (K : Set G)) : E) =
      ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f
        (fixedInToSmoothFixed K ρ P v) : smoothVectors ρ) : E) := rfl

theorem fixedInToSmoothFixed_fixedCornerOperator (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    (f : HeckeAlgebra.Corner μ K hK) (v : fixedIn ρ P (K : Set G)) :
    fixedInToSmoothFixed K ρ P (fixedCornerOperator μ K hK ρ hρ hPc hPinv f v) =
      cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK f
        (fixedInToSmoothFixed K ρ P v) :=
  Subtype.ext (Subtype.ext rfl)

/-- The operators of the corner algebra on `P^K` multiply as the corner algebra does. -/
theorem fixedCornerOperator_mul (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    (f₁ f₂ : HeckeAlgebra.Corner μ K hK) :
    fixedCornerOperator μ K hK ρ hρ hPc hPinv (f₁ * f₂) =
      fixedCornerOperator μ K hK ρ hρ hPc hPinv f₁ *
        fixedCornerOperator μ K hK ρ hρ hPc hPinv f₂ := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [mul_apply_eq_comp, coe_fixedCornerOperator_apply, coe_fixedCornerOperator_apply,
    fixedInToSmoothFixed_fixedCornerOperator, map_mul, Module.End.mul_apply]

variable [T2Space G]

/-- **The adjoint of a double-coset operator.** On the Hilbert space `P^K`, the adjoint of the
operator of the double coset `K g K` is `μ(K g K) / μ(K g⁻¹ K)` times the operator of the double
coset `K g⁻¹ K`. -/
theorem star_fixedCornerOperator_doubleCoset (ρ : Representation ℂ G E)
    (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
    [CompleteSpace (fixedIn ρ P (K : Set G))] (g : G) :
    star (fixedCornerOperator μ K hK ρ hρ hPc hPinv (HeckeAlgebra.Corner.doubleCoset K hK μ g)) =
      ((μ.real (TestFunction.doubleCosetSet K g) /
          μ.real (TestFunction.doubleCosetSet K g⁻¹) : ℝ) : ℂ) •
        fixedCornerOperator μ K hK ρ hρ hPc hPinv (HeckeAlgebra.Corner.doubleCoset K hK μ g⁻¹) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hinv : ⟪ρ g⁻¹ (x : E), (y : E)⟫_ℂ = ⟪(x : E), ρ g (y : E)⟫_ℂ := by
    rw [← hρ g (ρ g⁻¹ (x : E)) y, Representation.self_inv_apply]
  have hL : ⟪((fixedCornerOperator μ K hK ρ hρ hPc hPinv
      (HeckeAlgebra.Corner.doubleCoset K hK μ g⁻¹) x : fixedIn ρ P (K : Set G)) : E), (y : E)⟫_ℂ =
      (((μ.real (K : Set G))⁻¹ * μ.real (TestFunction.doubleCosetSet K g⁻¹) : ℝ) : ℂ) *
        ⟪(x : E), ρ g (y : E)⟫_ℂ := by
    rw [← inner_conj_symm _ (y : E), coe_fixedCornerOperator_apply,
      inner_cornerAction_doubleCoset μ K hK ρ hρ g⁻¹ _ y.2.2, coe_fixedInToSmoothFixed, map_mul,
      Complex.conj_ofReal, inner_conj_symm, hinv]
  have hR : ⟪(x : E), ((fixedCornerOperator μ K hK ρ hρ hPc hPinv
      (HeckeAlgebra.Corner.doubleCoset K hK μ g) y : fixedIn ρ P (K : Set G)) : E)⟫_ℂ =
      (((μ.real (K : Set G))⁻¹ * μ.real (TestFunction.doubleCosetSet K g) : ℝ) : ℂ) *
        ⟪(x : E), ρ g (y : E)⟫_ℂ := by
    rw [coe_fixedCornerOperator_apply, inner_cornerAction_doubleCoset μ K hK ρ hρ g _ x.2.2,
      coe_fixedInToSmoothFixed]
  rw [smul_apply, inner_smul_left, Submodule.coe_inner, Submodule.coe_inner,
    hL, hR, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  have hpos := measureReal_doubleCosetSet_pos μ K hK g⁻¹
  congr 2
  field_simp

end Operators

section Translations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Type*} [Group A] (σ : Representation ℂ A E) (ι : G →* A)

open Langlands.Analysis

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace E] in
/-- For `b` commuting with the image of `ι`, the operator `σ b` commutes with every `σ (ι g)`. -/
theorem apply_comm_of_commute {b : A} (hb : ∀ g : G, Commute b (ι g)) (g : G) (z : E) :
    σ (ι g) (σ b z) = σ b (σ (ι g) z) := by
  rw [← Module.End.mul_apply (σ (ι g)) (σ b), ← map_mul, ← (hb g).eq, map_mul,
    Module.End.mul_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace E] in
/-- For a representation preserving the inner product, the adjoint of `σ a` is `σ a⁻¹`. -/
theorem inner_apply_right_eq (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) (a : A)
    (y z : E) : ⟪y, σ a z⟫_ℂ = ⟪σ a⁻¹ y, z⟫_ℂ := by
  rw [← hσ a (σ a⁻¹ y) z, Representation.self_inv_apply]

/-- For `b` commuting with the image of `ι`, the restriction of `σ b` to the `K`-fixed vectors of
a `σ`-invariant subspace `P`, as a bounded operator. -/
def fixedTranslate (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPinv : ∀ (a : A), ∀ x ∈ P, σ a x ∈ P) (b : A) (hb : ∀ g : G, Commute b (ι g)) :
    fixedIn (σ.comp ι) P (K : Set G) →L[ℂ] fixedIn (σ.comp ι) P (K : Set G) :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict (fixedIn (σ.comp ι) P (K : Set G))
      ((σ b).comp (fixedIn (σ.comp ι) P (K : Set G)).subtype)
      (fun v => ⟨hPinv b _ v.2.1, fun k hk => by
        have hv : σ (ι k) (v : E) = v := v.2.2 k hk
        change σ (ι k) (σ b v) = σ b v
        rw [apply_comm_of_commute σ ι hb, hv]⟩))
    1
    (fun v => by
      rw [one_mul]
      exact (norm_map_of_inner_map_map σ hσ b v).le)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
@[simp] theorem coe_fixedTranslate_apply
    (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPinv : ∀ (a : A), ∀ x ∈ P, σ a x ∈ P) (b : A) (hb : ∀ g : G, Commute b (ι g))
    (v : fixedIn (σ.comp ι) P (K : Set G)) :
    ((fixedTranslate K σ ι hσ hPinv b hb v : fixedIn (σ.comp ι) P (K : Set G)) : E) =
      σ b (v : E) := rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
/-- The adjoint of the restriction of `σ b` to `P^K` is the restriction of `σ b⁻¹`. -/
theorem star_fixedTranslate
    (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPinv : ∀ (a : A), ∀ x ∈ P, σ a x ∈ P) [CompleteSpace (fixedIn (σ.comp ι) P (K : Set G))]
    (b : A) (hb : ∀ g : G, Commute b (ι g)) :
    star (fixedTranslate K σ ι hσ hPinv b hb) =
      fixedTranslate K σ ι hσ hPinv b⁻¹ (fun g => (hb g).inv_left) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_fixedTranslate_apply, coe_fixedTranslate_apply,
    inner_apply_right_eq σ hσ b]

/-- The operators of the corner algebra on `P^K` commute with the restrictions of the operators
`σ b`, for `b` commuting with the image of `ι`. -/
theorem fixedCornerOperator_commute_fixedTranslate
    (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ) {P : Submodule ℂ E}
    (hPc : IsClosed (P : Set E)) (hPinv : ∀ (a : A), ∀ x ∈ P, σ a x ∈ P)
    (f : HeckeAlgebra.Corner μ K hK) (b : A) (hb : ∀ g : G, Commute b (ι g)) :
    Commute
      (fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc (fun g => hPinv (ι g)) f)
      (fixedTranslate K σ ι hσ hPinv b hb) := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext (ext_inner_left ℂ fun y => ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_fixedCornerOperator_apply,
    coe_fixedTranslate_apply, inner_apply_right_eq σ hσ b, coe_fixedCornerOperator_apply,
    inner_cornerAction_smoothPart, inner_cornerAction_smoothPart]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f g * ⟪y, σ (ι g) (σ b (v : E))⟫_ℂ = f g * ⟪σ b⁻¹ y, σ (ι g) (v : E)⟫_ℂ
  rw [apply_comm_of_commute σ ι hb, inner_apply_right_eq σ hσ b]

end Translations

section Character

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Type*} [Group A] (σ : Representation ℂ A E) (ι : G →* A)

open Langlands.Analysis

/-- **Closed invariant subspaces of the `K`-fixed space.**
Suppose that every element of `A` is a product `b * ι g` with `b` commuting with the image of
`ι`, and that `P` is a closed `σ`-invariant subspace with no closed `σ`-invariant subspace other
than `0` and `P`. Then a closed subspace of `P^K` invariant under the double-coset operators and
under the restrictions of the operators `σ b`, for `b` commuting with the image of `ι`, is `0` or
`P^K`. -/
theorem fixedIn_irreducible (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hgen : ∀ a : A, ∃ b : A, (∀ g : G, Commute b (ι g)) ∧ ∃ g : G, a = b * ι g)
    {P : Submodule ℂ E} (hPc : IsClosed (P : Set E)) (hPinv : ∀ (a : A), ∀ x ∈ P, σ a x ∈ P)
    (hPirr : ∀ W : Submodule ℂ E, W ≤ P → IsClosed (W : Set E) →
      (∀ (a : A), ∀ x ∈ W, σ a x ∈ W) → W = ⊥ ∨ W = P)
    [CompleteSpace (fixedIn (σ.comp ι) P (K : Set G))]
    (W : Submodule ℂ (fixedIn (σ.comp ι) P (K : Set G)))
    (hWc : IsClosed (W : Set (fixedIn (σ.comp ι) P (K : Set G))))
    (hWop : ∀ g : G, ∀ w ∈ W, fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc
      (fun g => hPinv (ι g)) (HeckeAlgebra.Corner.doubleCoset K hK μ g) w ∈ W)
    (hWtr : ∀ (b : A) (hb : ∀ g : G, Commute b (ι g)), ∀ w ∈ W,
      fixedTranslate K σ ι hσ hPinv b hb w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let M : Submodule ℂ E :=
    { carrier := {z | z ∈ P ∧ ∀ (a : A) (u : fixedIn (σ.comp ι) P (K : Set G)), u ∈ Wᗮ →
        ⟪(u : E), σ a z⟫_ℂ = 0}
      add_mem' := fun {z₁ z₂} h₁ h₂ => ⟨P.add_mem h₁.1 h₂.1, fun a u hu => by
        rw [map_add, inner_add_right, h₁.2 a u hu, h₂.2 a u hu, add_zero]⟩
      zero_mem' := ⟨P.zero_mem, fun a u _ => by rw [map_zero, inner_zero_right]⟩
      smul_mem' := fun c z h => ⟨P.smul_mem c h.1, fun a u hu => by
        rw [map_smul, inner_smul_right, h.2 a u hu, mul_zero]⟩ }
  have hmemM : ∀ z : E, z ∈ M ↔ z ∈ P ∧ ∀ (a : A) (u : fixedIn (σ.comp ι) P (K : Set G)),
      u ∈ Wᗮ → ⟪(u : E), σ a z⟫_ℂ = 0 := fun _ => Iff.rfl
  have hMc : IsClosed (M : Set E) := by
    have hset : (M : Set E) = (P : Set E) ∩ ⋂ (a : A), ⋂ (u : Wᗮ),
        {z | ⟪((u : fixedIn (σ.comp ι) P (K : Set G)) : E), σ a z⟫_ℂ = 0} := by
      ext z
      rw [SetLike.mem_coe, hmemM]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun a u => h2 a u u.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun a u hu => h2 a ⟨u, hu⟩⟩
    rw [hset]
    exact hPc.inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner (continuous_of_inner_map_map σ hσ a))
        continuous_const)
  have hMinv : ∀ (a : A), ∀ z ∈ M, σ a z ∈ M := by
    intro a z hz
    rw [hmemM] at hz ⊢
    refine ⟨hPinv a z hz.1, fun a' u hu => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact hz.2 _ u hu
  have hMP : M ≤ P := fun z hz => ((hmemM z).mp hz).1
  have hK0 : 0 < μ.real (K : Set G) := by
    simpa using measureReal_doubleCosetSet_pos μ K hK 1
  have hWM : ∀ w ∈ W, ((w : fixedIn (σ.comp ι) P (K : Set G)) : E) ∈ M := by
    intro w hw
    rw [hmemM]
    refine ⟨w.2.1, fun a u hu => ?_⟩
    obtain ⟨b, hb, g, rfl⟩ := hgen a
    have hu' : fixedTranslate K σ ι hσ hPinv b⁻¹ (fun g => (hb g).inv_left) u ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w' hw'
      have h0 := Submodule.inner_right_of_mem_orthogonal (hWtr b hb w' hw') hu
      rw [Submodule.coe_inner, coe_fixedTranslate_apply] at h0
      rw [Submodule.coe_inner, coe_fixedTranslate_apply, inner_apply_right_eq σ hσ, inv_inv]
      exact h0
    have h1 := Submodule.inner_left_of_mem_orthogonal (hWop g w hw) hu'
    rw [Submodule.coe_inner, coe_fixedCornerOperator_apply,
      inner_cornerAction_doubleCoset μ K hK (σ.comp ι) (fun g => hσ (ι g)) g _
        (fixedTranslate K σ ι hσ hPinv b⁻¹ (fun g => (hb g).inv_left) u).2.2,
      coe_fixedInToSmoothFixed] at h1
    have hc : (((μ.real (K : Set G))⁻¹ * μ.real (TestFunction.doubleCosetSet K g) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (mul_pos (inv_pos.mpr hK0) (measureReal_doubleCosetSet_pos μ K hK g)).ne'
    have h2 := (mul_eq_zero.mp h1).resolve_left hc
    rw [map_mul, Module.End.mul_apply, inner_apply_right_eq σ hσ b]
    exact h2
  rcases hPirr M hMP hMc hMinv with hM | hM
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    have h := hWM w hw
    rw [hM, Submodule.mem_bot] at h
    exact Subtype.ext h
  · right
    have : CompleteSpace W := hWc.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    have hmem : ((u : fixedIn (σ.comp ι) P (K : Set G)) : E) ∈ M := by
      rw [hM]
      exact u.2.1
    have h0 := ((hmemM _).mp hmem).2 1 u hu
    rw [map_one, Module.End.one_apply] at h0
    exact Subtype.ext (inner_self_eq_zero.mp h0)

/-- **The corner character of an irreducible unitary subrepresentation.** Let `σ` be a
representation of `A` on a complex Hilbert space by maps preserving the inner product and
`ι : G →* A` a homomorphism such that every element of `A` is a product `b * ι g` with `b`
commuting with the image of `ι`. Suppose that the corner algebra of `K`-bi-invariant functions is
commutative and that `P` is an irreducible closed `σ`-invariant subspace containing a nonzero vector
fixed by `σ (ι k)` for every `k ∈ K`. Then there is a character `χ` of the corner algebra such
that `P` contains a nonzero `K`-fixed smooth vector of `σ ∘ ι` and every element `f` of the corner
algebra acts on every `K`-fixed smooth vector of `σ ∘ ι` lying in `P` as multiplication by
`χ f`. -/
theorem exists_cornerCharacter_of_isIrreducibleSubrepresentation
    (hσ : ∀ (a : A) (x y : E), ⟪σ a x, σ a y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hgen : ∀ a : A, ∃ b : A, (∀ g : G, Commute b (ι g)) ∧ ∃ g : G, a = b * ι g)
    (hcomm : ∀ f₁ f₂ : HeckeAlgebra.Corner μ K hK, f₁ * f₂ = f₂ * f₁)
    {P : Submodule ℂ E} (hP : Langlands.Analysis.IsIrreducibleSubrepresentation σ P)
    (hx : ∃ x ∈ P, x ≠ 0 ∧ x ∈ fixedVectors (σ.comp ι) K.toSubgroup) :
    ∃ χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ,
      (∃ x : fixedVectors (smoothPart (σ.comp ι)) K.toSubgroup,
        ((x : smoothVectors (σ.comp ι)) : E) ∈ P ∧ x ≠ 0) ∧
      ∀ (f : HeckeAlgebra.Corner μ K hK)
        (x : fixedVectors (smoothPart (σ.comp ι)) K.toSubgroup),
        ((x : smoothVectors (σ.comp ι)) : E) ∈ P →
          cornerAction μ (smoothPart (σ.comp ι)) (isSmooth_smoothPart (σ.comp ι)) K hK f x =
            χ f • x := by
  obtain ⟨hPc, -, hPinv, hPirr⟩ := hP
  obtain ⟨x₀, hx₀P, hx₀, hx₀K⟩ := hx
  have : CompleteSpace (fixedIn (σ.comp ι) P (K : Set G)) :=
    (isClosed_fixedIn (σ.comp ι) (fun g => hσ (ι g)) hPc _).completeSpace_coe
  have hx₀K' : ∀ k ∈ (K : Set G), (σ.comp ι) k x₀ = x₀ := fun k hk => hx₀K ⟨k, hk⟩
  let v₀ : fixedIn (σ.comp ι) P (K : Set G) := ⟨x₀, hx₀P, hx₀K'⟩
  have hv₀ : v₀ ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
  have : Nontrivial (fixedIn (σ.comp ι) P (K : Set G)) := ⟨⟨v₀, 0, hv₀⟩⟩
  let S₀ : Set (fixedIn (σ.comp ι) P (K : Set G) →L[ℂ] fixedIn (σ.comp ι) P (K : Set G)) :=
    Set.range (fun g : G => fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc
      (fun g => hPinv (ι g)) (HeckeAlgebra.Corner.doubleCoset K hK μ g)) ∪
    {T | ∃ (b : A) (hb : ∀ g : G, Commute b (ι g)), T = fixedTranslate K σ ι hσ hPinv b hb}
  let S : Set (fixedIn (σ.comp ι) P (K : Set G) →L[ℂ] fixedIn (σ.comp ι) P (K : Set G)) :=
    {T | T ∈ S₀ ∨ star T ∈ S₀}
  have hS : ∀ a ∈ S, star a ∈ S := by
    rintro a (ha | ha)
    · exact Or.inr ((congrArg (· ∈ S₀) (star_star a)).mpr ha)
    · exact Or.inl ha
  have hirr : ∀ W : Submodule ℂ (fixedIn (σ.comp ι) P (K : Set G)),
      IsClosed (W : Set (fixedIn (σ.comp ι) P (K : Set G))) →
      (∀ a ∈ S, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hWc hW =>
    fixedIn_irreducible μ K hK σ ι hσ hgen hPc hPinv hPirr W hWc
      (fun g w hw => hW _ (Or.inl (Or.inl ⟨g, rfl⟩)) w hw)
      (fun b hb w hw => hW _ (Or.inl (Or.inr ⟨b, hb, rfl⟩)) w hw)
  have hcommS : ∀ f : HeckeAlgebra.Corner μ K hK, ∀ a ∈ S,
      Commute (fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc
        (fun g => hPinv (ι g)) f) a := by
    intro f a ha
    have h0 : ∀ T ∈ S₀, Commute (fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc
        (fun g => hPinv (ι g)) f) T := by
      rintro T (⟨g, rfl⟩ | ⟨b, hb, rfl⟩)
      · change _ * _ = _ * _
        rw [← fixedCornerOperator_mul, ← fixedCornerOperator_mul, hcomm]
      · exact fixedCornerOperator_commute_fixedTranslate μ K hK σ ι hσ hPc hPinv f b hb
    rcases ha with ha | ha
    · exact h0 a ha
    · rcases ha with ⟨g, hg⟩ | ⟨b, hb, hb'⟩
      · have ha' : a = star (fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc
            (fun g => hPinv (ι g)) (HeckeAlgebra.Corner.doubleCoset K hK μ g)) := by
          rw [← star_star a]
          exact congrArg star hg.symm
        rw [ha', star_fixedCornerOperator_doubleCoset]
        refine ContinuousLinearMap.ext fun v => ?_
        have hc := congrArg (fun T => T v) (h0 _ (Or.inl ⟨g⁻¹, rfl⟩)).eq
        simp only [mul_apply_eq_comp] at hc ⊢
        rw [smul_apply, smul_apply, map_smul, hc]
      · have ha' : a = star (fixedTranslate K σ ι hσ hPinv b hb) := by
          rw [← star_star a]
          exact congrArg star hb'
        rw [ha', star_fixedTranslate]
        exact h0 _ (Or.inr ⟨b⁻¹, _, rfl⟩)
  have hscalar : ∀ f : HeckeAlgebra.Corner μ K hK, ∃ c : ℂ,
      fixedCornerOperator μ K hK (σ.comp ι) (fun g => hσ (ι g)) hPc (fun g => hPinv (ι g)) f =
        c • ContinuousLinearMap.id ℂ (fixedIn (σ.comp ι) P (K : Set G)) := fun f =>
    exists_eq_scalar_of_commute_of_star_mem S hS hirr _ (hcommS f)
  choose c hc using hscalar
  have hact : ∀ (f : HeckeAlgebra.Corner μ K hK)
      (x : fixedVectors (smoothPart (σ.comp ι)) K.toSubgroup),
      ((x : smoothVectors (σ.comp ι)) : E) ∈ P →
        cornerAction μ (smoothPart (σ.comp ι)) (isSmooth_smoothPart (σ.comp ι)) K hK f x =
          c f • x := by
    intro f x hxP
    let v : fixedIn (σ.comp ι) P (K : Set G) :=
      ⟨((x : smoothVectors (σ.comp ι)) : E), hxP, smoothFixed_fixed K (σ.comp ι) x⟩
    have hv : fixedInToSmoothFixed K (σ.comp ι) P v = x := Subtype.ext (Subtype.ext rfl)
    have h := congrArg (fun T => ((T v : fixedIn (σ.comp ι) P (K : Set G)) : E)) (hc f)
    rw [coe_fixedCornerOperator_apply, hv] at h
    apply Subtype.ext
    apply Subtype.ext
    rw [h]
    rfl
  let x₀' := toSmoothFixed K (σ.comp ι) x₀ hx₀K'
  have hx₀' : x₀' ≠ 0 := by
    intro h
    apply hx₀
    exact congrArg (fun y : fixedVectors (smoothPart (σ.comp ι)) K.toSubgroup =>
      ((y : smoothVectors (σ.comp ι)) : E)) h
  have hχ : ∀ f, cornerAction μ (smoothPart (σ.comp ι)) (isSmooth_smoothPart (σ.comp ι)) K hK f
      x₀' = c f • x₀' := fun f => hact f x₀' hx₀P
  have hinj : ∀ a b : ℂ, a • x₀' = b • x₀' → a = b := fun a b h => smul_left_injective ℂ hx₀' h
  refine ⟨
    { toFun := c
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }, ⟨x₀', hx₀P, hx₀'⟩, hact⟩
  · apply hinj
    rw [← hχ, map_one, one_smul]
    rfl
  · intro f g
    apply hinj
    rw [← hχ, map_mul, Module.End.mul_apply, hχ g, map_smul, hχ f, smul_smul, mul_comm]
  · apply hinj
    rw [← hχ, map_zero, zero_smul]
    rfl
  · intro f g
    apply hinj
    rw [← hχ, map_add, LinearMap.add_apply, hχ, hχ, add_smul]
  · intro a
    apply hinj
    rw [← hχ, AlgHom.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_self_apply]

end Character

end Langlands.Hecke
