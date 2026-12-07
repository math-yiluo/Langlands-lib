import Langlands.Representation.RealReductive.Basic
import Langlands.Shimura.Unitary.Adelic
import Langlands.Shimura.Unitary.RealPositivity
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Group.Units

/-!
# The real points of a similitude group as a linear real reductive group

Let `A` be a `ℚ`-algebra finite over `ℚ` with an involution `σ`. The real points of the group
of similitudes of `(A, σ)` are the Library's `σ.Points ℝ`: the pairs `(x, ν)` of a unit `x` of
`ℝ ⊗[ℚ] A` and a real unit `ν` with `x σ(x) = ν` (Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties* (1992), §1, printed pp. 654–655, defines this group
for the involution `*` of a simple algebra `D`). A complex homomorphism `h : ℂ → ℝ ⊗[ℚ] A`
compatible with `σ` whose twisted involution `x ↦ h(i)⁻¹ σ(x) h(i)` is positive (Kottwitz's
`h₀`, loc. cit.) realizes `σ.Points ℝ` as a linear real reductive group in the sense of
Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42
(`Langlands.RealReductive.RealReductiveGroup`):

* the ambient real algebra is `SimilitudeAmbient A = (ℝ ⊗[ℚ] A) × ℝ`, with the product of the
  module topology of `ℝ ⊗[ℚ] A` and the topology of `ℝ`, which is its module topology;
* the positive involution is `† = h.twist × id`: `(x, r) ↦ (h(i)⁻¹ σ(x) h(i), r)`;
* `toUnits` sends a similitude `(x, ν)` to the unit `(x, ν)` of `(ℝ ⊗[ℚ] A) × ℝ`;
* the equations are `ℓ(x σ(x)) - r ℓ(1) = 0`, for the real linear functionals `ℓ` on
  `ℝ ⊗[ℚ] A`; their common zero set on units is the image of the similitudes, which is the
  hull.

The Cartan involution is `θ(x, ν) = (h.twist (x⁻¹), ν⁻¹) = (ν⁻¹ h(i)⁻¹ x h(i), ν⁻¹)`
(`similitudeReal_cartan_fst`, `similitudeReal_cartan_fst_eq_smul`, `similitudeReal_cartan_snd`).

`harrisSimilitude D C` specializes the construction to Harris's unitary data `D` with the
signature charts `C`: `σ = D.rationalInvolution` and `h = D.realPositiveKottwitzHom C`. Its
group is the group `D.rationalInvolution.Points ℝ` on which the Library's
`Langlands.Shimura.KottwitzReal.RealRepresentation D C` acts.

Besides the fields of `RealReductiveGroup` and these formulas, the module asserts no property
of these groups; in particular, it does not assert that they are of inner type or have
connected real points, nor that the fixed subgroup of the Cartan involution is compact or
maximal.
-/

noncomputable section

open scoped TensorProduct

universe u v w

namespace Langlands.RealReductive

open Langlands.Shimura

/-! ## The ambient algebra -/

/-- The real algebra `(ℝ ⊗[ℚ] A) × ℝ` in which the real points of the similitude group of an
involution of `A` are realized. It carries the product of the module topology of `ℝ ⊗[ℚ] A`
and the topology of `ℝ`. -/
def SimilitudeAmbient (A : Type w) [Ring A] [Algebra ℚ A] : Type w :=
  (ℝ ⊗[ℚ] A) × ℝ

namespace SimilitudeAmbient

variable {A : Type w} [Ring A] [Algebra ℚ A]

instance : Ring (SimilitudeAmbient A) :=
  inferInstanceAs (Ring ((ℝ ⊗[ℚ] A) × ℝ))

instance : Algebra ℝ (SimilitudeAmbient A) :=
  inferInstanceAs (Algebra ℝ ((ℝ ⊗[ℚ] A) × ℝ))

instance [Module.Finite ℚ A] : FiniteDimensional ℝ (SimilitudeAmbient A) :=
  inferInstanceAs (Module.Finite ℝ ((ℝ ⊗[ℚ] A) × ℝ))

/-- The product of the module topology of `ℝ ⊗[ℚ] A` and the topology of `ℝ`. -/
instance : TopologicalSpace (SimilitudeAmbient A) :=
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  inferInstanceAs (TopologicalSpace ((ℝ ⊗[ℚ] A) × ℝ))

/-- The topology of `SimilitudeAmbient A` is its module topology. -/
instance : IsModuleTopology ℝ (SimilitudeAmbient A) :=
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  haveI : IsModuleTopology ℝ (ℝ ⊗[ℚ] A) := ⟨rfl⟩
  inferInstanceAs (IsModuleTopology ℝ ((ℝ ⊗[ℚ] A) × ℝ))

/-- The projection `(x, r) ↦ x`. -/
def fst : SimilitudeAmbient A →ₐ[ℝ] ℝ ⊗[ℚ] A :=
  AlgHom.fst ℝ (ℝ ⊗[ℚ] A) ℝ

/-- The projection `(x, r) ↦ r`. -/
def snd : SimilitudeAmbient A →ₐ[ℝ] ℝ :=
  AlgHom.snd ℝ (ℝ ⊗[ℚ] A) ℝ

theorem ext_iff {p q : SimilitudeAmbient A} : p = q ↔ fst p = fst q ∧ snd p = snd q :=
  Prod.ext_iff

@[ext] theorem ext {p q : SimilitudeAmbient A} (h₁ : fst p = fst q) (h₂ : snd p = snd q) :
    p = q :=
  ext_iff.mpr ⟨h₁, h₂⟩

/-- The units of `SimilitudeAmbient A` are the pairs of units of `ℝ ⊗[ℚ] A` and of `ℝ`. -/
def unitsEquiv : (SimilitudeAmbient A)ˣ ≃* (ℝ ⊗[ℚ] A)ˣ × ℝˣ :=
  MulEquiv.prodUnits

@[simp] theorem val_fst_unitsEquiv (u : (SimilitudeAmbient A)ˣ) :
    ((unitsEquiv u).1 : ℝ ⊗[ℚ] A) = fst (u : SimilitudeAmbient A) :=
  rfl

@[simp] theorem val_snd_unitsEquiv (u : (SimilitudeAmbient A)ˣ) :
    ((unitsEquiv u).2 : ℝ) = snd (u : SimilitudeAmbient A) :=
  rfl

@[simp] theorem fst_unitsEquiv_symm (x : (ℝ ⊗[ℚ] A)ˣ × ℝˣ) :
    fst ((unitsEquiv.symm x : (SimilitudeAmbient A)ˣ) : SimilitudeAmbient A) = x.1 :=
  rfl

@[simp] theorem snd_unitsEquiv_symm (x : (ℝ ⊗[ℚ] A)ˣ × ℝˣ) :
    snd ((unitsEquiv.symm x : (SimilitudeAmbient A)ˣ) : SimilitudeAmbient A) = x.2 :=
  rfl

end SimilitudeAmbient

/-! ## The construction -/

section Similitude

open SimilitudeAmbient

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The involution `(x, r) ↦ (h(i)⁻¹ σ(x) h(i), r)` of `(ℝ ⊗[ℚ] A) × ℝ`: the twisted
involution `h.twist` on the first factor and the identity on the second. -/
def similitudeDagger (h : AlgebraInvolution.ComplexHom (σ.baseChange ℝ)) :
    AlgebraInvolution ℝ (SimilitudeAmbient A) where
  linear := h.twist.linear.prodMap LinearMap.id
  map_one := Prod.ext h.twist.map_one rfl
  map_mul x y := Prod.ext (h.twist.map_mul x.1 y.1) (mul_comm x.2 y.2)
  involutive x := Prod.ext (h.twist.involutive x.1) rfl

@[simp] theorem fst_similitudeDagger (h : AlgebraInvolution.ComplexHom (σ.baseChange ℝ))
    (p : SimilitudeAmbient A) : fst (similitudeDagger σ h p) = h.twist (fst p) :=
  rfl

@[simp] theorem snd_similitudeDagger (h : AlgebraInvolution.ComplexHom (σ.baseChange ℝ))
    (p : SimilitudeAmbient A) : snd (similitudeDagger σ h p) = snd p :=
  rfl

/-- For a positive complex homomorphism `h`, the involution `h.twist × id` is positive: the
trace of left multiplication by `(h.twist x * x, r * r)` on `(ℝ ⊗[ℚ] A) × ℝ` is the trace of
left multiplication by `h.twist x * x` on `ℝ ⊗[ℚ] A` plus `r²`. -/
theorem similitudeDagger_isPositive [Module.Finite ℚ A]
    (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ)) :
    (similitudeDagger σ h.val).IsPositive := by
  intro x hx
  change 0 < LinearMap.trace ℝ ((ℝ ⊗[ℚ] A) × ℝ)
    ((LinearMap.mulLeft ℝ (h.val.twist x.1 * x.1)).prodMap (LinearMap.mulLeft ℝ (x.2 * x.2)))
  rw [LinearMap.trace_prodMap']
  have hr : LinearMap.trace ℝ ℝ (LinearMap.mulLeft ℝ (x.2 * x.2)) = x.2 * x.2 := by
    have hm : LinearMap.mulLeft ℝ (x.2 * x.2) = (x.2 * x.2) • LinearMap.id := by
      ext
      simp
    rw [hm, map_smul, LinearMap.trace_id, Module.finrank_self]
    simp
  rw [hr]
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
    rw [h1]
    simp only [mul_zero, LinearMap.mulLeft_zero_eq_zero, map_zero, zero_add]
    exact mul_self_pos.mpr h2
  · have := h.property x.1 h1
    nlinarith [mul_self_nonneg x.2]

/-- The equations `ℓ(x σ(x)) - r ℓ(1) = 0` on `(ℝ ⊗[ℚ] A) × ℝ`, one for each real linear
functional `ℓ` on `ℝ ⊗[ℚ] A`. -/
def similitudeEquations : Set (SimilitudeAmbient A → ℝ) :=
  Set.range fun ℓ : Module.Dual ℝ (ℝ ⊗[ℚ] A) => fun p : SimilitudeAmbient A =>
    ℓ (fst p * σ.baseChange ℝ (fst p)) - snd p * ℓ 1

/-- The equations are polynomial functions: `p ↦ ℓ(x σ(x))` is the diagonal of a bilinear
form and `p ↦ r ℓ(1)` is linear. -/
theorem similitudeEquations_subset [Module.Finite ℚ A] :
    similitudeEquations σ ⊆ polynomialFunctions (SimilitudeAmbient A) := by
  rintro _ ⟨ℓ, rfl⟩
  let Φ : SimilitudeAmbient A →ₗ[ℝ] SimilitudeAmbient A →ₗ[ℝ] ℝ :=
    (((LinearMap.mul ℝ (ℝ ⊗[ℚ] A)).compl₂
      ((σ.baseChange ℝ).linear.restrictScalars ℝ)).compr₂ ℓ).comp
        (fst : SimilitudeAmbient A →ₐ[ℝ] ℝ ⊗[ℚ] A).toLinearMap |>.compl₂
      (fst : SimilitudeAmbient A →ₐ[ℝ] ℝ ⊗[ℚ] A).toLinearMap
  let s : Module.Dual ℝ (SimilitudeAmbient A) :=
    (snd : SimilitudeAmbient A →ₐ[ℝ] ℝ).toLinearMap
  have : (fun p : SimilitudeAmbient A => ℓ (fst p * σ.baseChange ℝ (fst p)) - snd p * ℓ 1) =
      (fun p : SimilitudeAmbient A => Φ p p) - ℓ 1 • (s : SimilitudeAmbient A → ℝ) := by
    funext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    rfl
  beta_reduce
  rw [this]
  exact Subalgebra.sub_mem _ (bilin_diag_mem_polynomialFunctions Φ)
    (Subalgebra.smul_mem _ (dual_mem_polynomialFunctions s) _)

/-- The inclusion of the real similitudes `(x, ν)` into the units of `(ℝ ⊗[ℚ] A) × ℝ`. -/
def similitudeToUnits : σ.Points ℝ →* (SimilitudeAmbient A)ˣ :=
  (unitsEquiv : (SimilitudeAmbient A)ˣ ≃* _).symm.toMonoidHom.comp
    (σ.baseChange ℝ).similitudes.subtype

@[simp] theorem fst_similitudeToUnits (g : σ.Points ℝ) :
    fst (similitudeToUnits σ g : SimilitudeAmbient A) = g.1.1 :=
  rfl

@[simp] theorem snd_similitudeToUnits (g : σ.Points ℝ) :
    snd (similitudeToUnits σ g : SimilitudeAmbient A) = g.1.2 :=
  rfl

@[simp] theorem unitsEquiv_similitudeToUnits (g : σ.Points ℝ) :
    unitsEquiv (similitudeToUnits σ g) = g.1 :=
  MulEquiv.apply_symm_apply _ _

/-- The inclusion of the real similitudes is a topological embedding: the topology of
`σ.Points ℝ` is the subspace topology of `(ℝ ⊗[ℚ] A)ˣ × ℝˣ`, which is homeomorphic to
`((ℝ ⊗[ℚ] A) × ℝ)ˣ`. -/
theorem isEmbedding_similitudeToUnits : Topology.IsEmbedding (similitudeToUnits σ) := by
  let _ : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  exact (Homeomorph.prodUnits (α := ℝ ⊗[ℚ] A) (β := ℝ)).symm.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal

/-- The hull: the image of the real similitudes in the units of `(ℝ ⊗[ℚ] A) × ℝ`. -/
def similitudeHull : Subgroup (SimilitudeAmbient A)ˣ :=
  (σ.baseChange ℝ).similitudes.map (unitsEquiv : (SimilitudeAmbient A)ˣ ≃* _).symm.toMonoidHom

theorem mem_similitudeHull_iff_unitsEquiv (u : (SimilitudeAmbient A)ˣ) :
    u ∈ similitudeHull σ ↔ unitsEquiv u ∈ (σ.baseChange ℝ).similitudes := by
  rw [similitudeHull, Subgroup.mem_map_equiv, MulEquiv.symm_symm]

/-- A unit `(x, r)` of `(ℝ ⊗[ℚ] A) × ℝ` lies in the hull if and only if `x σ(x) = r`. -/
theorem mem_similitudeHull (u : (SimilitudeAmbient A)ˣ) :
    u ∈ similitudeHull σ ↔
      fst (u : SimilitudeAmbient A) * σ.baseChange ℝ (fst (u : SimilitudeAmbient A)) =
        algebraMap ℝ (ℝ ⊗[ℚ] A) (snd (u : SimilitudeAmbient A)) := by
  rw [mem_similitudeHull_iff_unitsEquiv, AlgebraInvolution.mem_similitudes_iff]
  rfl

theorem range_similitudeToUnits : (similitudeToUnits σ).range = similitudeHull σ := by
  ext u
  constructor
  · rintro ⟨g, rfl⟩
    exact Subgroup.mem_map_of_mem _ g.2
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- The twisted involution preserves the similitude equation `x σ(x) = r`. -/
theorem twist_mul_baseChange_twist (h : AlgebraInvolution.ComplexHom (σ.baseChange ℝ))
    (x : (ℝ ⊗[ℚ] A)ˣ) (r : ℝ) (hx : (x : ℝ ⊗[ℚ] A) * σ.baseChange ℝ x = algebraMap ℝ _ r) :
    h.twist x * σ.baseChange ℝ (h.twist x) = algebraMap ℝ (ℝ ⊗[ℚ] A) r := by
  have h1 : σ.baseChange ℝ x * x = algebraMap ℝ (ℝ ⊗[ℚ] A) r := by
    have hτ : σ.baseChange ℝ x = ↑x⁻¹ * algebraMap ℝ (ℝ ⊗[ℚ] A) r := by
      rw [← hx, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hτ, mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul]
  have ht : h.twist x = h.hom (-Complex.I) * σ.baseChange ℝ x * h.hom Complex.I := rfl
  have hs : σ.baseChange ℝ (h.twist x) = h.hom (-Complex.I) * x * h.hom Complex.I := by
    rw [ht, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, h.star_compatible,
      h.star_compatible, AlgebraInvolution.apply_apply]
    simp [mul_assoc]
  rw [hs, ht]
  calc h.hom (-Complex.I) * σ.baseChange ℝ x * h.hom Complex.I *
        (h.hom (-Complex.I) * x * h.hom Complex.I)
      = h.hom (-Complex.I) * σ.baseChange ℝ x * (h.hom Complex.I * h.hom (-Complex.I)) * x *
          h.hom Complex.I := by simp only [mul_assoc]
    _ = h.hom (-Complex.I) * (σ.baseChange ℝ x * x) * h.hom Complex.I := by
          rw [h.hom_I_mul_hom_neg_I]; simp only [mul_one, mul_assoc]
    _ = algebraMap ℝ (ℝ ⊗[ℚ] A) r := by
          rw [h1, ← Algebra.commutes, mul_assoc, h.hom_neg_I_mul_hom_I, mul_one]

/-- The hull is stable under `h.twist × id`. -/
theorem similitudeDagger_units_mem_similitudeHull
    (h : AlgebraInvolution.ComplexHom (σ.baseChange ℝ)) {u : (SimilitudeAmbient A)ˣ}
    (hu : u ∈ similitudeHull σ) : (similitudeDagger σ h).units u ∈ similitudeHull σ := by
  rw [mem_similitudeHull] at hu ⊢
  exact twist_mul_baseChange_twist σ h (unitsEquiv u).1 (snd (u : SimilitudeAmbient A)) hu

variable [Module.Finite ℚ A]

/-- The real points `σ.Points ℝ` of the similitude group of `(A, σ)`, for a positive complex
homomorphism `h`, as a linear real reductive group in `(ℝ ⊗[ℚ] A) × ℝ` (Wallach 1988, §2.1.1,
printed p. 42): `† = h.twist × id`, `toUnits` the inclusion of the similitudes, the equations
`ℓ(x σ(x)) - r ℓ(1) = 0`, and the hull the image of the similitudes. -/
def similitudeReal (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ)) :
    RealReductiveGroup (SimilitudeAmbient A) (σ.Points ℝ) where
  dagger := similitudeDagger σ h.val
  dagger_isPositive := similitudeDagger_isPositive σ h
  toUnits := similitudeToUnits σ
  isEmbedding := isEmbedding_similitudeToUnits σ
  equations := similitudeEquations σ
  equations_le := similitudeEquations_subset σ
  hull := similitudeHull σ
  mem_hull u := by
    rw [mem_similitudeHull, similitudeEquations, Set.forall_mem_range, ← sub_eq_zero,
      ← Module.forall_dual_apply_eq_zero_iff ℝ]
    refine forall_congr' fun ℓ => ?_
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  dagger_mem_hull _ hu := similitudeDagger_units_mem_similitudeHull σ h.val hu
  range_le := (range_similitudeToUnits σ).le
  isOpen_range := by
    rw [range_similitudeToUnits, Subgroup.subgroupOf_self, Subgroup.coe_top]
    exact isOpen_univ
  dagger_mem_range g := by
    have hg := similitudeDagger_units_mem_similitudeHull σ h.val
      ((range_similitudeToUnits σ).le ⟨g, rfl⟩)
    rw [← range_similitudeToUnits] at hg
    exact hg

variable (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ))

@[simp] theorem similitudeReal_dagger :
    (similitudeReal σ h).dagger = similitudeDagger σ h.val :=
  rfl

@[simp] theorem similitudeReal_toUnits :
    (similitudeReal σ h).toUnits = similitudeToUnits σ :=
  rfl

@[simp] theorem similitudeReal_equations :
    (similitudeReal σ h).equations = similitudeEquations σ :=
  rfl

@[simp] theorem similitudeReal_hull :
    (similitudeReal σ h).hull = similitudeHull σ :=
  rfl

/-- The image of the similitude group is the whole hull. -/
theorem range_similitudeReal_toUnits :
    (similitudeReal σ h).toUnits.range = (similitudeReal σ h).hull :=
  range_similitudeToUnits σ

/-- The first component of the Cartan involution: `θ(x, ν)` has underlying unit
`h.twist (x⁻¹) = h(i)⁻¹ σ(x⁻¹) h(i)`. -/
theorem similitudeReal_cartan_fst (g : σ.Points ℝ) :
    (((similitudeReal σ h).cartan g).1.1 : ℝ ⊗[ℚ] A) =
      h.val.twist (((g.1.1)⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) := by
  have hc := (similitudeReal σ h).cartanUnits_val ((similitudeReal σ h).toUnits g)
  rw [← (similitudeReal σ h).toUnits_cartan, ← map_inv] at hc
  exact congrArg fst hc

/-- The multiplier of the Cartan involution: `θ(x, ν)` has multiplier `ν⁻¹`. -/
theorem similitudeReal_cartan_snd (g : σ.Points ℝ) :
    ((similitudeReal σ h).cartan g).1.2 = (g.1.2)⁻¹ := by
  have hc := (similitudeReal σ h).cartanUnits_val ((similitudeReal σ h).toUnits g)
  rw [← (similitudeReal σ h).toUnits_cartan, ← map_inv] at hc
  exact Units.ext (congrArg snd hc)

/-- The Cartan involution in closed form: `θ(x, ν)` has underlying unit `ν⁻¹ h(i)⁻¹ x h(i)`,
written with `h(i)⁻¹ = h(-i)`. -/
theorem similitudeReal_cartan_fst_eq_smul (g : σ.Points ℝ) :
    (((similitudeReal σ h).cartan g).1.1 : ℝ ⊗[ℚ] A) =
      (g.1.2 : ℝ)⁻¹ • (h.val.hom (-Complex.I) * g.1.1 * h.val.hom Complex.I) := by
  rw [similitudeReal_cartan_fst]
  set x : (ℝ ⊗[ℚ] A)ˣ := g.1.1
  set ν : ℝˣ := g.1.2
  set a := h.val.hom (-Complex.I)
  set b := h.val.hom Complex.I
  have hx : (x : ℝ ⊗[ℚ] A) * σ.baseChange ℝ x = algebraMap ℝ (ℝ ⊗[ℚ] A) (ν : ℝ) :=
    ((σ.baseChange ℝ).mem_similitudes_iff g.1).mp g.2
  have h1 : h.val.twist (x : ℝ ⊗[ℚ] A) * h.val.twist ((x⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) = 1 := by
    rw [← AlgebraInvolution.apply_mul, Units.inv_mul, AlgebraInvolution.apply_one]
  have hprod : a * x * b * h.val.twist (x : ℝ ⊗[ℚ] A) = algebraMap ℝ (ℝ ⊗[ℚ] A) (ν : ℝ) := by
    calc a * x * b * h.val.twist (x : ℝ ⊗[ℚ] A)
        = a * x * b * (a * σ.baseChange ℝ x * b) := rfl
      _ = a * x * (b * a) * σ.baseChange ℝ x * b := by simp only [mul_assoc]
      _ = a * ((x : ℝ ⊗[ℚ] A) * σ.baseChange ℝ x) * b := by
            rw [h.val.hom_I_mul_hom_neg_I]; simp only [mul_one, mul_assoc]
      _ = algebraMap ℝ (ℝ ⊗[ℚ] A) (ν : ℝ) := by
            rw [hx, ← Algebra.commutes, mul_assoc, h.val.hom_neg_I_mul_hom_I, mul_one]
  have h2 : ((ν : ℝ)⁻¹ • (a * x * b)) * h.val.twist (x : ℝ ⊗[ℚ] A) = 1 := by
    rw [smul_mul_assoc, hprod, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ ν.ne_zero, one_smul]
  calc h.val.twist ((x⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)
      = ((ν : ℝ)⁻¹ • (a * x * b)) * h.val.twist (x : ℝ ⊗[ℚ] A) *
          h.val.twist ((x⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) := by rw [h2, one_mul]
    _ = (ν : ℝ)⁻¹ • (a * x * b) := by rw [mul_assoc, h1, mul_one]

/-- `g = (x, ν)` lies in the fixed subgroup `K` of the Cartan involution if and only if
`h.twist x * x = 1` and `ν² = 1`. -/
theorem mem_similitudeReal_maximalCompact (g : σ.Points ℝ) :
    g ∈ (similitudeReal σ h).maximalCompact ↔
      h.val.twist (g.1.1 : ℝ ⊗[ℚ] A) * g.1.1 = 1 ∧ (g.1.2 : ℝ) * g.1.2 = 1 := by
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, SimilitudeAmbient.ext_iff]
  rfl

end Similitude

/-! ## The Harris similitude group -/

section Harris

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The real points of the similitude group of Harris's unitary data `D` (Kottwitz 1992, §1,
printed pp. 654–655), the group `D.rationalInvolution.Points ℝ` of
`Langlands.Shimura.KottwitzReal.RealRepresentation D C`, as a linear real reductive group:
`similitudeReal` for `σ = D.rationalInvolution` and Kottwitz's positive homomorphism
`h = D.realPositiveKottwitzHom C`, with `A` finite over `ℚ` by `D.finite_rat`. -/
def harrisSimilitude :
    letI : Module.Finite ℚ A := D.finite_rat
    RealReductiveGroup (SimilitudeAmbient A) (D.rationalInvolution.Points ℝ) :=
  letI : Module.Finite ℚ A := D.finite_rat
  similitudeReal D.rationalInvolution (D.realPositiveKottwitzHom C)

end Harris

end Langlands.RealReductive
