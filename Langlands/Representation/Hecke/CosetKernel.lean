import Langlands.Cohomology.SupercuspidalExtCharZero.CosetSum
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Group

/-!
# Coset-sum Hecke kernels of a representation of a subgroup

For a group `G`, a subgroup `J` and a representation `ρ` of `J` on a `k`-module `W`, this
module treats functions `f : G → End_k(W)` with `f(a g b) = ρ(a) ∘ f(g) ∘ ρ(b)` (`a, b ∈ J`)
through finite sums over left cosets `G/J`. No topology or measure is used: when `J` is a
compact open subgroup of a locally profinite group and the Haar measure gives `J` volume one,
these sums are the convolution integrals of the algebra of `End(W)`-valued kernels
denoted `H(G, ρ̌)` in BK93 §4.1.

The main results are:
* `conv_assoc`, `conv_unit`, `unit_conv`: coset convolution
  `(f * p)(g) = ∑_{yJ ∈ G/J} f(y) ∘ p(y⁻¹ g)` is associative with unit `unit ρ`
  (`ρ` on `J`, zero off `J`);
* `act_act`, `act_unit`: the coset sum `act J π f Φ = ∑_{gJ ∈ G/J} π(g) ∘ Φ ∘ f(g⁻¹)` is a
  right action of this convolution on `J`-intertwiners `Φ : W → V` into a representation `π`
  of `G`, and `act_comp_rho` shows that it preserves intertwiners;
* `act_injOn_of_conv_eq_unit`: a kernel with a right convolution inverse acts injectively;
* `cosetKernel`: the kernel supported on `J x⁻¹ J` with value `ρ(a) ∘ T ∘ ρ(b)` at `a x⁻¹ b`,
  for `T` intertwining `ρ^x` with `ρ` on `J ∩ x⁻¹ J x`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.Hecke.CosetKernel

export Langlands.Cohomology.SupercuspidalExtCharZero (cosetSum)

universe uG uk uW uV uM uN

variable {G : Type uG} [Group G] (J : Subgroup G)

section CosetSum

variable {M : Type uM} [AddCommMonoid M]

/-- A function on `G` is right `J`-invariant. -/
def IsRightInvariant (φ : G → M) : Prop :=
  ∀ (g : G) (j : J), φ (g * j) = φ g

/-- The set of left cosets meeting the support of a function. -/
def cosetSupport (φ : G → M) : Set (G ⧸ J) :=
  (QuotientGroup.mk : G → G ⧸ J) '' Function.support φ

variable {J}

omit [AddCommMonoid M] in
theorem IsRightInvariant.apply_out {φ : G → M} (hφ : IsRightInvariant J φ) (g : G) :
    φ (QuotientGroup.mk g : G ⧸ J).out = φ g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul J g
  rw [hh, hφ]

theorem mk_mem_cosetSupport {φ : G → M} {g : G} (hg : φ g ≠ 0) :
    (QuotientGroup.mk g : G ⧸ J) ∈ cosetSupport J φ :=
  ⟨g, hg, rfl⟩

theorem out_mem_cosetSupport {φ : G → M} {c : G ⧸ J} (hc : φ c.out ≠ 0) :
    c ∈ cosetSupport J φ :=
  ⟨c.out, hc, QuotientGroup.out_eq' c⟩

/-- If `φ(h⁻¹ g) ≠ 0`, the coset `gJ` lies in the translate by `h` of the coset support. -/
theorem mk_mem_image_smul_cosetSupport {φ : G → M} {h g : G} (hg : φ (h⁻¹ * g) ≠ 0) :
    (QuotientGroup.mk g : G ⧸ J) ∈ (fun c => h • c) '' cosetSupport J φ :=
  ⟨QuotientGroup.mk (h⁻¹ * g), mk_mem_cosetSupport hg, by
    change h • (QuotientGroup.mk (h⁻¹ * g) : G ⧸ J) = QuotientGroup.mk g
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]⟩

theorem cosetSupport_subset {N : Type uN} [AddCommMonoid N] {φ : G → M} {ψ : G → N}
    (h : ∀ g, ψ g = 0 → φ g = 0) : cosetSupport J φ ⊆ cosetSupport J ψ := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, fun h0 => hg (h g h0), rfl⟩

theorem support_out_subset (φ : G → M) :
    (Function.support fun c : G ⧸ J => φ c.out) ⊆ cosetSupport J φ :=
  fun _ hc => out_mem_cosetSupport hc

theorem hasFiniteSupport_out {φ : G → M} (hφ : (cosetSupport J φ).Finite) :
    (Function.support fun c : G ⧸ J => φ c.out).Finite :=
  hφ.subset (support_out_subset φ)

theorem cosetSum_congr {φ ψ : G → M} (h : ∀ g, φ g = ψ g) : cosetSum J φ = cosetSum J ψ := by
  simp only [cosetSum, h]

theorem exists_ne_zero_of_cosetSum_ne_zero {φ : G → M} (h : cosetSum J φ ≠ 0) :
    ∃ c : G ⧸ J, φ c.out ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (finsum_eq_zero_of_forall_eq_zero hc)

/-- Left translation of a right `J`-invariant function does not change its coset sum. -/
theorem cosetSum_left_mul {φ : G → M} (hφ : IsRightInvariant J φ) (h : G) :
    cosetSum J (fun g => φ (h * g)) = cosetSum J φ := by
  unfold cosetSum
  refine Eq.trans ?_
    (finsum_comp_equiv (MulAction.toPerm h : Equiv.Perm (G ⧸ J)) (f := fun c => φ c.out))
  refine finsum_congr fun c => ?_
  change φ (h * c.out) = φ (h • c).out
  have hc : h • c = (QuotientGroup.mk (h * c.out) : G ⧸ J) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [hc, hφ.apply_out]

theorem cosetSum_add {φ ψ : G → M} (hφ : (cosetSupport J φ).Finite)
    (hψ : (cosetSupport J ψ).Finite) :
    cosetSum J (fun g => φ g + ψ g) = cosetSum J φ + cosetSum J ψ :=
  finsum_add_distrib (hasFiniteSupport_out hφ) (hasFiniteSupport_out hψ)

theorem map_cosetSum {N : Type uN} [AddCommMonoid N] (L : M →+ N) {φ : G → M}
    (hφ : (cosetSupport J φ).Finite) :
    L (cosetSum J φ) = cosetSum J (fun g => L (φ g)) :=
  L.map_finsum (hasFiniteSupport_out hφ)

theorem cosetSum_zero : cosetSum J (fun _ : G => (0 : M)) = 0 := by
  simp [cosetSum]

/-- A right `J`-invariant function vanishing off one coset `g₀ J` has coset sum `φ(g₀)`. -/
theorem cosetSum_eq_single {φ : G → M} (hφ : IsRightInvariant J φ) (g₀ : G)
    (h : ∀ g, (QuotientGroup.mk g : G ⧸ J) ≠ QuotientGroup.mk g₀ → φ g = 0) :
    cosetSum J φ = φ g₀ := by
  unfold cosetSum
  rw [finsum_eq_single _ (QuotientGroup.mk g₀ : G ⧸ J), hφ.apply_out]
  intro c hc
  apply h
  rwa [QuotientGroup.out_eq']

/-- Exchange of two coset sums whose joint support is finite. -/
theorem cosetSum_comm (Ψ : G → G → M)
    (hfin : {cd : (G ⧸ J) × (G ⧸ J) | Ψ cd.1.out cd.2.out ≠ 0}.Finite) :
    cosetSum J (fun g => cosetSum J (fun h => Ψ g h)) =
      cosetSum J (fun h => cosetSum J (fun g => Ψ g h)) := by
  unfold cosetSum
  have h1 : (Function.support fun cd : (G ⧸ J) × (G ⧸ J) => Ψ cd.1.out cd.2.out).Finite := hfin
  have h2 : (Function.support fun dc : (G ⧸ J) × (G ⧸ J) => Ψ dc.2.out dc.1.out).Finite := by
    refine (hfin.image Prod.swap).subset ?_
    intro dc hdc
    exact ⟨dc.swap, hdc, rfl⟩
  rw [← finsum_curry (fun cd : (G ⧸ J) × (G ⧸ J) => Ψ cd.1.out cd.2.out) h1,
    ← finsum_curry (fun dc : (G ⧸ J) × (G ⧸ J) => Ψ dc.2.out dc.1.out) h2]
  exact (finsum_comp_equiv (Equiv.prodComm (G ⧸ J) (G ⧸ J))).symm

end CosetSum

section Sandwich

variable {k : Type uk} [CommRing k]

/-- Composition on both sides, `T ↦ A ∘ T ∘ B`, as an additive map. -/
def sandwich {X Y Z U : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup U] [Module k U]
    (A : Z →ₗ[k] U) (B : X →ₗ[k] Y) : (Y →ₗ[k] Z) →+ (X →ₗ[k] U) where
  toFun T := A ∘ₗ T ∘ₗ B
  map_zero' := by ext; simp
  map_add' S T := by ext; simp

@[simp] theorem sandwich_apply {X Y Z U : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] [AddCommGroup U] [Module k U]
    (A : Z →ₗ[k] U) (B : X →ₗ[k] Y) (T : Y →ₗ[k] Z) :
    sandwich A B T = A ∘ₗ T ∘ₗ B :=
  rfl

variable {J}

theorem comp_cosetSum {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup Z] [Module k Z] (A : Y →ₗ[k] Z) {φ : G → X →ₗ[k] Y}
    (hφ : (cosetSupport J φ).Finite) :
    A ∘ₗ cosetSum J φ = cosetSum J fun g => A ∘ₗ φ g := by
  simpa using map_cosetSum (sandwich A (LinearMap.id : X →ₗ[k] X)) hφ

theorem cosetSum_comp {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup Z] [Module k Z] (B : X →ₗ[k] Y) {φ : G → Y →ₗ[k] Z}
    (hφ : (cosetSupport J φ).Finite) :
    cosetSum J φ ∘ₗ B = cosetSum J fun g => φ g ∘ₗ B := by
  simpa using map_cosetSum (sandwich (LinearMap.id : Z →ₗ[k] Z) B) hφ

end Sandwich

section Kernel

variable {J}
variable {k : Type uk} [CommRing k] {W : Type uW} [AddCommGroup W] [Module k W]
  (ρ : Representation k J W)

/-- A function `f : G → End_k(W)` is a Hecke kernel for `ρ` when
`f(a g) = ρ(a) ∘ f(g)` and `f(g b) = f(g) ∘ ρ(b)` for `a, b ∈ J`. -/
structure IsHeckeKernel (f : G → W →ₗ[k] W) : Prop where
  left_mul (a : J) (g : G) : f (a * g) = ρ a ∘ₗ f g
  mul_right (g : G) (b : J) : f (g * b) = f g ∘ₗ ρ b

variable (J) in
/-- Both the support of `f` and the support of `g ↦ f(g⁻¹)` meet only finitely many left
cosets of `J`. -/
def IsCosetFinite (f : G → W →ₗ[k] W) : Prop :=
  (cosetSupport J f).Finite ∧ (cosetSupport J fun g => f g⁻¹).Finite

variable (J) in
/-- Coset convolution `(f * p)(g) = ∑_{yJ ∈ G/J} f(y) ∘ p(y⁻¹ g)`. -/
def conv (f p : G → W →ₗ[k] W) (g : G) : W →ₗ[k] W :=
  cosetSum J fun y => f y ∘ₗ p (y⁻¹ * g)

open Classical in
/-- The unit kernel: `ρ` on `J` and zero off `J`. -/
def unit (g : G) : W →ₗ[k] W :=
  if h : g ∈ J then ρ ⟨g, h⟩ else 0

variable {ρ}

theorem unit_of_mem {g : G} (hg : g ∈ J) : unit ρ g = ρ ⟨g, hg⟩ := by
  simp [unit, hg]

theorem unit_of_not_mem {g : G} (hg : g ∉ J) : unit ρ g = 0 := by
  simp [unit, hg]

@[simp] theorem unit_coe (j : J) : unit ρ (j : G) = ρ j :=
  unit_of_mem j.2

@[simp] theorem unit_one : unit ρ (1 : G) = LinearMap.id := by
  rw [show (1 : G) = ((1 : J) : G) from rfl, unit_coe, map_one]
  rfl

theorem comp_rho_ne_zero {T : W →ₗ[k] W} (hT : T ≠ 0) (j : J) : T ∘ₗ ρ j ≠ 0 := by
  intro h
  apply hT
  ext w
  have := congrArg (fun L : W →ₗ[k] W => L (ρ j⁻¹ w)) h
  simpa using this

theorem isHeckeKernel_unit : IsHeckeKernel ρ (unit ρ) where
  left_mul a g := by
    by_cases hg : g ∈ J
    · rw [unit_of_mem hg, unit_of_mem (J.mul_mem a.2 hg)]
      rw [show (⟨(a : G) * g, J.mul_mem a.2 hg⟩ : J) = a * ⟨g, hg⟩ from rfl, map_mul]
      rfl
    · have hag : (a : G) * g ∉ J := fun h => hg (by simpa using J.mul_mem (J.inv_mem a.2) h)
      rw [unit_of_not_mem hg, unit_of_not_mem hag, LinearMap.comp_zero]
  mul_right g b := by
    by_cases hg : g ∈ J
    · rw [unit_of_mem hg, unit_of_mem (J.mul_mem hg b.2)]
      rw [show (⟨g * (b : G), J.mul_mem hg b.2⟩ : J) = ⟨g, hg⟩ * b from rfl, map_mul]
      rfl
    · have hgb : g * (b : G) ∉ J := fun h => hg (by simpa using J.mul_mem h (J.inv_mem b.2))
      rw [unit_of_not_mem hg, unit_of_not_mem hgb, LinearMap.zero_comp]

theorem isCosetFinite_unit : IsCosetFinite J (unit ρ) := by
  have key : ∀ φ : G → W →ₗ[k] W, (∀ g, g ∉ J → φ g = 0) → (cosetSupport J φ).Finite := by
    intro φ hφ
    refine (Set.finite_singleton (QuotientGroup.mk (1 : G) : G ⧸ J)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    by_contra hne
    apply hg
    apply hφ
    intro hgJ
    apply hne
    exact (QuotientGroup.eq.mpr (by simpa using hgJ)).symm
  refine ⟨key _ fun g hg => unit_of_not_mem hg, key _ fun g hg => unit_of_not_mem ?_⟩
  exact fun h => hg (by simpa using J.inv_mem h)

namespace IsHeckeKernel

variable {f p : G → W →ₗ[k] W}

theorem mul_inv_left (hf : IsHeckeKernel ρ f) (g : G) (j : J) :
    f ((g * j)⁻¹) = ρ j⁻¹ ∘ₗ f g⁻¹ := by
  rw [mul_inv_rev, ← InvMemClass.coe_inv, hf.left_mul]

/-- The summand of a coset convolution is right `J`-invariant. -/
theorem isRightInvariant_conv (hf : IsHeckeKernel ρ f) (hp : IsHeckeKernel ρ p) (g : G) :
    IsRightInvariant J fun y => f y ∘ₗ p (y⁻¹ * g) := by
  intro y j
  change f (y * j) ∘ₗ p ((y * j)⁻¹ * g) = f y ∘ₗ p (y⁻¹ * g)
  have e : (y * j)⁻¹ * g = ((j⁻¹ : J) : G) * (y⁻¹ * g) := by
    simp [mul_assoc]
  rw [e, hf.mul_right, hp.left_mul]
  ext w
  simp

theorem conv_ne_zero_cases (g : G) (h : conv J f p g ≠ 0) :
    ∃ c : G ⧸ J, f c.out ≠ 0 ∧ p (c.out⁻¹ * g) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne_zero_of_cosetSum_ne_zero h
  exact ⟨c, fun h0 => hc (by rw [h0, LinearMap.zero_comp]),
    fun h0 => hc (by rw [h0, LinearMap.comp_zero])⟩

theorem cosetSupport_conv_finite (hff : (cosetSupport J f).Finite)
    (hpf : (cosetSupport J p).Finite) : (cosetSupport J (conv J f p)).Finite := by
  refine (hff.biUnion fun c _ => hpf.image fun d => c.out • d).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hfc, hpc⟩ := conv_ne_zero_cases g hg
  exact Set.mem_biUnion (out_mem_cosetSupport hfc) (mk_mem_image_smul_cosetSupport hpc)

theorem cosetSupport_conv_inv_finite (hf : IsHeckeKernel ρ f)
    (hff : (cosetSupport J fun g => f g⁻¹).Finite) (hpf : (cosetSupport J fun g => p g⁻¹).Finite) :
    (cosetSupport J fun g => conv J f p g⁻¹).Finite := by
  refine (hpf.biUnion fun d _ => hff.image fun c => d.out • c).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hfc, hpc⟩ := conv_ne_zero_cases g⁻¹ hg
  have hz : (QuotientGroup.mk (g * c.out) : G ⧸ J) ∈ cosetSupport J fun g => p g⁻¹ := by
    refine mk_mem_cosetSupport (φ := fun g => p g⁻¹) ?_
    simpa [mul_inv_rev] using hpc
  refine Set.mem_biUnion hz (mk_mem_image_smul_cosetSupport (φ := fun g => f g⁻¹) ?_)
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (g * c.out)
  have e : (((QuotientGroup.mk (g * c.out) : G ⧸ J).out)⁻¹ * g)⁻¹ = c.out * j := by
    rw [hj]
    group
  change f _ ≠ 0
  rw [e, hf.mul_right]
  exact comp_rho_ne_zero hfc j

theorem isCosetFinite_conv (hf : IsHeckeKernel ρ f) (hff : IsCosetFinite J f)
    (hpf : IsCosetFinite J p) : IsCosetFinite J (conv J f p) :=
  ⟨cosetSupport_conv_finite hff.1 hpf.1, cosetSupport_conv_inv_finite hf hff.2 hpf.2⟩

theorem conv_summand_finite (hff : (cosetSupport J f).Finite) (g : G) :
    (cosetSupport J fun y => f y ∘ₗ p (y⁻¹ * g)).Finite :=
  hff.subset (cosetSupport_subset fun y h0 => by rw [h0, LinearMap.zero_comp])

/-- Coset convolution of Hecke kernels is a Hecke kernel. -/
theorem conv (hf : IsHeckeKernel ρ f) (hp : IsHeckeKernel ρ p)
    (hff : (cosetSupport J f).Finite) : IsHeckeKernel ρ (CosetKernel.conv J f p) where
  left_mul a g := by
    unfold CosetKernel.conv
    rw [← cosetSum_left_mul (hf.isRightInvariant_conv hp ((a : G) * g)) (a : G),
      comp_cosetSum _ (conv_summand_finite hff g)]
    refine cosetSum_congr fun y => ?_
    rw [hf.left_mul, show ((a : G) * y)⁻¹ * (a * g) = y⁻¹ * g by group]
    ext w
    simp
  mul_right g b := by
    unfold CosetKernel.conv
    rw [cosetSum_comp _ (conv_summand_finite hff g)]
    refine cosetSum_congr fun y => ?_
    rw [← mul_assoc, hp.mul_right]
    ext w
    simp

end IsHeckeKernel

variable {f p q : G → W →ₗ[k] W}

/-- If `(f * p)(g) ≠ 0` then `g = y z` with `f(y) ≠ 0` and `p(z) ≠ 0`. -/
theorem exists_mul_of_conv_ne_zero {g : G} (h : conv J f p g ≠ 0) :
    ∃ y z : G, f y ≠ 0 ∧ p z ≠ 0 ∧ g = y * z := by
  obtain ⟨c, hfc, hpc⟩ := IsHeckeKernel.conv_ne_zero_cases g h
  exact ⟨c.out, c.out⁻¹ * g, hfc, hpc, (mul_inv_cancel_left _ _).symm⟩

theorem conv_unit (hf : IsHeckeKernel ρ f) : conv J f (unit ρ) = f := by
  funext g
  unfold conv
  rw [cosetSum_eq_single (hf.isRightInvariant_conv isHeckeKernel_unit g) g]
  · simp
  · intro y hy
    rw [unit_of_not_mem, LinearMap.comp_zero]
    intro hmem
    exact hy (QuotientGroup.eq.mpr hmem)

theorem unit_conv (hf : IsHeckeKernel ρ f) : conv J (unit ρ) f = f := by
  funext g
  unfold conv
  rw [cosetSum_eq_single (isHeckeKernel_unit.isRightInvariant_conv hf g) 1]
  · simp
  · intro y hy
    rw [unit_of_not_mem, LinearMap.zero_comp]
    intro hmem
    exact hy (QuotientGroup.eq.mpr (by simpa using hmem))

/-- Coset convolution is associative. -/
theorem conv_assoc (hp : IsHeckeKernel ρ p) (hq : IsHeckeKernel ρ q)
    (hff : (cosetSupport J f).Finite) (hpf : (cosetSupport J p).Finite) :
    conv J (conv J f p) q = conv J f (conv J p q) := by
  funext g
  unfold conv
  calc cosetSum J (fun y => (cosetSum J fun z => f z ∘ₗ p (z⁻¹ * y)) ∘ₗ q (y⁻¹ * g))
      = cosetSum J (fun y => cosetSum J fun z => f z ∘ₗ p (z⁻¹ * y) ∘ₗ q (y⁻¹ * g)) := by
        refine cosetSum_congr fun y => ?_
        rw [cosetSum_comp _ (IsHeckeKernel.conv_summand_finite hff y)]
        refine cosetSum_congr fun z => ?_
        rw [LinearMap.comp_assoc]
    _ = cosetSum J (fun z => cosetSum J fun y => f z ∘ₗ p (z⁻¹ * y) ∘ₗ q (y⁻¹ * g)) := by
        refine cosetSum_comm (fun y z => f z ∘ₗ p (z⁻¹ * y) ∘ₗ q (y⁻¹ * g)) ?_
        refine (hff.biUnion fun d _ =>
          (hpf.image fun c => d.out • c).prod (Set.finite_singleton d)).subset ?_
        rintro ⟨c, d⟩ hcd
        have hcd' : f d.out ∘ₗ p (d.out⁻¹ * c.out) ∘ₗ q (c.out⁻¹ * g) ≠ 0 := hcd
        have hd : f d.out ≠ 0 := fun h0 => hcd' (by rw [h0, LinearMap.zero_comp])
        have hc : p (d.out⁻¹ * c.out) ≠ 0 := fun h0 => hcd'
          (by rw [h0, LinearMap.zero_comp, LinearMap.comp_zero])
        refine Set.mem_biUnion (out_mem_cosetSupport hd) (Set.mem_prod.mpr ⟨?_, rfl⟩)
        have := mk_mem_image_smul_cosetSupport (J := J) hc
        rwa [QuotientGroup.out_eq'] at this
    _ = cosetSum J (fun z => f z ∘ₗ cosetSum J fun u => p u ∘ₗ q (u⁻¹ * (z⁻¹ * g))) := by
        refine cosetSum_congr fun z => ?_
        have hinv : IsRightInvariant J fun y => f z ∘ₗ p (z⁻¹ * y) ∘ₗ q (y⁻¹ * g) := by
          intro y j
          change f z ∘ₗ p (z⁻¹ * (y * j)) ∘ₗ q ((y * j)⁻¹ * g) =
            f z ∘ₗ p (z⁻¹ * y) ∘ₗ q (y⁻¹ * g)
          rw [← mul_assoc, hp.mul_right,
            show (y * j)⁻¹ * g = ((j⁻¹ : J) : G) * (y⁻¹ * g) by simp [mul_assoc], hq.left_mul]
          ext w
          simp
        rw [comp_cosetSum _ (IsHeckeKernel.conv_summand_finite hpf _),
          ← cosetSum_left_mul hinv z]
        refine cosetSum_congr fun u => ?_
        rw [inv_mul_cancel_left, show (z * u)⁻¹ * g = u⁻¹ * (z⁻¹ * g) by group]

theorem conv_add_left {f' : G → W →ₗ[k] W} (hff : (cosetSupport J f).Finite)
    (hff' : (cosetSupport J f').Finite) : conv J (f + f') p = conv J f p + conv J f' p := by
  funext g
  simp only [conv, Pi.add_apply, LinearMap.add_comp]
  exact cosetSum_add (IsHeckeKernel.conv_summand_finite hff g)
    (IsHeckeKernel.conv_summand_finite hff' g)

theorem conv_add_right {p' : G → W →ₗ[k] W} (hff : (cosetSupport J f).Finite) :
    conv J f (p + p') = conv J f p + conv J f p' := by
  funext g
  simp only [conv, Pi.add_apply, LinearMap.comp_add]
  exact cosetSum_add (IsHeckeKernel.conv_summand_finite hff g)
    (IsHeckeKernel.conv_summand_finite hff g)

theorem conv_smul_left (c : k) (hff : (cosetSupport J f).Finite) :
    conv J (c • f) p = c • conv J f p := by
  funext g
  simp only [conv, Pi.smul_apply, LinearMap.smul_comp]
  exact (map_cosetSum (DistribSMul.toAddMonoidHom _ c)
    (IsHeckeKernel.conv_summand_finite hff g)).symm

theorem conv_smul_right (c : k) (hff : (cosetSupport J f).Finite) :
    conv J f (c • p) = c • conv J f p := by
  funext g
  simp only [conv, Pi.smul_apply, LinearMap.comp_smul]
  exact (map_cosetSum (DistribSMul.toAddMonoidHom _ c)
    (IsHeckeKernel.conv_summand_finite hff g)).symm

section Action

variable {V : Type uV} [AddCommGroup V] [Module k V] (π : Representation k G V)

variable (J) in
/-- The action of a kernel on maps `Φ : W → V`:
`act J π f Φ = ∑_{gJ ∈ G/J} π(g) ∘ Φ ∘ f(g⁻¹)`. -/
def act (f : G → W →ₗ[k] W) (Φ : W →ₗ[k] V) : W →ₗ[k] V :=
  cosetSum J fun g => π g ∘ₗ Φ ∘ₗ f g⁻¹

variable {π} {Φ : W →ₗ[k] V}

theorem act_summand_finite (hff : (cosetSupport J fun g => f g⁻¹).Finite)
    (A : G → W →ₗ[k] V) : (cosetSupport J fun g => A g ∘ₗ f g⁻¹).Finite :=
  hff.subset (cosetSupport_subset fun g h0 => by rw [h0, LinearMap.comp_zero])

theorem act_summand_finite' (hff : (cosetSupport J fun g => f g⁻¹).Finite) (Φ : W →ₗ[k] V) :
    (cosetSupport J fun g => π g ∘ₗ Φ ∘ₗ f g⁻¹).Finite :=
  hff.subset (cosetSupport_subset fun g h0 => by
    rw [h0, LinearMap.comp_zero, LinearMap.comp_zero])

theorem act_summand_comp_finite (hff : (cosetSupport J fun g => f g⁻¹).Finite)
    (Φ : W →ₗ[k] V) {X : Type*} [AddCommGroup X] [Module k X] (B : X →ₗ[k] W) :
    (cosetSupport J fun g => (π g ∘ₗ Φ ∘ₗ f g⁻¹) ∘ₗ B).Finite :=
  hff.subset (cosetSupport_subset fun g h0 => by
    rw [h0, LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.zero_comp])

/-- Left translation of the summand of `act` by `a ∈ J` is the action of `a` on maps. -/
theorem act_summand_left_mul (hf : IsHeckeKernel ρ f) (a : J) (g : G) :
    π (a * g) ∘ₗ Φ ∘ₗ f (a * g)⁻¹ = π a ∘ₗ (π g ∘ₗ Φ ∘ₗ f g⁻¹) ∘ₗ ρ a⁻¹ := by
  rw [show ((a : G) * g)⁻¹ = g⁻¹ * ((a⁻¹ : J) : G) by simp, hf.mul_right]
  ext w
  simp [map_mul]

/-- For a `J`-intertwiner `Φ`, the summand of `act` is right `J`-invariant. -/
theorem isRightInvariant_act (hf : IsHeckeKernel ρ f)
    (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) :
    IsRightInvariant J fun g => π g ∘ₗ Φ ∘ₗ f g⁻¹ := by
  intro g j
  change π (g * j) ∘ₗ Φ ∘ₗ f (g * j)⁻¹ = π g ∘ₗ Φ ∘ₗ f g⁻¹
  rw [hf.mul_inv_left]
  ext w
  simp [map_mul, hΦ]

/-- `act J π f Φ` is again a `J`-intertwiner. -/
theorem act_comp_rho (hf : IsHeckeKernel ρ f) (hff : (cosetSupport J fun g => f g⁻¹).Finite)
    (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) (j : J) :
    act J π f Φ ∘ₗ ρ j = π j ∘ₗ act J π f Φ := by
  unfold act
  have hinv : IsRightInvariant J fun g => (π g ∘ₗ Φ ∘ₗ f g⁻¹) ∘ₗ ρ j := fun g b =>
    congrArg (· ∘ₗ ρ j) (isRightInvariant_act hf hΦ g b)
  rw [cosetSum_comp _ (act_summand_finite' hff Φ),
    comp_cosetSum _ (act_summand_finite' hff Φ),
    ← cosetSum_left_mul hinv (j : G)]
  refine cosetSum_congr fun g => ?_
  rw [act_summand_left_mul hf]
  ext w
  simp

theorem act_apply_rho (hf : IsHeckeKernel ρ f) (hff : (cosetSupport J fun g => f g⁻¹).Finite)
    (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) (j : J) (w : W) :
    act J π f Φ (ρ j w) = π j (act J π f Φ w) :=
  congrArg (fun L : W →ₗ[k] V => L w) (act_comp_rho hf hff hΦ j)

theorem act_zero : act J π f (0 : W →ₗ[k] V) = 0 := by
  simp [act, cosetSum]

/-- The unit kernel acts as the identity on `J`-intertwiners. -/
theorem act_unit (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) :
    act J π (unit ρ) Φ = Φ := by
  unfold act
  rw [cosetSum_eq_single (isRightInvariant_act isHeckeKernel_unit hΦ) 1]
  · ext w
    simp
  · intro g hg
    rw [unit_of_not_mem, LinearMap.comp_zero, LinearMap.comp_zero]
    intro hmem
    exact hg (QuotientGroup.eq.mpr (by simpa using hmem))

/-- `act` is a right action of coset convolution: `Φ ⋆ f ⋆ p = Φ ⋆ (f * p)`. -/
theorem act_act (hf : IsHeckeKernel ρ f) (hp : IsHeckeKernel ρ p) (hff : IsCosetFinite J f)
    (hpf : IsCosetFinite J p) (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) :
    act J π p (act J π f Φ) = act J π (conv J f p) Φ := by
  unfold act
  calc cosetSum J (fun g => π g ∘ₗ (cosetSum J fun h => π h ∘ₗ Φ ∘ₗ f h⁻¹) ∘ₗ p g⁻¹)
      = cosetSum J (fun g => cosetSum J fun u => π u ∘ₗ Φ ∘ₗ f (u⁻¹ * g) ∘ₗ p g⁻¹) := by
        refine cosetSum_congr fun g => ?_
        have hinv : IsRightInvariant J fun h =>
            sandwich (π g) (p g⁻¹) (π h ∘ₗ Φ ∘ₗ f h⁻¹) := fun h b =>
          congrArg (sandwich (π g) (p g⁻¹)) (isRightInvariant_act hf hΦ h b)
        rw [show π g ∘ₗ (cosetSum J fun h => π h ∘ₗ Φ ∘ₗ f h⁻¹) ∘ₗ p g⁻¹ =
            sandwich (π g) (p g⁻¹) (cosetSum J fun h => π h ∘ₗ Φ ∘ₗ f h⁻¹) from rfl,
          map_cosetSum _ (act_summand_finite' hff.2 Φ), ← cosetSum_left_mul hinv g⁻¹]
        refine cosetSum_congr fun u => ?_
        ext w
        simp [map_mul]
    _ = cosetSum J (fun u => cosetSum J fun g => π u ∘ₗ Φ ∘ₗ f (u⁻¹ * g) ∘ₗ p g⁻¹) := by
        refine cosetSum_comm (fun g u => π u ∘ₗ Φ ∘ₗ f (u⁻¹ * g) ∘ₗ p g⁻¹) ?_
        refine (hpf.2.biUnion fun c _ =>
          (Set.finite_singleton c).prod (hff.2.image fun d => c.out • d)).subset ?_
        rintro ⟨c, d⟩ hcd
        have hcd' : π d.out ∘ₗ Φ ∘ₗ f (d.out⁻¹ * c.out) ∘ₗ p c.out⁻¹ ≠ 0 := hcd
        have hc : p c.out⁻¹ ≠ 0 := fun h0 => hcd'
          (by rw [h0, LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.comp_zero])
        have hd : f (d.out⁻¹ * c.out) ≠ 0 := fun h0 => hcd'
          (by rw [h0, LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.comp_zero])
        refine Set.mem_biUnion (out_mem_cosetSupport (φ := fun g => p g⁻¹) hc)
          (Set.mem_prod.mpr ⟨rfl, ?_⟩)
        have := mk_mem_image_smul_cosetSupport (J := J) (φ := fun g => f g⁻¹) (h := c.out)
          (g := d.out) (by simpa [mul_inv_rev] using hd)
        rwa [QuotientGroup.out_eq'] at this
    _ = cosetSum J (fun u => π u ∘ₗ Φ ∘ₗ conv J f p u⁻¹) := by
        refine cosetSum_congr fun u => ?_
        have hinv : IsRightInvariant J fun y => (π u ∘ₗ Φ) ∘ₗ f y ∘ₗ p (y⁻¹ * u⁻¹) :=
          fun y b => congrArg ((π u ∘ₗ Φ) ∘ₗ ·) (hf.isRightInvariant_conv hp u⁻¹ y b)
        unfold conv
        rw [← LinearMap.comp_assoc, comp_cosetSum _ (IsHeckeKernel.conv_summand_finite hff.1 _),
          ← cosetSum_left_mul hinv u⁻¹]
        refine cosetSum_congr fun g => ?_
        ext w
        simp [mul_inv_rev]

/-- A kernel with a right convolution inverse acts injectively on `J`-intertwiners. -/
theorem act_injOn_of_conv_eq_unit (hf : IsHeckeKernel ρ f) (hp : IsHeckeKernel ρ p)
    (hff : IsCosetFinite J f) (hpf : IsCosetFinite J p) (hfp : conv J f p = unit ρ) :
    Set.InjOn (act J π f) {Φ : W →ₗ[k] V | ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)} := by
  intro Φ hΦ Ψ hΨ h
  calc
    Φ = act J π (unit ρ) Φ := (act_unit hΦ).symm
    _ = act J π p (act J π f Φ) := by rw [act_act hf hp hff hpf hΦ, hfp]
    _ = act J π p (act J π f Ψ) := congrArg (act J π p) h
    _ = Ψ := by rw [act_act hf hp hff hpf hΨ, hfp, act_unit hΨ]

/-- A kernel with a right convolution inverse has trivial kernel on `J`-intertwiners. -/
theorem act_eq_zero_of_conv_eq_unit (hf : IsHeckeKernel ρ f) (hp : IsHeckeKernel ρ p)
    (hff : IsCosetFinite J f) (hpf : IsCosetFinite J p) (hfp : conv J f p = unit ρ)
    (hΦ : ∀ (j : J) (w : W), Φ (ρ j w) = π j (Φ w)) (h0 : act J π f Φ = 0) : Φ = 0 := by
  exact act_injOn_of_conv_eq_unit hf hp hff hpf hfp hΦ (by simp) (h0.trans act_zero.symm)

theorem intertwiningMap_eq_zero_of_conv_eq_unit (hf : IsHeckeKernel ρ f)
    (hp : IsHeckeKernel ρ p) (hff : IsCosetFinite J f) (hpf : IsCosetFinite J p)
    (hfp : conv J f p = unit ρ) (Φ : ρ.IntertwiningMap (π.comp J.subtype))
    (h0 : act J π f Φ.toLinearMap = 0) : Φ = 0 :=
  Representation.IntertwiningMap.ext
    (act_eq_zero_of_conv_eq_unit hf hp hff hpf hfp (fun j w => Representation.IntertwiningMap.isIntertwining _ _ Φ j w) h0)

end Action

section SingleCoset

variable {x : G} {T : W →ₗ[k] W}

variable (ρ) in
/-- `T : W → W` intertwines `ρ^x : h ↦ ρ(x h x⁻¹)` with `ρ` on `J ∩ x⁻¹ J x`:
`T(ρ(x h x⁻¹) w) = ρ(h)(T w)` whenever `h` and `x h x⁻¹` lie in `J`. -/
def IsIntertwinerAt (x : G) (T : W →ₗ[k] W) : Prop :=
  ∀ (h h' : J), (h' : G) = x * h * x⁻¹ → ∀ w : W, T (ρ h' w) = ρ h (T w)

/-- The value `ρ(a) ∘ T ∘ ρ(b)` only depends on the product `a x⁻¹ b`. -/
theorem IsIntertwinerAt.apply_eq (hT : IsIntertwinerAt ρ x T) {a b a' b' : J}
    (h : (a : G) * x⁻¹ * b = a' * x⁻¹ * b') (w : W) :
    ρ a (T (ρ b w)) = ρ a' (T (ρ b' w)) := by
  have hc : ((b' * b⁻¹ : J) : G) = x * ((a'⁻¹ * a : J) : G) * x⁻¹ := by
    push_cast
    calc (b' : G) * (b : G)⁻¹ = x * (a' : G)⁻¹ * ((a' : G) * x⁻¹ * b') * (b : G)⁻¹ := by group
      _ = x * (a' : G)⁻¹ * ((a : G) * x⁻¹ * b) * (b : G)⁻¹ := by rw [h]
      _ = x * ((a' : G)⁻¹ * a) * x⁻¹ := by group
  have key := hT (a'⁻¹ * a) (b' * b⁻¹) hc (ρ b w)
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Representation.inv_self_apply] at key
  rw [key, Representation.self_inv_apply]

theorem IsIntertwinerAt.eq (hT : IsIntertwinerAt ρ x T) {a b a' b' : J}
    (h : (a : G) * x⁻¹ * b = a' * x⁻¹ * b') :
    ρ a ∘ₗ T ∘ₗ ρ b = ρ a' ∘ₗ T ∘ₗ ρ b' := by
  ext w
  exact hT.apply_eq h w

variable (ρ x T) in
open Classical in
/-- The kernel supported on the double coset `J x⁻¹ J` whose value at `a x⁻¹ b` (`a, b ∈ J`) is
`ρ(a) ∘ T ∘ ρ(b)`. When `T` intertwines `ρ^x` with `ρ` (`IsIntertwinerAt`), this value is
well defined (`cosetKernel_apply`). -/
def cosetKernel (g : G) : W →ₗ[k] W :=
  if h : ∃ a b : J, g = a * x⁻¹ * b then
    ρ h.choose ∘ₗ T ∘ₗ ρ h.choose_spec.choose
  else 0

theorem cosetKernel_apply (hT : IsIntertwinerAt ρ x T) (a b : J) :
    cosetKernel ρ x T ((a : G) * x⁻¹ * b) = ρ a ∘ₗ T ∘ₗ ρ b := by
  have hex : ∃ a' b' : J, (a : G) * x⁻¹ * b = a' * x⁻¹ * b' := ⟨a, b, rfl⟩
  unfold cosetKernel
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hT.eq hex.choose_spec.choose_spec.symm

theorem cosetKernel_of_not_mem {g : G} (hg : ¬ ∃ a b : J, g = a * x⁻¹ * b) :
    cosetKernel ρ x T g = 0 := by
  unfold cosetKernel
  split_ifs
  rfl

theorem cosetKernel_inv (hT : IsIntertwinerAt ρ x T) : cosetKernel ρ x T x⁻¹ = T := by
  have := cosetKernel_apply hT 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one, map_one] at this
  rw [this]
  rfl

theorem cosetKernel_ne_zero (hT : IsIntertwinerAt ρ x T) (hT0 : T ≠ 0) :
    cosetKernel ρ x T ≠ 0 := fun h => hT0 (by rw [← cosetKernel_inv hT, h, Pi.zero_apply])

theorem isHeckeKernel_cosetKernel (hT : IsIntertwinerAt ρ x T) :
    IsHeckeKernel ρ (cosetKernel ρ x T) where
  left_mul c g := by
    by_cases hg : ∃ a b : J, g = a * x⁻¹ * b
    · obtain ⟨a, b, rfl⟩ := hg
      rw [show (c : G) * (a * x⁻¹ * b) = ((c * a : J) : G) * x⁻¹ * b by push_cast; group,
        cosetKernel_apply hT, cosetKernel_apply hT, map_mul]
      rfl
    · have hcg : ¬ ∃ a b : J, (c : G) * g = a * x⁻¹ * b := by
        rintro ⟨a, b, h⟩
        refine hg ⟨c⁻¹ * a, b, ?_⟩
        rw [show g = (c : G)⁻¹ * (c * g) by group, h]
        push_cast
        group
      rw [cosetKernel_of_not_mem hg, cosetKernel_of_not_mem hcg, LinearMap.comp_zero]
  mul_right g c := by
    by_cases hg : ∃ a b : J, g = a * x⁻¹ * b
    · obtain ⟨a, b, rfl⟩ := hg
      rw [show (a : G) * x⁻¹ * b * c = (a : G) * x⁻¹ * ((b * c : J) : G) by push_cast; group,
        cosetKernel_apply hT, cosetKernel_apply hT, map_mul]
      rfl
    · have hgc : ¬ ∃ a b : J, g * (c : G) = a * x⁻¹ * b := by
        rintro ⟨a, b, h⟩
        refine hg ⟨a, b * c⁻¹, ?_⟩
        rw [show g = g * c * (c : G)⁻¹ by group, h]
        push_cast
        group
      rw [cosetKernel_of_not_mem hg, cosetKernel_of_not_mem hgc, LinearMap.zero_comp]

/-- The kernel `cosetKernel ρ x T` satisfies the finiteness condition `IsCosetFinite` as soon as
the double cosets `J x⁻¹ J` and `J x J` are finite unions of left cosets of `J`. -/
theorem isCosetFinite_cosetKernel
    (h₁ : (Set.range fun a : J => (QuotientGroup.mk ((a : G) * x⁻¹) : G ⧸ J)).Finite)
    (h₂ : (Set.range fun a : J => (QuotientGroup.mk ((a : G) * x) : G ⧸ J)).Finite) :
    IsCosetFinite J (cosetKernel ρ x T) := by
  constructor
  · refine h₁.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    by_cases hex : ∃ a b : J, g = a * x⁻¹ * b
    · obtain ⟨a, b, rfl⟩ := hex
      refine ⟨a, ?_⟩
      show (QuotientGroup.mk ((a : G) * x⁻¹) : G ⧸ J) = QuotientGroup.mk ((a : G) * x⁻¹ * b)
      exact QuotientGroup.eq.mpr (by
        rw [show ((a : G) * x⁻¹)⁻¹ * (a * x⁻¹ * b) = b by group]
        exact b.2)
    · exact absurd (cosetKernel_of_not_mem hex) hg
  · refine h₂.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    by_cases hex : ∃ a b : J, g⁻¹ = a * x⁻¹ * b
    · obtain ⟨a, b, hab⟩ := hex
      refine ⟨b⁻¹, ?_⟩
      have hg' : g = ((b⁻¹ : J) : G) * x * ((a⁻¹ : J) : G) := by
        rw [← inv_inv g, hab]
        push_cast
        group
      rw [hg']
      show (QuotientGroup.mk (((b⁻¹ : J) : G) * x) : G ⧸ J) =
        QuotientGroup.mk (((b⁻¹ : J) : G) * x * ((a⁻¹ : J) : G))
      exact QuotientGroup.eq.mpr (by
        rw [show (((b⁻¹ : J) : G) * x)⁻¹ * (((b⁻¹ : J) : G) * x * ((a⁻¹ : J) : G)) =
          ((a⁻¹ : J) : G) by group]
        exact (a⁻¹).2)
    · exact absurd (cosetKernel_of_not_mem hex) hg

end SingleCoset

end Kernel

end Langlands.Hecke.CosetKernel
