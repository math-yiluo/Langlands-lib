import Langlands.Endoscopy.Weighted.AdjacentKernel

/-! # The adjacent root projections on the centralizer of a reflection -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.Adjacent
open Principal

variable {T P A K I : Type*} [CommGroup T] [CommGroup P] [CommGroup A] [CommGroup K]
  (R : Adjacent T P)

/-- Folded coroot factors on a finite inversion set permuted by the
reflection. The parameter is the combined parameter at a root. -/
structure Inversions (K : Type*) [CommGroup K] (J : Type*) [Fintype J] where
  reflect : Equiv.Perm J
  coroot : J → K →* T
  parameter : J → K
  permute : ∀ i, parameter (reflect i) = parameter i
  folded : ∀ i t, R.α (coroot i t) = R.β (coroot i t)
  reflect_root : ∀ i t, R.α (coroot (reflect i) t) = (R.β (coroot i t))⁻¹

namespace Inversions
variable {R} {J : Type*} [Fintype J] (B : R.Inversions K J)

def product : T := ∏ i, B.coroot i (B.parameter i)

private theorem opposite (r : K → K) :
    R.α (∏ i, B.coroot i (r (B.parameter i))) =
      (R.β (∏ i, B.coroot i (r (B.parameter i))))⁻¹ := by
  rw [map_prod, map_prod, ← Finset.prod_inv_distrib]
  symm
  refine Fintype.prod_equiv B.reflect _ _ fun i => ?_
  rw [B.permute, B.reflect_root]

private theorem same (r : K → K) :
    R.α (∏ i, B.coroot i (r (B.parameter i))) = R.β (∏ i, B.coroot i (r (B.parameter i))) := by
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => B.folded i _

/-- The root evaluations are one even on singleton reflection orbits. -/
theorem product_mem (hK : ∀ k : K, ∃ u, u ^ 2 = k) : B.product ∈ R.kernel := by
  choose r hr using hK
  let t := ∏ i, B.coroot i (r (B.parameter i))
  have ht : B.product = t ^ 2 := by
    simp only [product, t, ← Finset.prod_pow, ← map_pow, hr]
  have he : R.α t = R.β t := B.same r
  have hi : R.α t = (R.β t)⁻¹ := B.opposite r
  have h : R.α t ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg₂ (· * ·) hi he).trans (inv_mul_cancel _)
  rw [ht, mem_kernel, map_pow, map_pow, ← he, h]
  exact ⟨rfl, rfl⟩

end Inversions

variable {G Z : Type*} [Group G] [MulAction G Z]

/-- The torus orbit of a pinning vector with components in both simple
root spaces in every block. -/
structure PinnedVector (j : T →* G) (Z : Type*) [MulAction G Z] where
  family : P × P → Z
  inj : Function.Injective family
  weights : ∀ t, j t • family 1 = family (R.α t, R.β t)

namespace PinnedVector
variable {R} {j : T →* G} (v : R.PinnedVector j Z)

theorem in_kernel {t : T} (h : j t • v.family 1 = v.family 1) : t ∈ R.kernel := by
  rw [v.weights] at h
  have he := v.inj h
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem fixes {t : T} (h : t ∈ R.kernel) : j t • v.family 1 = v.family 1 := by
  obtain ⟨ha, hb⟩ := (R.mem_kernel t).mp h
  rw [v.weights, ha, hb]
  rfl

/-- The pinned representatives take the same vector to the distinguished
vector. The two inversion products use the output roots. -/
theorem quotient {t r r' : T} {n n' : G}
    (ht : j t = j r * n * (j r' * n')⁻¹) (hr : r ∈ R.kernel) (hr' : r' ∈ R.kernel)
    (w : Z) (hn : n • w = v.family 1) (hn' : n' • w = v.family 1) : t ∈ R.kernel := by
  apply v.in_kernel
  have he : (j r' * n') • w = v.family 1 := by rw [mul_smul, hn', v.fixes hr']
  rw [ht, mul_smul, ← he, inv_smul_smul, mul_smul, hn, v.fixes hr, he]

end PinnedVector

variable {H V : Type*} [Group H] [CommGroup V] {X : TorusComplex H (T × A) V}
  {x : (H → T × A) × V} {s : H} {F : A ≃* (I → K)} {i : I}

/-- Every element of the centralizer either preserves the chosen sign or
preserves it after multiplication by the reflection. -/
structure Orientation (s : H) where
  positive : H → Prop
  cases : ∀ g, g * s = s * g → positive g ∨ positive (g * s)

def Orientation.of_pair {D : Type*} [MulAction H D] (w : D) (hs : s * s = 1)
    (h : ∀ g, g * s = s * g → g • w = w ∨ g • w = s • w) : Orientation s where
  positive g := g • w = w
  cases g hg := (h g hg).imp_right fun he => by rw [hg, mul_smul, he, ← mul_smul, hs, one_smul]

variable {R}

theorem centralizer (O : Orientation s) (hx : X.IsCycle x) (hs : x.1 s = 1)
    (h : ∀ g, g * s = s * g → O.positive g → x.1 g ∈ R.slice F i)
    (g : H) (hg : g * s = s * g) : x.1 g ∈ R.slice F i := by
  rcases O.cases g hg with h' | h'
  · exact h g hg h'
  · have e := h (g * s) (by rw [← mul_assoc s g s, hg]) h'
    rwa [hx.2.1, hs, map_one, mul_one] at e

/-- Adjust by a torus element inverted by the reflection and fixed by
its positive centralizer. -/
theorem adjust (O : Orientation s) (u : T × A) (hx : X.IsCycle (x * X.boundary u))
    (hs : X.act₀ s u = u⁻¹) (hr : x.1 s = u ^ 2)
    (hu : ∀ g, g * s = s * g → O.positive g → X.act₀ g u = u)
    (h : ∀ g, g * s = s * g → O.positive g → x.1 g ∈ R.slice F i) :
    (x * X.boundary u).1 s = 1 ∧
      ∀ g, g * s = s * g → (x * X.boundary u).1 g ∈ R.slice F i := by
  have he : (x * X.boundary u).1 s = 1 := by
    change x.1 s * (u⁻¹ * X.act₀ s u) = 1
    rw [hr, hs, ← mul_inv, pow_two, mul_inv_cancel]
  refine ⟨he, centralizer O hx he ?_⟩
  intro g hg hp
  change x.1 g * (u⁻¹ * X.act₀ g u) ∈ _
  rw [hu g hg hp, inv_mul_cancel, mul_one]
  exact h g hg hp

variable {j : T →* G}

/-- A presentation of the cochain at an element preserving the positive
root, with pinning vectors written in the output root spaces. -/
structure PositiveProduct (v : R.PinnedVector j Z) (F : A ≃* (I → K)) (i : I)
    (y : T × A) where
  left : Type
  right : Type
  [finite_left : Fintype left]
  [finite_right : Fintype right]
  ambient : R.Inversions K left
  descended : R.Inversions K right
  n : G
  m : G
  source : Z
  carry₁ : n • source = v.family 1
  carry₂ : m • source = v.family 1
  first : j y.1 = j ambient.product * n * (j descended.product * m)⁻¹
  second : F y.2 i = 1

theorem PositiveProduct.mem {v : R.PinnedVector j Z} {y : T × A}
    (B : PositiveProduct v F i y) (hK : ∀ k : K, ∃ u, u ^ 2 = k) : y ∈ R.slice F i := by
  let _ := B.finite_left
  let _ := B.finite_right
  exact (R.mem_slice F i y).mpr ⟨v.quotient B.first (B.ambient.product_mem hK)
    (B.descended.product_mem hK) B.source B.carry₁ B.carry₂, B.second⟩

theorem PositiveProduct.adjusted (v : R.PinnedVector j Z) (O : Orientation s) (u : T × A)
    (hK : ∀ k : K, ∃ t, t ^ 2 = k) (hx : X.IsCycle (x * X.boundary u))
    (hs : X.act₀ s u = u⁻¹) (hr : x.1 s = u ^ 2)
    (hu : ∀ g, g * s = s * g → O.positive g → X.act₀ g u = u)
    (h : ∀ g, g * s = s * g → O.positive g → Nonempty (PositiveProduct v F i (x.1 g))) :
    (x * X.boundary u).1 s = 1 ∧
      ∀ g, g * s = s * g → (x * X.boundary u).1 g ∈ R.slice F i :=
  adjust O u hx hs hr hu fun g hg hp => (h g hg hp).elim fun b => b.mem hK

end Langlands.Endoscopy.Weighted.WeylCup.Adjacent
