import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Plancherel.NormalizedCompactPicture

/-!
# The normalized spherical vector of an unramified principal series

Let `B` be Borel data `(M, U, P)` with compact open level `K` of a locally compact
nonarchimedean group `G`. `BorelData.IsIwasawa` records the Iwasawa decomposition `G = P K`
together with the condition that the torus component of an element of `P ∩ K` lies in `K`.

Under it, for a character `ν` of `M` trivial on `M ∩ K`, `IsIwasawa.iwasawaFunction ν` is the
function `p k ↦ ν(p)` on `G` (well defined by `character_projection_eq`); it is right
`K`-invariant, left `P`-covariant (`iwasawaFunction_mul_borel`) and every function with these
two properties is a multiple of it (`eq_iwasawaFunction`). For an unramified character `χ`,
`sphericalCharacter χ = δ_B^{1/2} χ` and `IsIwasawa.sphericalVector χ` is the element
`φ_K(p k) = δ_B^{1/2}(p) χ(p)` of the normalized principal series, which is a standard
spherical vector (`isStandardSphericalVector_sphericalVector`): it is fixed by `K` and takes
the value one at the identity (Casselman, *The unramified principal series of p-adic groups
I. The spherical function*, Compositio Math. 40 (1980), §3).
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary

open Langlands.ClosedSemidirect

universe u

namespace PrincipalSeries

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] (B : BorelData G)

/-- The Iwasawa decomposition `G = P K` together with the integrality of the torus
component of `P ∩ K`. -/
structure IsIwasawa : Prop where
  exists_mul_mem : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P
  projection_mem : ∀ p : B.borel.P, (p : G) ∈ B.level.subgroup →
    ((B.borel.projection p : B.borel.M) : G) ∈ B.level.subgroup

variable {B}

/-- The character `δ_B^{1/2} χ` of the torus. -/
def sphericalCharacter (χ : B.UnramifiedCharacter) : B.borel.M →* ℂˣ :=
  B.borel.halfModulus * χ.toMonoidHom

theorem sphericalCharacter_eq_one (χ : B.UnramifiedCharacter) {m : B.borel.M}
    (hm : (m : G) ∈ B.level.subgroup) : B.sphericalCharacter χ m = 1 := by
  have h1 : B.borel.halfModulus m = 1 :=
    Langlands.HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen B.borel.U B.borel.M
      B.borel.closed_U B.borel.normalizes B.borel.closed_M B.level.openSubgroup
      B.level.isCompact hm
  have h2 : χ.toMonoidHom m = 1 := χ.trivial_on_level hm
  simp [sphericalCharacter, h1, h2]

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

/-- A chosen `k ∈ K` with `g k ∈ P`. -/
def iwasawaLevel (g : G) : G := Classical.choose (hB.exists_mul_mem g)

theorem iwasawaLevel_mem (g : G) : hB.iwasawaLevel g ∈ B.level.subgroup :=
  (Classical.choose_spec (hB.exists_mul_mem g)).1

theorem mul_iwasawaLevel_mem (g : G) : g * hB.iwasawaLevel g ∈ B.borel.P :=
  (Classical.choose_spec (hB.exists_mul_mem g)).2

/-- The Borel component of `g` in a chosen Iwasawa decomposition. -/
def iwasawaBorel (g : G) : B.borel.P := ⟨g * hB.iwasawaLevel g, hB.mul_iwasawaLevel_mem g⟩

/-- The value of a character of the torus on the torus component of `P ∩ K` is one when
the character is trivial on `M ∩ K`. -/
theorem character_projection_eq (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1)
    {p q : B.borel.P} {k : G} (hk : k ∈ B.level.subgroup) (h : (p : G) * k = q) :
    ν (B.borel.projection p) = ν (B.borel.projection q) := by
  have hpq : ((p⁻¹ * q : B.borel.P) : G) ∈ B.level.subgroup := by
    have : ((p⁻¹ * q : B.borel.P) : G) = k := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← h]; group
    rw [this]; exact hk
  have h1 := hν _ (hB.projection_mem _ hpq)
  rw [map_mul, map_inv, map_mul, map_inv] at h1
  exact (inv_mul_eq_one.mp h1)

/-- The Iwasawa function `p k ↦ ν(p)` of a torus character `ν` trivial on `M ∩ K`. -/
def iwasawaFunction (ν : B.borel.M →* ℂˣ) (g : G) : ℂ :=
  (ν (B.borel.projection (hB.iwasawaBorel g)) : ℂ)

theorem iwasawaFunction_eq (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1)
    (p : B.borel.P) {k : G} (hk : k ∈ B.level.subgroup) :
    hB.iwasawaFunction ν ((p : G) * k) = (ν (B.borel.projection p) : ℂ) := by
  unfold iwasawaFunction
  congr 1
  apply hB.character_projection_eq ν hν (B.level.subgroup.mul_mem
    (B.level.subgroup.inv_mem (hB.iwasawaLevel_mem ((p : G) * k))) (B.level.subgroup.inv_mem hk))
  change (p : G) * k * hB.iwasawaLevel ((p : G) * k) *
    ((hB.iwasawaLevel ((p : G) * k))⁻¹ * k⁻¹) = (p : G)
  group

theorem iwasawaFunction_mul_level (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1)
    (g : G) {k : G} (hk : k ∈ B.level.subgroup) :
    hB.iwasawaFunction ν (g * k) = hB.iwasawaFunction ν g := by
  have h := hB.iwasawaFunction_eq ν hν (hB.iwasawaBorel g)
    (B.level.subgroup.mul_mem (B.level.subgroup.inv_mem (hB.iwasawaLevel_mem g)) hk)
  have he : ((hB.iwasawaBorel g : B.borel.P) : G) * ((hB.iwasawaLevel g)⁻¹ * k) = g * k := by
    change g * hB.iwasawaLevel g * ((hB.iwasawaLevel g)⁻¹ * k) = g * k
    group
  rw [he] at h
  rw [h]
  rfl

theorem iwasawaFunction_mul_borel (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1)
    (p : B.borel.P) (g : G) :
    hB.iwasawaFunction ν ((p : G) * g) =
      (ν (B.borel.projection p) : ℂ) * hB.iwasawaFunction ν g := by
  have h := hB.iwasawaFunction_eq ν hν (p * hB.iwasawaBorel g)
    (B.level.subgroup.inv_mem (hB.iwasawaLevel_mem g))
  have he : ((p * hB.iwasawaBorel g : B.borel.P) : G) * (hB.iwasawaLevel g)⁻¹ = (p : G) * g := by
    change (p : G) * (g * hB.iwasawaLevel g) * (hB.iwasawaLevel g)⁻¹ = (p : G) * g
    group
  rw [he, map_mul, map_mul, Units.val_mul] at h
  exact h

theorem iwasawaFunction_one (ν : B.borel.M →* ℂˣ)
    (hν : ∀ m : B.borel.M, (m : G) ∈ B.level.subgroup → ν m = 1) :
    hB.iwasawaFunction ν 1 = 1 := by
  have h := hB.iwasawaFunction_eq ν hν 1 B.level.subgroup.one_mem
  simpa using h

/-- Uniqueness of a right `K`-invariant function with left `P`-covariance under `ν`. -/
theorem eq_iwasawaFunction (ν : B.borel.M →* ℂˣ) (F : G → ℂ)
    (hP : ∀ (p : B.borel.P) (g : G), F ((p : G) * g) = (ν (B.borel.projection p) : ℂ) * F g)
    (hK : ∀ (g : G) (k : G), k ∈ B.level.subgroup → F (g * k) = F g) (g : G) :
    F g = F 1 * hB.iwasawaFunction ν g := by
  have h1 : F g = F (g * hB.iwasawaLevel g) := (hK g _ (hB.iwasawaLevel_mem g)).symm
  have h2 : F (g * hB.iwasawaLevel g) =
      (ν (B.borel.projection (hB.iwasawaBorel g)) : ℂ) * F 1 := by
    have := hP (hB.iwasawaBorel g) 1
    rwa [mul_one] at this
  rw [h1, h2, mul_comm]
  rfl

/-- The normalized spherical vector `φ_K` of the principal series of `χ`:
`φ_K(p k) = δ_B^{1/2}(p) χ(p)`. -/
def sphericalVector (χ : B.UnramifiedCharacter) : B.principalSeries χ :=
  B.trivialRadical.smoothFunctionOf B.borel.halfModulus
    χ.smoothCharacter.toSmoothRep.representation
    (hB.iwasawaFunction (sphericalCharacter χ))
    (fun u m g => by
      have h := hB.iwasawaFunction_mul_borel (sphericalCharacter χ)
        (fun _ hm => sphericalCharacter_eq_one χ hm) (B.borel.combine u m) g
      rw [B.borel.combine_val, B.borel.projection_combine] at h
      rw [h]
      change _ = (((1 : ℂˣ) : ℂ) * (B.borel.halfModulus m : ℂ)) •
        ((χ.toMonoidHom m : ℂ) • (hB.iwasawaFunction (sphericalCharacter χ) g : ℂ))
      simp [sphericalCharacter, smul_eq_mul, mul_assoc])
    B.level.openSubgroup
    (fun k g => hB.iwasawaFunction_mul_level _ (fun _ hm => sphericalCharacter_eq_one χ hm)
      g k.property)

theorem eval_sphericalVector (χ : B.UnramifiedCharacter) (g : G) :
    B.eval χ (hB.sphericalVector χ) g = hB.iwasawaFunction (sphericalCharacter χ) g := rfl

theorem eval_sphericalVector_mul_borel (χ : B.UnramifiedCharacter) (p : B.borel.P)
    {k : G} (hk : k ∈ B.level.subgroup) :
    B.eval χ (hB.sphericalVector χ) ((p : G) * k) =
      (sphericalCharacter χ (B.borel.projection p) : ℂ) :=
  hB.iwasawaFunction_eq _ (fun _ hm => sphericalCharacter_eq_one χ hm) p hk

theorem isStandardSphericalVector_sphericalVector (χ : B.UnramifiedCharacter) :
    B.IsStandardSphericalVector χ (hB.sphericalVector χ) := by
  refine ⟨fun k => ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext g
    exact hB.iwasawaFunction_mul_level _ (fun _ hm => sphericalCharacter_eq_one χ hm) g k.property
  · exact hB.iwasawaFunction_one _ (fun _ hm => sphericalCharacter_eq_one χ hm)

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
