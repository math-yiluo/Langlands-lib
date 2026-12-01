import Langlands.Representation.Hecke.CornerAction
import Langlands.Representation.Hecke.CornerCoordinateTransport
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Smooth.Transfer.GroupEquivalence
import Langlands.Representation.CuspidalSupport.GroupTransport
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Hecke corner characters along isomorphisms of topological groups

Let `e : G ≃ₜ* H` be an isomorphism of topological groups carrying a Haar measure `μ` on `G` to a
Haar measure `ν` on `H` (`MeasurePreserving e μ ν`), and compact open subgroups `K ≤ G` and
`L ≤ H` with `e(K) = L`. Pullback along `e` (`f ↦ f ∘ e`) is the Library's algebra equivalence of
compact-open Hecke corners `cornerCoordinateEquiv : Corner ν L ≃ₐ[ℂ] Corner μ K` (module
`Langlands.Representation.Hecke.CornerCoordinateTransport`).

`HasCornerCharacterOn μ K hK ρ W χ` says that a subspace `W` of the space of a representation `ρ`
contains a nonzero smooth `K`-fixed vector, and that the corner acts on every smooth `K`-fixed
vector in `W` through the character `χ`. If this holds for a representation `ρ` of `G`, it holds
for the representation `ρ ∘ e⁻¹` of `H`, with the character `χ ∘ cornerCoordinateEquiv`
(`HasCornerCharacterOn.comp_symm`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Hecke

open MeasureTheory HarmonicAnalysis

universe uG uH uV

section Predicate

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The subspace `W` of the space of `ρ` has corner character `χ` for the compact open subgroup
`K` and the Haar measure `μ`: some nonzero smooth `K`-fixed vector lies in `W`, and every element
`h` of the corner `Corner μ K hK` acts on every smooth `K`-fixed vector of `W` as multiplication
by `χ h`. -/
def HasCornerCharacterOn (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (ρ : Representation ℂ G V) (W : Submodule ℂ V)
    (χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ) : Prop :=
  (∃ x : fixedVectors (smoothPart ρ) K.toSubgroup,
    ((x : smoothVectors ρ) : V) ∈ W ∧ x ≠ 0) ∧
  ∀ (h : HeckeAlgebra.Corner μ K hK) (x : fixedVectors (smoothPart ρ) K.toSubgroup),
    ((x : smoothVectors ρ) : V) ∈ W →
      cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK h x = χ h • x

/-- The corner action on smooth fixed vectors, read in the ambient space, is the algebraic
integral of the ambient orbit integrand. -/
theorem coe_cornerAction_smoothPart (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (ρ : Representation ℂ G V)
    (h : HeckeAlgebra.Corner μ K hK) (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    (((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK h x :
        fixedVectors (smoothPart ρ) K.toSubgroup) : smoothVectors ρ) : V) =
      AlgebraicIntegral.integral μ
        ((actionIntegrand (smoothPart ρ) (isSmooth_smoothPart ρ)
          (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h))
          (x : smoothVectors ρ)).map (smoothVectors ρ).subtype) := by
  rw [cornerAction_apply]
  rw [AlgebraicIntegral.integral_linearMap _ (actionIntegrand_finMeasSupp μ _ _ _ _)]
  rfl

/-- An injective local intertwiner with range in a space carrying a corner character transfers
that character to its source, provided the source has a nonzero smooth fixed vector. -/
theorem HasCornerCharacterOn.of_injective
    {X : Type*} [AddCommGroup X] [Module ℂ X] {ρ : Representation ℂ G X}
    {σ : Representation ℂ G V} {W : Submodule ℂ V}
    {μ : Measure G} [μ.IsHaarMeasure] {K : OpenSubgroup G} {hK : IsCompact (K : Set G)}
    {χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ}
    (hχ : HasCornerCharacterOn μ K hK σ W χ) (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) (hfW : LinearMap.range f.toLinearMap ≤ W)
    (hfix : ∃ x : fixedVectors (smoothPart ρ) K.toSubgroup, x ≠ 0) :
    HasCornerCharacterOn μ K hK ρ ⊤ χ := by
  let t := fixedVectorsMap (smoothMap f) K.toSubgroup
  have ht : Function.Injective t := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply hf
    exact congrArg (fun z : fixedVectors (smoothPart σ) K.toSubgroup =>
      ((z : smoothVectors σ) : V)) h
  obtain ⟨x, hx⟩ := hfix
  refine ⟨⟨x, Submodule.mem_top, hx⟩, fun h y _ => ht ?_⟩
  have hy : (((t y : fixedVectors (smoothPart σ) K.toSubgroup) : smoothVectors σ) : V) ∈ W :=
    hfW ⟨((y : smoothVectors ρ) : X), rfl⟩
  rw [map_smul]
  exact (cornerAction_intertwiner μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK
    (isSmooth_smoothPart σ) (smoothMap f) h y).trans (hχ.2 h (t y) hy)

end Predicate

section Transport

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
  (he : MeasurePreserving e μ ν)

variable (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H))
  (hKL : ∀ g : G, g ∈ K ↔ e g ∈ L)

include he hKL in
/-- Commutativity of the corner in the target group implies commutativity in the source. -/
theorem corner_mul_comm_of_chart
    (hcomm : ∀ f g : HeckeAlgebra.Corner ν L hL, f * g = g * f)
    (f g : HeckeAlgebra.Corner μ K hK) : f * g = g * f := by
  let E := cornerCoordinateEquiv e μ ν K L hK hL (fun g => (hKL g).symm) he
  obtain ⟨f', rfl⟩ := E.surjective f
  obtain ⟨g', rfl⟩ := E.surjective g
  rw [← map_mul, hcomm, map_mul]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] in
include hKL in
/-- The `L`-fixed vectors of `ρ ∘ e⁻¹` are the `K`-fixed vectors of `ρ`. -/
theorem fixedVectors_comp_symm (ρ : Representation ℂ G V) :
    fixedVectors (ρ.comp e.symm.toMonoidHom) L.toSubgroup = fixedVectors ρ K.toSubgroup := by
  rw [fixedVectors_comp_mulEquiv ρ e.symm.toMulEquiv L.toSubgroup]
  congr 1
  ext g
  exact (hKL g).symm

/-- The ambient vector of a smooth `K`-fixed vector of `ρ`, as a smooth `L`-fixed vector of
`ρ ∘ e⁻¹`. -/
def fixedVectorsCompSymm (ρ : Representation ℂ G V)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup :=
  ⟨⟨((x : smoothVectors ρ) : V),
      (isSmoothVector_comp_continuousMulEquiv_iff ρ e.symm _).2 (x : smoothVectors ρ).property⟩,
    fun l => Subtype.ext ((fixedVectors_comp_symm e K L hKL ρ).ge
      (show ((x : smoothVectors ρ) : V) ∈ fixedVectors ρ K.toSubgroup from
        fun k => congrArg Subtype.val (x.property k)) l)⟩

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
@[simp]
theorem coe_fixedVectorsCompSymm (ρ : Representation ℂ G V)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    (((fixedVectorsCompSymm e K L hKL ρ x :
        fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup) :
          smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) = ((x : smoothVectors ρ) : V) := rfl

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
/-- Every smooth `L`-fixed vector of `ρ ∘ e⁻¹` comes from a smooth `K`-fixed vector of `ρ`. -/
theorem exists_fixedVectorsCompSymm_eq (ρ : Representation ℂ G V)
    (y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup) :
    ∃ x : fixedVectors (smoothPart ρ) K.toSubgroup,
      fixedVectorsCompSymm e K L hKL ρ x = y := by
  have hsm : IsSmoothVector ρ ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) :=
    (isSmoothVector_comp_continuousMulEquiv_iff ρ e.symm _).1
      (y : smoothVectors (ρ.comp e.symm.toMonoidHom)).property
  have hfix : ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) ∈
      fixedVectors ρ K.toSubgroup :=
    (fixedVectors_comp_symm e K L hKL ρ).le
      (show ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) ∈
          fixedVectors (ρ.comp e.symm.toMonoidHom) L.toSubgroup from
        fun l => congrArg Subtype.val (y.property l))
  exact ⟨⟨⟨_, hsm⟩, fun k => Subtype.ext (hfix k)⟩, rfl⟩

include he in
/-- The corner action on `ρ ∘ e⁻¹` is the corner action on `ρ` of the pulled-back function. -/
theorem coe_cornerAction_comp_symm (ρ : Representation ℂ G V)
    (h : HeckeAlgebra.Corner ν L hL) (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    (((cornerAction ν (smoothPart (ρ.comp e.symm.toMonoidHom))
        (isSmooth_smoothPart _) L hL h (fixedVectorsCompSymm e K L hKL ρ x) :
          fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup) :
            smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) =
      (((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK
        (cornerCoordinateEquiv e μ ν K L hK hL (fun g => (hKL g).symm) he h) x :
          fixedVectors (smoothPart ρ) K.toSubgroup) : smoothVectors ρ) : V) := by
  rw [coe_cornerAction_smoothPart, coe_cornerAction_smoothPart]
  rw [← AlgebraicIntegral.integral_comp_measurePreserving _ e he]
  congr 1
  ext g
  change h (e g) • (((ρ.comp e.symm.toMonoidHom) (e g)) ((x : smoothVectors ρ) : V)) =
    h (e g) • (ρ g ((x : smoothVectors ρ) : V))
  change h (e g) • ρ (e.symm (e g)) ((x : smoothVectors ρ) : V) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

include he in
/-- A corner character of `ρ` on `W` for `(μ, K)` gives the corner character
`χ ∘ cornerCoordinateEquiv` of `ρ ∘ e⁻¹` on `W` for `(ν, L)`. -/
theorem HasCornerCharacterOn.comp_symm {ρ : Representation ℂ G V} {W : Submodule ℂ V}
    {χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ} (hχ : HasCornerCharacterOn μ K hK ρ W χ) :
    HasCornerCharacterOn ν L hL (ρ.comp e.symm.toMonoidHom) W
      (χ.comp (cornerCoordinateEquiv e μ ν K L hK hL (fun g => (hKL g).symm) he).toAlgHom) := by
  obtain ⟨⟨x, hxW, hx0⟩, hact⟩ := hχ
  refine ⟨⟨fixedVectorsCompSymm e K L hKL ρ x, hxW, fun h0 => hx0 ?_⟩, fun h y hyW => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have := congrArg (fun z : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom))
      L.toSubgroup => ((z : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V)) h0
    simpa using this
  · obtain ⟨x, rfl⟩ := exists_fixedVectorsCompSymm_eq e K L hKL ρ y
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_cornerAction_comp_symm e μ ν he K hK L hL hKL ρ h x,
      hact _ x hyW]
    rfl

end Transport

end Langlands.Hecke
