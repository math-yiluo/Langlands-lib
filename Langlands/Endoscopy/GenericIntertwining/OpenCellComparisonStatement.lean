import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Langlands.Representation.Smooth.Definitions

/-! # Comparison of Jacquet functionals at zero through the open cell

AGIKMS §1.8 defines the Jacquet functional on normalized induction from a
Whittaker functional on the inducing representation, by an integral and its
holomorphic continuation along a line of unramified twists. Two such lines can
meet at parameter zero after an equivalence `e` of inducing representations,
while differing elsewhere. This file states that the two functionals at zero
correspond under `e` when the Levi functionals correspond under `e` and the
Whittaker functionals on the induced representation form a line, provided the
geometry of the open cell `P long⁻¹ domain` behaves as for a parabolic subgroup
of a reductive `p`-adic group: the cell is open and its coordinates are
continuous, and the long representative lies in both compact open subgroups.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v v'

/-- Let `π` and `π'` be lines of inducing representations on carriers `V` and
`V'`, with Jacquet families `Ω` and `Ω'` that continue on `S` and `S'` with
respect to `K` and `K'` and converge on `A` and `A'`, for the Levi functionals
`ω` and `ω'`. Let `e : π' 0 ≃ π 0` be an equivalence at parameter zero with
`ω ∘ e = ω' ≠ 0`, and assume that the `(U, χ)`-functionals on the induced
representation of `π' 0` form a line. Assume the open-cell geometry: `P` and
the integration domain are closed, the map `(p, n) ↦ p * long⁻¹ * n` from
`P × domain` to `G` is an open embedding, the long representative lies in `K`
and in `K'`, the restriction of `χ` to the domain has open kernel, and the
inflation of `π' 0` to `P` is smooth. Then `Ω 0` composed with the induced map
of `e` equals `Ω' 0`. -/
def OpenCellComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {V' : Type v'} [AddCommGroup V'] [Module ℂ V']
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ) (D : Parabolic G)
    (K K' : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (π' : ℂ → Representation ℂ D.M V')
    (ω : Module.Dual ℂ V) (ω' : Module.Dual ℂ V')
    (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z)))
    (Ω' : ∀ z, Whittaker.functionals U χ (D.ind (π' z)))
    (S A S' A' : Set ℂ) (e : (π' 0).Equiv (π 0)),
    c.Continues χ D K π ω Ω S A → c.Continues χ D K' π' ω' Ω' S' A' →
    Module.finrank ℂ (Whittaker.functionals U χ (D.ind (π' 0))) = 1 →
    IsClosed (D.P : Set G) → IsClosed (c.domain : Set G) →
    Topology.IsOpenEmbedding
      (fun q : D.P × c.domain => (q.1 : G) * c.long⁻¹ * (q.2 : G)) →
    c.long ∈ K → c.long ∈ K' →
    IsOpen ((χ.comp (Subgroup.inclusion c.le)).ker : Set c.domain) →
    IsSmooth ((π' 0).comp D.split.projection) →
    ω.comp e.toLinearMap = ω' → ω' ≠ 0 →
    (Ω 0).val.comp (D.map e).toLinearMap = (Ω' 0).val

end Langlands.Endoscopy.GenericIntertwining
