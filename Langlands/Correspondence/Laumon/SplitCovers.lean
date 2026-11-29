import Langlands.Correspondence.Laumon.TameCovers

/-!
# Covers of the punctured line split at an end

A finite étale cover `E` of `𝔾_m` over a field `κ` is *split at the end `e`* when every point of
its fibre over the geometric point `gmEndPoint κ e : Spec Ω̄ → 𝔾_m` is defined over the end field:
the ring map `Γ(E) → Ω̄` of each such point takes values in the image of `endField κ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- The finite étale cover `E` of `𝔾_m` is split at the end `e`: for every point `x` of the fibre of
`E` at `gmEndPoint κ e`, the ring map `Γ(E) → Ω̄` of `x` takes values in the end field
`endField κ ⊆ Ω̄`. -/
def IsSplitCoverAt (κ : Type u) [Field κ] (e : FourierEnd)
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) : Prop :=
  ∀ x : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E, ∀ b : Γ(E.obj.left, ⊤),
    (Scheme.pointRingHom x.left).hom b ∈
      (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).range

end Langlands.Henniart.Laumon
