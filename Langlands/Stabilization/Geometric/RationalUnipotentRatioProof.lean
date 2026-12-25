import Langlands.Stabilization.Geometric.RationalUnipotentRatio
import Langlands.Stabilization.Geometric.OrbitalRatioTranslateProof
import Langlands.Stabilization.Geometric.CentralUnitCharacterProof
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

/-- Two quotient measures for the same point whose underlying Borel measures
are both heterogeneously equal to the measure of a third quotient measure
coincide: the other fields are proofs. -/
theorem OrbitalLift.QuotientMeasure.eq_of_heq {H : Type u} [Group H] [TopologicalSpace H]
    {x y : H} {m : QuotientMeasure x} {m₁ m₂ : QuotientMeasure y}
    (h₁ : HEq m₁.ν m.ν) (h₂ : HEq m₂.ν m.ν) : m₁ = m₂ := by
  have h := _root_.eq_of_heq (h₁.trans h₂.symm)
  cases m₁
  cases m₂
  congr 1

/-- Arthur, *A stable trace formula I*, §1 (1.4) applied to §2 (2.6): removing
the rational semisimple factor of a lift of a unipotent orbital index is a
central translation by a rational central unit, on which the character is
trivial, so the orbital integral and the measure ratio are unchanged. -/
theorem rationalUnipotentRatio : RationalUnipotentRatioStatement.{u} := by
  intro F _ _ G Z ζ S T D r K hK hζ hr m
  obtain ⟨z, hu, _⟩ := (rationalUnipotentOrbit D r K hK).1.mp hr
  have he := (r.unipotent_normalize_iff z.val).mp hu
  rw [he] at hu
  have hc := centralUnitCharacter Z ζ hζ r.arch r.i hK z.val z.property
  let t := (Z.rationalAt S z.val)⁻¹
  let k : Z.domain S (G.indices S r.i) := ⟨Z.embedAt S _ t, T.center_mem _ t⟩
  have ht : ζ.onPlaces S t = 1 := by simp only [t, map_inv, hc, inv_one]
  obtain ⟨m₀, heq, hv, ha⟩ := orbitalRatioTranslate T m t
  refine ⟨hu, k * r.heightPoint, ?_, ⟨m₀, heq⟩, ?_⟩
  · change Z.embedAt S _ (Z.rationalAt S z.val)⁻¹ * G.rationalAt S r.i r.x = _
    rw [map_inv, Z.embedAt_rationalAt, he, map_mul, map_inv]
  · intro m' hm'
    have hm := OrbitalLift.QuotientMeasure.eq_of_heq hm' heq
    subst m'
    constructor
    · intro f
      rw [hv, ht, Units.val_one, inv_one, one_mul]
    · intro a
      simpa only [ht, inv_one, one_mul] using ha D r.orbitalClass a

end Langlands.Stabilization.Geometric
