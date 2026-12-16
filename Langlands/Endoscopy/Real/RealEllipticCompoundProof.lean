import Langlands.Endoscopy.Real.RealEllipticCompoundStatement
import Langlands.Endoscopy.Real.RealEllipticCohomologyProof
import Langlands.Endoscopy.Real.RealEllipticDualProof
import Langlands.Endoscopy.Real.RealEllipticLabelProof

/-! # Character duality for the lifted elliptic quotient -/

namespace Langlands.Endoscopy.Real

open EllipticCohomology EllipticPairing
open EllipticWeil (normalClass)

universe u

namespace EllipticCompound

variable {m : ℕ} {Y : Type u} [CommGroup Y] [TopologicalSpace Y]
  (π : Y →ₜ* (Fin m → Circle))

/-- Choose the cycle with the prescribed signs, the angles of the lift and last angle one. -/
private noncomputable def fromCoords : (PairSigns m × Y) →ₜ* Lifted π := by
  let c : (PairSigns m × Y) → compatible π := fun x =>
    ⟨(representative m (x.1, pad m (π x.2)), x.2), fun _ => rfl⟩
  refine { toFun := fun x => invariant π (c x)
           map_one' := ?_
           map_mul' := ?_
           continuous_toFun := ?_ }
  · apply inclusion_injective π
    rw [map_one]
    change (comparison m (1, π 1), (1 : Y)) = 1
    rw [map_one, show ((1 : PairSigns m), (1 : Fin m → Circle)) = 1 from rfl, map_one]
    rfl
  · intro x y
    apply inclusion_injective π
    rw [map_mul]
    change (comparison m (x.1 * y.1, π (x.2 * y.2)), x.2 * y.2) =
      (comparison m (x.1, π x.2), x.2) * (comparison m (y.1, π y.2), y.2)
    rw [map_mul, ← Prod.mk_mul_mk, map_mul]
    rfl
  · have hc : Continuous Circle.toUnits :=
      Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    have hs : Continuous (ellipticSigns m) := continuous_of_discreteTopology
    apply QuotientGroup.continuous_mk.comp (f := c)
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ continuous_snd
    apply Continuous.subtype_mk
    refine Continuous.prodMk (hs.comp continuous_fst) ?_
    apply continuous_pi
    rintro (_|i)
    · exact continuous_const (y := Circle.toUnits 1)
    · exact hc.comp ((continuous_apply i).comp (π.continuous.comp continuous_snd))

private theorem inclusion_fromCoords (z : PairSigns m) (y : Y) :
    inclusion π (fromCoords π (z, y)) = (comparison m (z, π y), y) := rfl

private theorem fromCoords_surjective : Function.Surjective (fromCoords π) := by
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨z, hz, _⟩ := coordinates_of_lift π realEllipticCohomology p
  refine ⟨(z, p.val.2), inclusion_injective π ?_⟩
  rw [inclusion_fromCoords]
  exact Prod.ext hz.symm rfl

variable {P : Pairing m} (hP : Normalized P)

include hP in
private theorem restrict_surjective : Function.Surjective (restrict π P) := by
  intro χ
  let ψ := χ.comp (fromCoords π)
  obtain ⟨r, hr⟩ := (signLabel_bijective m).2 (ψ.toMonoidHom.comp (MonoidHom.inl _ _))
  let τ := ψ.comp (ContinuousMonoidHom.inr (PairSigns m) Y)
  refine ⟨(normalClass m (r, 1), τ), ?_⟩
  ext x : 1
  obtain ⟨⟨z, y⟩, rfl⟩ := fromCoords_surjective π x
  change P (normalClass m (r, 1)) (comparison m (z, π y)) * ψ (1, y) = ψ (z, y)
  rw [hP.1, hr]
  change ψ (z, 1) * ψ (1, y) = _
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

include hP in
private theorem common_eq_ker : common π = (restrict π P).ker := by
  apply le_antisymm
  · rintro _ ⟨n, rfl⟩
    exact common_trivial π realEllipticCohomology hP n
  rintro ⟨d, τ⟩ h
  obtain ⟨⟨r, n⟩, rfl⟩ := (realEllipticDual m).2 d
  have he (z : PairSigns m) (y : Y) : signLabel m r z * pull π n y * τ y = 1 := by
    have hx := DFunLike.congr_fun (MonoidHom.mem_ker.mp h) (fromCoords π (z, y))
    change P (normalClass m (r, n)) (comparison m (z, π y)) * τ y = 1 at hx
    rw [normalized_iff.mp hP] at hx
    exact hx
  have hr : r = 1 := by
    apply signLabel_injective m
    apply MonoidHom.ext
    intro z
    rw [map_one, MonoidHom.one_apply]
    simpa only [map_one, mul_one] using he z 1
  subst r
  refine ⟨n, Prod.ext rfl ?_⟩
  change (pull π n)⁻¹ = τ
  ext y : 1
  change (pull π n y)⁻¹ = τ y
  apply inv_eq_of_mul_eq_one_right
  simpa only [map_one, one_mul] using he 1 y

end EllipticCompound

open EllipticCompound

/-- Restriction identifies parameter pairs modulo common weights with all continuous
complex characters of the lifted quotient. -/
theorem realEllipticCompound : RealEllipticCompoundStatement.{u} := by
  intro m Y _ _ _ π P hP
  exact ⟨QuotientGroup.liftEquiv (common π) (restrict_surjective π hP) (common_eq_ker π hP),
    fun _ => rfl⟩

end Langlands.Endoscopy.Real
