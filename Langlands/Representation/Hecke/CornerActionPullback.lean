import Langlands.Representation.Hecke.CornerAction
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Corner actions along a topological group isomorphism

Let `d : G' ≃ₜ* G` be an isomorphism of topological groups, `ρ` a representation of `G` and
`σ = ρ ∘ d` its pullback to `G'`. Let `K ≤ G` and `K' ≤ G'` be compact open subgroups with
`d⁻¹(K) = K'`. A vector fixed by `K'` and smooth for `σ` is fixed by `K` and smooth for `ρ`
(`fixedVectorsPullbackTransfer`). If `a` is bi-`K'`-invariant and `h` is bi-`K`-invariant
with `a = h ∘ d`, then the corner action of `a` for a Haar measure `μ'` on `G'` is the corner
action of `h` for a Haar measure `μ` on `G`, multiplied by the scalar `c` with
`d_* μ' = c μ` (`cornerAction_pullback`). See `CornerActionPullback.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Hecke

universe uG uH uV

variable {G' : Type uG} {G : Type uH}
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (d : G' ≃ₜ* G) (ρ : Representation ℂ G V) (σ : Representation ℂ G' V)
  (hσ : ∀ g, σ g = ρ (d g))

omit [IsTopologicalGroup G'] [IsTopologicalGroup G] in
include hσ in
/-- A vector which is smooth for the pullback `σ = ρ ∘ d` is smooth for `ρ`. -/
theorem isSmoothVector_of_pullback {v : V} (hv : IsSmoothVector σ v) : IsSmoothVector ρ v := by
  obtain ⟨O, hO⟩ := hv
  refine ⟨O.comap d.symm.toMonoidHom d.symm.continuous, ?_⟩
  rw [fixedVectors, Representation.mem_invariants]
  intro g
  have hg := (Representation.mem_invariants _ _).mp hO ⟨d.symm g, g.2⟩
  change σ (d.symm g) v = v at hg
  rw [hσ, d.apply_symm_apply] at hg
  exact hg

variable (K : OpenSubgroup G) (K' : OpenSubgroup G') (hKK : ∀ g, d g ∈ K ↔ g ∈ K')

include hσ hKK in
/-- A vector fixed by `K'` in the smooth part of the pullback `σ = ρ ∘ d` is fixed by `K` in the
smooth part of `ρ`. -/
theorem mem_fixedVectors_of_pullback
    (y : fixedVectors (smoothPart σ) K'.toSubgroup) :
    (⟨((y : smoothVectors σ) : V), isSmoothVector_of_pullback d ρ σ hσ (y : smoothVectors σ).2⟩ :
      smoothVectors ρ) ∈ fixedVectors (smoothPart ρ) K.toSubgroup := by
  rw [fixedVectors, Representation.mem_invariants]
  intro k
  apply Subtype.ext
  have hk : d.symm (k : G) ∈ K' := (hKK _).mp (by rw [d.apply_symm_apply]; exact k.2)
  have hy := (Representation.mem_invariants _ _).mp y.2 ⟨d.symm k, hk⟩
  have hy' := congrArg Subtype.val hy
  change σ (d.symm k) ((y : smoothVectors σ) : V) = ((y : smoothVectors σ) : V) at hy'
  rw [hσ, d.apply_symm_apply] at hy'
  exact hy'

/-- The vector of `fixedVectors (smoothPart ρ) K` with the same underlying vector as a vector of
`fixedVectors (smoothPart σ) K'`, for the pullback `σ = ρ ∘ d`. -/
def fixedVectorsPullbackTransfer (y : fixedVectors (smoothPart σ) K'.toSubgroup) :
    fixedVectors (smoothPart ρ) K.toSubgroup :=
  ⟨_, mem_fixedVectors_of_pullback d ρ σ hσ K K' hKK y⟩

@[simp]
theorem fixedVectorsPullbackTransfer_val (y : fixedVectors (smoothPart σ) K'.toSubgroup) :
    (((fixedVectorsPullbackTransfer d ρ σ hσ K K' hKK y : fixedVectors (smoothPart ρ)
      K.toSubgroup) : smoothVectors ρ) : V) = ((y : smoothVectors σ) : V) := rfl

variable [MeasurableSpace G'] [BorelSpace G'] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  (μ' : Measure G') [μ'.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
  (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G'))

include hσ in
/-- **Corner actions along a topological group isomorphism.** If `a = h ∘ d`, then the corner
action of `a` on a `K'`-fixed smooth vector of `σ = ρ ∘ d` is `c` times the corner action of `h`
on the same vector, where `d_* μ' = c μ`. -/
theorem cornerAction_pullback (a : HeckeAlgebra.Corner μ' K' hK')
    (h : HeckeAlgebra.Corner μ K hK) (hah : ∀ g, a g = h (d g))
    (y : fixedVectors (smoothPart σ) K'.toSubgroup) :
    ((cornerAction μ' (smoothPart σ) (isSmooth_smoothPart σ) K' hK' a y :
        smoothVectors σ) : V) =
      ((haarScalarFactor (μ'.map d) μ : ℝ) : ℂ) •
        ((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK h
          (fixedVectorsPullbackTransfer d ρ σ hσ K K' hKK y) : smoothVectors ρ) : V) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, map_smul, sub_eq_zero]
  have h1 := integratedAction_dual μ' (smoothPart σ) (isSmooth_smoothPart σ)
    (HeckeAlgebra.toTestFunction μ' (HeckeAlgebra.Corner.toHeckeAlgebra μ' K' hK' a))
    (y : smoothVectors σ) (φ.comp (smoothVectors σ).subtype)
  have h2 := integratedAction_dual μ (smoothPart ρ) (isSmooth_smoothPart ρ)
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h))
    (fixedVectorsPullbackTransfer d ρ σ hσ K K' hKK y : smoothVectors ρ)
    (φ.comp (smoothVectors ρ).subtype)
  change φ ((integratedAction μ' (smoothPart σ) (isSmooth_smoothPart σ)
    (HeckeAlgebra.toTestFunction μ' (HeckeAlgebra.Corner.toHeckeAlgebra μ' K' hK' a))
    (y : smoothVectors σ) : smoothVectors σ) : V) = _
  change φ ((integratedAction μ' (smoothPart σ) (isSmooth_smoothPart σ) _ _ :
    smoothVectors σ) : V) = _ at h1
  rw [h1]
  change _ = _ • φ ((integratedAction μ (smoothPart ρ) (isSmooth_smoothPart ρ)
    (HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h))
    (fixedVectorsPullbackTransfer d ρ σ hσ K K' hKK y : smoothVectors ρ) : smoothVectors ρ) : V)
  change φ ((integratedAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) _ _ :
    smoothVectors ρ) : V) = _ at h2
  rw [h2]
  let v : V := ((y : smoothVectors σ) : V)
  let Φ : G → ℂ := fun g => h g * φ (ρ g v)
  have hleft : (∫ g, (HeckeAlgebra.toTestFunction μ'
        (HeckeAlgebra.Corner.toHeckeAlgebra μ' K' hK' a)) g *
        (φ.comp (smoothVectors σ).subtype) ((smoothPart σ) g (y : smoothVectors σ)) ∂μ') =
      ∫ g, Φ (d g) ∂μ' := by
    congr 1
    funext g
    change a g * φ (σ g v) = h (d g) * φ (ρ (d g) v)
    rw [hah, hσ]
  have hright : (∫ g, (HeckeAlgebra.toTestFunction μ
        (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h)) g *
        (φ.comp (smoothVectors ρ).subtype) ((smoothPart ρ) g
          (fixedVectorsPullbackTransfer d ρ σ hσ K K' hKK y : smoothVectors ρ)) ∂μ) =
      ∫ g, Φ g ∂μ := rfl
  rw [hleft, hright]
  let e := d.toHomeomorph.toMeasurableEquiv
  have hmap : ∫ g, Φ (d g) ∂μ' = ∫ g, Φ g ∂(μ'.map d) :=
    (integral_map_equiv e Φ).symm
  have hsmul := congrArg (fun m : Measure G => ∫ g, Φ g ∂m)
    (isMulLeftInvariant_eq_smul (μ'.map d) μ)
  rw [hmap, hsmul, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    smul_eq_mul]

end Langlands.Hecke
