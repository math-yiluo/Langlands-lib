import Langlands.Endoscopy.Weighted.DiagramTangentTower
import Langlands.Endoscopy.Weighted.DiagramRootProduct

/-! # Root field values of a geometric quotient point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.DiagramRootChart
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LieTorusTwist
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D M E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D M E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F L K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Rationality tested only on norm characters. -/
def NormInvariant (R : DiagramRootChart C K S) (e : M.X →+ Additive Kˣ) : Prop :=
  ∀ a χ, IsDiagramNorm T a χ → ∀ σ : K ≃ₐ[F] K,
    characterLattice.galoisRepresentation F K S σ (R.coord χ) = R.coord χ →
      σ ((e χ).toMul : K) = (e χ).toMul

section Fields
variable [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
  (R : DiagramRootChart C L S)

/-- Values in the root fields of the chart with prescribed geometric
images. The image condition is imposed only at the chosen orbits. -/
structure RootValues (e : M.X →+ Additive Kˣ) where
  value : ∀ i, R.rootField i
  image : ∀ i, algebraMap L K (value i : L) = (e (R.orbit i).χ).toMul

namespace RootValues
variable {R} {e : M.X →+ Additive Kˣ} (v : R.RootValues e)
omit [Algebra F K] [IsScalarTower F L K]

theorem unique (w : R.RootValues e) (i : R.Index) : v.value i = w.value i :=
  Subtype.ext ((algebraMap L K).injective ((v.image i).trans (w.image i).symm))

theorem pow {n : ℕ} (ht : ∀ i, ((e (R.orbit i).χ).toMul : K) ^ n = 1)
    (i : R.Index) : v.value i ^ n = 1 := by
  apply Subtype.ext
  apply (algebraMap L K).injective
  change algebraMap L K ((v.value i : L) ^ n) = algebraMap L K 1
  rw [map_pow, v.image, ht, map_one]

theorem regular (hr : DiagramGroupRegular C e) (s : D.Y →+ Additive ℂˣ)
    (r : ∀ i, RootFactor (R.rootField i)) (hk : ∀ i, (r i).kind = (R.orbit i).kind s)
    (i : R.Index) : (r i).Regular (v.value i) :=
  (R.orbit i).regular hr R.norms ((algebraMap L K).comp (R.rootField i).val.toRingHom)
    (z := v.value i) (v.image i) s (r i) (hk i)

end RootValues

variable [IsGalois F L] [IsGalois F K]
  {R₀ : DiagramRootChart C K S} {e : M.X →+ Additive Kˣ}
  (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)

private theorem descend_value {z : K}
    {χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S)}
    (hz : ∀ σ : K ≃ₐ[F] K, characterLattice.galoisRepresentation F K S σ
      (extendCharacters K h χ) = extendCharacters K h χ → σ z = z) :
    ∃ x : torusCharacterField L S χ, algebraMap L K (x : L) = z := by
  have he (σ : K ≃ₐ[F] K) (hσ : galoisMap F L K σ ∈ torusCharacterStabilizer L S χ) :
      σ z = z := by
    apply hz
    rw [← extendCharacters_galois]
    exact congrArg (extendCharacters K h) hσ
  have : IsGalois L K := IsGalois.tower_top_of_isGalois F L K
  have hm : z ∈ Set.range (algebraMap L K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
    intro σ
    apply he (σ.restrictScalars F)
    have hσ : galoisMap F L K (σ.restrictScalars F) = 1 := by
      apply AlgEquiv.ext
      intro a
      apply (algebraMap L K).injective
      exact ((σ.restrictScalars F).restrictNormal_commutes L a).trans (σ.commutes a)
    rw [hσ]
    exact Subgroup.one_mem _
  obtain ⟨x, hx⟩ := hm
  refine ⟨⟨x, (IntermediateField.mem_fixedField_iff _ _).mpr ?_⟩, hx⟩
  intro τ hτ
  obtain ⟨σ, rfl⟩ := DiagramPinned.restriction_surjective F L K τ
  apply (algebraMap L K).injective
  exact (σ.restrictNormal_commutes L x).trans
    ((congrArg σ hx).trans ((he σ hτ).trans hx.symm))

namespace NormInvariant

theorem exists_values (he : R₀.NormInvariant e) : Nonempty ((R₀.descend h).RootValues e) := by
  have hval (i : (R₀.descend h).Index) : ∃ x : (R₀.descend h).rootField i,
      algebraMap L K (x : L) = (e ((R₀.descend h).orbit i).χ).toMul := by
    apply descend_value h
    rw [character, R₀.descend_coord h]
    exact he _ _ ((R₀.descend h).orbit i).norm
  exact ⟨fun i => (hval i).choose, fun i => (hval i).choose_spec⟩

/-- Descend the evaluations directly, without descending the point. -/
def values (he : R₀.NormInvariant e) : (R₀.descend h).RootValues e :=
  (he.exists_values h).some

end NormInvariant

theorem RootValues.product {g : M.X →+ Additive Kˣ} (z : rationalPoints S.toGrp)
    (v : (R₀.descend h).RootValues e) (w : (R₀.descend h).RootValues g)
    (hp : ∀ χ, ((g χ).toMul : K) = (e χ).toMul * (R₀.point z χ).toMul)
    (i : (R₀.descend h).Index) :
    w.value i = v.value i * (R₀.descend h).value z i := by
  apply Subtype.ext
  apply (algebraMap L K).injective
  rw [w.image, hp, R₀.descend_point h]
  change _ = algebraMap L K ((v.value i : L) * ((R₀.descend h).value z i : L))
  rw [map_mul, v.image, value_eq]

end Fields
end Langlands.Endoscopy.Weighted.DiagramRootChart
