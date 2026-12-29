import Langlands.Stabilization.Local.Weighted.HeightLatticeStatement
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Restricting the valuation image and choosing height coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Plancherel Endoscopy

private theorem extend_height {n : ℕ} (V : Type) [AddCommGroup V] [Module ℝ V]
    (f : heightLattice n →+ V) :
    ∃! L : (Fin n → ℝ) →ₗ[ℝ] V, ∀ h : heightLattice n, L h.val = f h := by
  let b := Pi.basisFun ℝ (Fin n)
  let d := b.restrictScalars ℤ
  let L := b.constr ℝ (fun i => f (d i))
  have h (i) : L (b i) = f (d i) := Module.Basis.constr_basis _ _ _ _
  refine ⟨L, ?_, ?_⟩
  · let H := Submodule.span ℤ (Set.range b)
    have he : (L.restrictScalars ℤ).comp H.subtype = f.toIntLinearMap := by
      apply d.ext
      intro i
      change L (b.restrictScalars ℤ i : Fin n → ℝ) = f (d i)
      rw [Module.Basis.restrictScalars_apply, h]
    exact fun x => LinearMap.congr_fun he x
  · intro L' h'
    apply b.ext
    intro i
    rw [h, ← h' (d i)]
    exact congrArg L' (b.restrictScalars_apply ℤ i).symm

theorem heightLatticeLaws : HeightLatticeLaws := by
  intro F _ _ _ _ G hG θ
  let V := Additive (rationalDiscreteValuationImage G)
  let p : V →+ (FixedCharacter θ → ℝ) := {
    toFun := fun a χ => -Real.log (LocalField.residueCardinality F : ℝ) *
      ((rationalImageIntegerDual G a χ.val : ℤ) : ℝ)
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp [mul_add] }
  have hp (g : rationalPoints G) :
      p (Additive.ofMul (rationalValuationImageProjection G g)) = twistedLog θ (Additive.ofMul g) := by
    funext χ
    change _ = (localHeight G g).toAdd χ.val
    rw [localHeight_apply, rationalNormLogarithm_eq_intValuation]
    rfl
  have hm (a : V) : p a ∈ HeightImage θ := by
    obtain ⟨g, hg⟩ := rationalValuationImageProjection_surjective G a.toMul
    exact ⟨Additive.ofMul g, by rw [← hp, hg]; rfl⟩
  let π := (p.codRestrict (HeightImage θ) hm).toIntLinearMap
  have hπ (g : rationalPoints G) : π (Additive.ofMul (rationalValuationImageProjection G g)) =
      (twistedLog θ).rangeRestrict (Additive.ofMul g) := Subtype.ext (hp g)
  have hs : Function.Surjective π := by
    rintro ⟨_, g, rfl⟩
    exact ⟨_, hπ g.toMul⟩
  let := (rationalReductiveImage_free_finite G hG).2
  let : Module.Finite ℤ (HeightImage θ) := Module.Finite.of_surjective π hs
  let : Module.Free ℤ (HeightImage θ) := by infer_instance
  let n := Module.finrank ℤ (HeightImage θ)
  let b := Pi.basisFun ℝ (Fin n)
  let d := Module.finBasis ℤ (HeightImage θ)
  let e : HeightImage θ ≃+ heightLattice n :=
    (d.equiv (b.restrictScalars ℤ) (Equiv.refl _)).toAddEquiv
  refine ⟨⟨π, hs, hπ⟩, inferInstance, inferInstance, ⟨n, b, rfl⟩, e, ?_⟩
  intro W _ _ f
  obtain ⟨L, hL, hu⟩ := extend_height W (f.comp e.symm.toAddMonoidHom)
  refine ⟨L, fun h => by simpa using hL (e h), fun L' h' => hu L' ?_⟩
  intro h
  simpa using h' (e.symm h)

end Langlands.Stabilization.Local.Weighted
