import Langlands.Endoscopy.Weighted.FacetBernsteinCoordinates
import Langlands.Endoscopy.Weighted.FacetBernsteinIntegral
import Langlands.Endoscopy.Weighted.FacetBernsteinOrbitStatement

/-! # Realization of the Bernstein quotient from the parabolic cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard MeasureTheory Shimura Shimura.LevelHecke Bernstein Classical

universe i x y r w

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1200000 in
/-- Pass from cell and translation calculations for a level homomorphism to the
map on the whole presented algebra. -/
theorem bernstein_orbit [Finite (t.Spherical v₀)] (dg : Measure G) [dg.IsHaarMeasure]
    (K : CompactOpenLevel G) (P U : Subgroup G)
    (Lifts : t.iwahoriWeyl v₀ → G → Prop)
    (φ : t.Hecke v₀ c₀ (t.Heights e T) →ₐ[t.Heights e T] LevelHeckeAlgebra (t.Heights e T) K.subgroup)
    (hφ : ∀ n g, Lifts n g → φ (t.heckeBasis v₀ c₀ _ n) = doubleCoset K g)
    (χ : G → t.Heights e T) (hχ : Transforms P K.subgroup χ χ) (hχU : ∀ u ∈ U, χ u = 1)
    (hk : K.subgroup ≤ U) (hp : P ⊓ U ≤ K.subgroup)
    (g₀ : t.Spherical v₀ → G) (hg₁ : g₀ ⟨1, rfl⟩ = 1)
    (hg : ∀ w, Lifts w.val (g₀ w)) (hgU : ∀ w, g₀ w ∈ U)
    (hinj : ∀ i j, g₀ j ∈ DoubleCoset.doubleCoset (g₀ i) K.subgroup K.subgroup → i = j)
    (hcov : ∀ x, ∃ p ∈ P, ∃ j, ∃ z ∈ K.subgroup, x = p * (g₀ j)⁻¹ * z)
    (htrans : ∀ (l : ToralPoint D ℚ) (n : t.iwahoriWeyl v₀),
      t.IsTranslation n l → Dominant R v₀ c₀ l → ∃ a, Lifts n a ∧ a ∈ P ∧
        χ a = AddMonoidAlgebra.single (t.flatHeight e T l) 1 ∧
        ∀ u ∈ U, (∃ p ∈ P, ∃ z ∈ K.subgroup, u * a = p * z) →
          u ∈ K.subgroup ∧ a⁻¹ * u * a ∈ K.subgroup)
    (hspan : ∀ h : t.Hecke v₀ c₀ (t.Heights e T),
      Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h ∈
        Submodule.span (t.Heights e T) (Set.range fun w : t.Spherical v₀ =>
          Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) (t.heckeBasis v₀ c₀ _ w.val))) :
    ∃ Ψ : t.Hecke v₀ c₀ (t.Heights e T) →ₗ[t.Heights e T] (G → t.Heights e T),
      (∀ h, Ψ h = 0 ↔ h ∈ t.bernsteinIdeal v₀ c₀ e T) ∧
      (∀ h g, ∀ z ∈ K.subgroup, Ψ h (g * z) = Ψ h g) ∧
      (∀ n g₁, Lifts n g₁ → ∀ h g (H : t.flat e T),
        (Ψ (t.heckeBasis v₀ c₀ _ n * h) g).coeff H =
          (dg.real (K.subgroup : Set G))⁻¹ *
            ∫ z in DoubleCoset.doubleCoset g₁ K.subgroup K.subgroup, (Ψ h (g * z)).coeff H ∂dg) ∧
      Ψ (t.sphericalSum v₀ c₀ e T) = χ ∧
      (∀ h, Ψ h 1 = t.bernsteinForm v₀ c₀ e T h) ∧
      (∀ h : t.Hecke v₀ c₀ (t.Heights e T), ∃! c : t.Spherical v₀ →₀ t.Heights e T,
        Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h =
          c.sum (fun n a => a • Submodule.Quotient.mk (t.heckeBasis v₀ c₀ _ n.1))) ∧
      Ψ 1 1 = 1 ∧ (∀ g, Ψ 1 g ≠ 0 → ∃ p ∈ P, ∃ z ∈ K.subgroup, g = p * z) ∧
      Set.range Ψ = {f | (∀ g, ∀ z ∈ K.subgroup, f (g * z) = f g) ∧
        ∀ p ∈ P, ∀ g, f (p * g) = χ p * f g} := by
  let Ψ := orbit φ hχ
  let σ := fun j => (g₀ j)⁻¹
  let B := fun i : t.Spherical v₀ => t.heckeBasis v₀ c₀ (t.Heights e T) i.val
  have h1 := hχU 1 U.one_mem
  have hu : ∀ x, ∃ p ∈ P, ∃ u ∈ U, x = p * u := by
    intro x
    obtain ⟨p, h, j, z, hz, rfl⟩ := hcov x
    exact ⟨p, h, _, U.mul_mem (U.inv_mem (hgU j)) (hk hz), mul_assoc ..⟩
  have hI : ∀ h ∈ t.bernsteinIdeal v₀ c₀ e T, Ψ h = 0 := by
    apply orbit_kills_span
    rintro _ ⟨l, n, hn, hl, rfl⟩
    obtain ⟨a, hna, ha, he, ha'⟩ := htrans l n hn hl
    have heig := translation_eigen (L := K) hχ hk hp h1 hu ha ha'
    rw [map_sub, sub_eq_zero, ← he]
    change (φ (t.heckeBasis v₀ c₀ _ n) • cyclic hχ).val = (φ (algebraMap _ _ (χ a)) • cyclic hχ).val
    rw [hφ n a hna, AlgHom.commutes, IsScalarTower.algebraMap_smul, heig]
  have hδ (i j) : Ψ (B i) (σ j) = if i = j then 1 else 0 := by
    change (φ (t.heckeBasis v₀ c₀ _ i.val) • cyclic hχ).val (g₀ j)⁻¹ = _
    rw [hφ _ _ (hg i), finite_evaluation (L := K) hχ hk hp h1 (hgU i) (U.inv_mem (hgU j)),
      inv_inv]
    exact if_congr ⟨hinj i j, by rintro rfl; exact DoubleCoset.mem_doubleCoset_self _ _ _⟩ rfl rfl
  obtain ⟨hker, hcoord⟩ := kernel_and_coordinates (T := B) (σ := σ) hspan hI hδ
  have hσ : ∀ j, χ (σ j) = 1 := fun j => hχU _ (U.inv_mem (hgU j))
  obtain ⟨hran, hsum⟩ := range_and_sum (σ := σ) (T := B) (Ψ := Ψ) (χ := χ) hcov
    (orbit_transforms φ hχ) hδ hχ hσ
  refine ⟨Ψ, hker, fun h => (orbit_transforms φ hχ h).1, ?_, hsum,
    bernsteinForm_eq_eval Ψ σ (by simp [σ, hg₁]) hI hδ hcoord, hcoord, ?_, ?_, hran⟩
  · intro n g₁ hg₁' h g H
    unfold Ψ
    rw [orbit_mul, hφ _ _ hg₁']
    exact doubleCoset_coeff dg K g₁ (φ h • cyclic hχ) g H
  · unfold Ψ
    rw [orbit_one, identityCell_on P.one_mem, h1]
  · intro g
    unfold Ψ
    rw [orbit_one]
    exact identityCell_support

end Langlands.Endoscopy.Weighted.Facet.Transport

namespace Langlands.Endoscopy.Weighted.Facet

/-- The orbit of the section on the identity cell realizes the Bernstein quotient. -/
theorem bernsteinOrbit : BernsteinOrbitStatement := @Transport.bernstein_orbit

end Langlands.Endoscopy.Weighted.Facet
