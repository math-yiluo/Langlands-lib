import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Representation.Archimedean.RealBlockFourierFinite

/-! # Compact finiteness of archimedean slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean Langlands.GeneralLinear

universe u w

variable {K : Type u} [Field K] [NumberField K] {F : Type} [RCLike F] {r : ℕ}
  {E : Type w} [Group E] (p : E →* AdelicGL K r) (P : ArchimedeanPlaceModel K F)
  (s : GeneralLinear r F →* E) (g : E) (f : E → ℂ)

/-- The restriction along a lifted archimedean inclusion is compact-finite when the
base point has compact component at that place. -/
def KPArchimedeanSliceCompactFiniteStatement : Prop :=
  (∀ a, p (s a) = P.inclusion r a) → P.component (p g) ∈ unitaryCompact F r →
  IsInfiniteCompactFinite p f →
  (fun a => f (s a * g)) ∈
    kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r F)) (unitaryCompact F r)

theorem kpArchimedeanSliceCompactFinite : KPArchimedeanSliceCompactFiniteStatement p P s g f := by
  intro hs hg hf
  let C := infiniteCompactPreimage p
  let W := FiniteVectors.orbitSpan ((Whittaker.rightTranslation ℂ E).comp C.subtype) f
  let : FiniteDimensional ℂ W := hf
  let L : (E → ℂ) →ₗ[ℂ] (GeneralLinear r F → ℂ) :=
    { toFun := fun h a => h (s a * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply (mem_kFiniteVectors_iff _ _ _).mpr
  refine Submodule.finiteDimensional_of_le (S₂ := W.map L) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  let t := P.component (p g)
  let a := P.offPlace (p g)
  let b := t⁻¹ * k.val * t
  let h := g⁻¹ * s k.val * g
  have hb : b ∈ unitaryCompact F r :=
    (unitaryCompact F r).mul_mem
      ((unitaryCompact F r).mul_mem ((unitaryCompact F r).inv_mem hg) k.property) hg
  have ha : P.component a = 1 := P.component_offPlace (p g)
  have he : P.inclusion r t * a = p g := P.inclusion_mul_offPlace (p g)
  have hp : p h = P.inclusion r b := by
    calc
      p h = (p g)⁻¹ * P.inclusion r k.val * p g := by simp [h, hs]
      _ = a⁻¹ * P.inclusion r b * a := by
        rw [← he, mul_inv_rev]
        simp only [b, map_mul, map_inv]
        group
      _ = _ := by rw [mul_assoc, (P.commute_inclusion ha b).eq, inv_mul_cancel_left]
  have hc : h ∈ C := by
    change p h ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
    rw [hp]
    let y := (archimedeanGLCoordinates K r).symm (P.mixedInclusion r b)
    have hy : AdelicGL.ofInfinite K r y = P.inclusion r b := rfl
    have hK := ((mem_standardCompact_iff K r (P.inclusion r b)).mp
      (P.inclusion_mem_standardCompact hb)).1
    rw [← hy, AdelicGL.infinite_ofInfinite] at hK
    exact ⟨y, hK, hy⟩
  refine ⟨Whittaker.rightTranslation ℂ E h f, Submodule.subset_span ⟨⟨h, hc⟩, rfl⟩, ?_⟩
  funext x
  change f ((s x * g) * h) = f (s (x * k.val) * g)
  rw [map_mul]
  congr 1
  dsimp only [h]
  group

/-- On a real rotation slice, a continuous compact-finite section has finitely many
integer Fourier modes when the rotation comes from a homomorphic local splitting. -/
theorem exists_trigPoly_kpArchimedeanSlice_of_isReal {v : NumberField.InfinitePlace K}
    (hv : v.IsReal) (p : E →* AdelicGL K r) (s : GeneralLinear r ℝ →* E)
    [TopologicalSpace E] [IsTopologicalGroup E] (hs : Continuous s)
    (hproj : ∀ a, p (s a) = (ArchimedeanPlaceModel.ofIsReal hv).inclusion r a)
    {g : E} (hg : (ArchimedeanPlaceModel.ofIsReal hv).component (p g) ∈ unitaryCompact ℝ r)
    {f : E → ℂ} (hf : Continuous f) (hfin : IsInfiniteCompactFinite p f)
    {i : ℕ} (hi : i + 1 < r) :
    ∃ D, (fun t => f (s (blockRotation r i t) * g)) ∈
      RealBlockFourierFinite.trigPoly D := by
  have hK := kpArchimedeanSliceCompactFinite p (ArchimedeanPlaceModel.ofIsReal hv) s g f hproj hg hfin
  have hcts : Continuous (fun x => f (s x * g)) := hf.comp (hs.mul continuous_const)
  obtain ⟨D, hD⟩ := RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors hi
    hcts hK
  exact ⟨D, by simpa only [mul_one] using hD 1 (one_mem (unitaryCompact ℝ r))⟩

end Langlands.KazhdanPatterson
