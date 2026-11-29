import Langlands.GroupTheory.CentralCocycle
import Langlands.GroupTheory.CoveringBaseChange

/-! # Topology of a central covering pulled back and twisted by a continuous cocycle -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl projection)
open Topology

attribute [local instance] trivialCoefficientAction

universe u v w

variable {G : Type u} {H : Type v} {A : Type w} [Group G] [Group H] [CommGroup A]
  (C : CentralTwoCocycle G A) (D : CentralTwoCocycle H A) (f : H →* G)

local notation "E" => (NormalizedTwoCocycle.Extension (pointwiseMul (pullback C f) D))

/-- The fibre-product coordinates of the twisted pullback. -/
def twistedPullbackCoordinates (x : E) : C.Extension × H := (⟨x.left, f x.right⟩, x.right)

theorem twistedPullbackCoordinates_injective : Function.Injective (twistedPullbackCoordinates C D f) := by
  intro x y h
  exact NormalizedTwoCocycle.Extension.ext (congrArg (fun p : C.Extension × H => p.1.left) h) (congrArg Prod.snd h)

theorem range_twistedPullbackCoordinates :
    Set.range (twistedPullbackCoordinates C D f) = {p : C.Extension × H | p.1.right = f p.2} := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · intro hp
    exact ⟨⟨p.1.left, p.2⟩, Prod.ext (NormalizedTwoCocycle.Extension.ext rfl hp.symm) rfl⟩

private theorem twistedPullbackCoordinates_mul (x y : E) :
    twistedPullbackCoordinates C D f (x * y) =
      ((twistedPullbackCoordinates C D f x).1 * (twistedPullbackCoordinates C D f y).1 * inl C (D (x.right, y.right)),
        x.right * y.right) := by
  refine Prod.ext ?_ rfl
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left * y.left * (C (f x.right, f y.right) * D (x.right, y.right)) =
      x.left * y.left * C (f x.right, f y.right) * D (x.right, y.right) * C (f x.right * f y.right, 1)
    rw [NormalizedTwoCocycle.one_right, mul_one, mul_assoc (x.left * y.left)]
  · change f (x.right * y.right) = (f x.right * f y.right) * 1
    rw [map_mul, mul_one]

private theorem twistedPullbackCoordinates_inv (x : E) :
    twistedPullbackCoordinates C D f x⁻¹ =
      ((twistedPullbackCoordinates C D f x).1⁻¹ * inl C ((D (x.right⁻¹, x.right))⁻¹), x.right⁻¹) := by
  refine Prod.ext ?_ rfl
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left⁻¹ * (C (f x.right⁻¹, f x.right) * D (x.right⁻¹, x.right))⁻¹ =
      x.left⁻¹ * (C ((f x.right)⁻¹, f x.right))⁻¹ * (D (x.right⁻¹, x.right))⁻¹ * C ((f x.right)⁻¹, 1)
    rw [map_inv, NormalizedTwoCocycle.one_right, mul_one, mul_inv_rev, mul_assoc (x.left⁻¹)]
    exact congrArg (x.left⁻¹ * ·) (mul_comm _ _)
  · change f x.right⁻¹ = (f x.right)⁻¹ * 1
    rw [map_inv, mul_one]

variable (tC : TopologicalSpace C.Extension) [TopologicalSpace H]

/-- The induced topology comes from the ambient topological extension and the new base. -/
@[instance_reducible]
def twistedPullbackTopology : TopologicalSpace E :=
  let _ : TopologicalSpace C.Extension := tC
  TopologicalSpace.induced (twistedPullbackCoordinates C D f) inferInstance

private theorem continuous_twistedPullbackCoordinates :
    let _ : TopologicalSpace C.Extension := tC
    let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
    Continuous (twistedPullbackCoordinates C D f) :=
  continuous_induced_dom

/-- The base projection is continuous in the induced topology. -/
theorem continuous_twistedPullbackProjection :
    @Continuous E H (twistedPullbackTopology C D f tC) _ (projection ((C.pullback f).pointwiseMul D)) := by
  let _ : TopologicalSpace C.Extension := tC
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  exact continuous_snd.comp (continuous_twistedPullbackCoordinates C D f tC)

/-- The coefficient inclusion remains continuous. -/
theorem continuous_twistedPullbackInl [TopologicalSpace A] (hi : @Continuous A C.Extension _ tC (inl C)) :
    @Continuous A E _ (twistedPullbackTopology C D f tC) (inl ((C.pullback f).pointwiseMul D)) := by
  let _ : TopologicalSpace C.Extension := tC
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  apply continuous_induced_rng.mpr
  have heq (a : A) : twistedPullbackCoordinates C D f (inl ((C.pullback f).pointwiseMul D) a) = (inl C a, 1) := by
    exact Prod.ext (NormalizedTwoCocycle.Extension.ext rfl f.map_one) rfl
  simpa only [Function.comp_def, heq] using hi.prodMk (continuous_const (y := (1 : H)))

/-- Continuous twists of a topological central pullback give topological groups. -/
theorem isTopologicalGroup_twistedPullback [TopologicalSpace A] [ContinuousInv A] [IsTopologicalGroup H]
    (hC : @IsTopologicalGroup C.Extension tC _) (hi : @Continuous A C.Extension _ tC (inl C))
    (hD : Continuous (D : H × H → A)) : @IsTopologicalGroup E (twistedPullbackTopology C D f tC) _ := by
  let _ : TopologicalSpace C.Extension := tC
  have : IsTopologicalGroup C.Extension := hC
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  have hcoord := continuous_twistedPullbackCoordinates C D f tC
  have hfirst : Continuous (fun x : E => (twistedPullbackCoordinates C D f x).1) := continuous_fst.comp hcoord
  have hright : Continuous (fun x : E => x.right) := continuous_snd.comp hcoord
  change IsTopologicalGroup E
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    simp only [Function.comp_def, twistedPullbackCoordinates_mul]
    exact (((hfirst.comp continuous_fst).mul (hfirst.comp continuous_snd)).mul
      (hi.comp (hD.comp ((hright.comp continuous_fst).prodMk (hright.comp continuous_snd))))).prodMk
      ((hright.comp continuous_fst).mul (hright.comp continuous_snd))
  · apply continuous_induced_rng.mpr
    simp only [Function.comp_def, twistedPullbackCoordinates_inv]
    exact (hfirst.inv.mul (hi.comp (hD.comp (hright.inv.prodMk hright)).inv)).prodMk hright.inv

section Cover

open Set

variable [TopologicalSpace G]

/-- Every evenly covered chart of the ambient projection pulls back to a chart on the new base. -/
theorem isCoveringMap_twistedPullback (hf : Continuous f)
    (hC : @IsCoveringMap C.Extension G tC _ (projection C)) :
    @IsCoveringMap E H (twistedPullbackTopology C D f tC) _ (projection ((C.pullback f).pointwiseMul D)) := by
  let _ : TopologicalSpace C.Extension := tC
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  let hE := (twistedPullbackCoordinates_injective C D f).isEmbedding_induced
  let e : E ≃ₜ CoveringFibreProduct (projection C) f :=
    hE.toHomeomorph.trans (Homeomorph.setCongr (range_twistedPullbackCoordinates C D f))
  exact (CoveringFibreProduct.isCoveringMap_projection hC hf).comp_homeomorph e

/-- With a Hausdorff ambient base, the fibre-product chart is a closed embedding. -/
theorem isClosedEmbedding_twistedPullbackCoordinates [T2Space G] (hf : Continuous f)
    (hp : @Continuous C.Extension G tC _ (projection C)) :
    let _ : TopologicalSpace C.Extension := tC
    let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
    IsClosedEmbedding (twistedPullbackCoordinates C D f) := by
  let _ : TopologicalSpace C.Extension := tC
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  refine ⟨(twistedPullbackCoordinates_injective C D f).isEmbedding_induced, ?_⟩
  rw [range_twistedPullbackCoordinates]
  exact isClosed_eq (hp.comp continuous_fst) (hf.comp continuous_snd)

/-- Local compactness passes to the fibre-product topology. -/
theorem locallyCompactSpace_twistedPullback [T2Space G] [LocallyCompactSpace H] (hf : Continuous f)
    (hp : @Continuous C.Extension G tC _ (projection C)) (hK : @LocallyCompactSpace C.Extension tC) :
    @LocallyCompactSpace E (twistedPullbackTopology C D f tC) := by
  let _ : TopologicalSpace C.Extension := tC
  have : LocallyCompactSpace C.Extension := hK
  let _ : TopologicalSpace E := twistedPullbackTopology C D f tC
  exact (isClosedEmbedding_twistedPullbackCoordinates C D f tC hf hp).locallyCompactSpace

end Cover

end Langlands.CentralTwoCocycle
