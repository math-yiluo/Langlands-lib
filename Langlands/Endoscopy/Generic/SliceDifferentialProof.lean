import Langlands.Endoscopy.Generic.SliceDifferential
import Langlands.Endoscopy.Generic.SliceModulusProof
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped _root_.Topology

universe g h f

namespace SliceDifferential

variable {F : Type f} [NontriviallyNormedField F]
  {E Z : Type} [NormedAddCommGroup E] [NormedSpace F E]
  [NormedAddCommGroup Z] [NormedSpace F Z]
  {G : Type g} [Group G] [TopologicalSpace G]

private def Tangent (e : OpenPartialHomeomorph E G) (u : Z → G) (A : Z →L[F] E) : Prop :=
  u 0 = 1 ∧ ContinuousAt u 0 ∧ HasStrictFDerivAt (fun z => e.symm (u z)) A 0

variable {e : OpenPartialHomeomorph E G}

private theorem linear (he : ChartAddition F e) (A : Z →L[F] E) :
    Tangent e (fun z => e (A z)) A := by
  have h : A 0 ∈ e.source := by rw [map_zero]; exact he.1
  refine ⟨by simp only [map_zero, he.2.1], (e.continuousAt h).comp A.continuous.continuousAt,
    A.hasStrictFDerivAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [A.continuous.continuousAt (e.open_source.mem_nhds h)] with z hz
  exact (e.left_inv hz).symm

variable [IsTopologicalGroup G]

private theorem mul (he : ChartAddition F e) {u v : Z → G} {A B : Z →L[F] E}
    (hu : Tangent e u A) (hv : Tangent e v B) :
    Tangent e (fun z => u z * v z) (A + B) := by
  refine ⟨by simp only [hu.1, hv.1, one_mul], hu.2.1.mul hv.2.1, ?_⟩
  have he1 : (1 : G) ∈ e.target := he.2.1 ▸ e.map_source he.1
  have hu0 : u 0 ∈ e.target := hu.1.symm ▸ he1
  have hv0 : v 0 ∈ e.target := hv.1.symm ▸ he1
  let p := fun z => (e.symm (u z),e.symm (v z))
  have hp : HasStrictFDerivAt p (A.prod B) 0 := hu.2.2.prodMk hv.2.2
  have hp0 : p 0 = 0 := by simp only [p, hu.1, hv.1, ← he.2.1, e.left_inv he.1]; rfl
  have hd := he.2.2
  have hd' : HasStrictFDerivAt (fun w : E × E => e.symm (e w.1 * e w.2) - (w.1 + w.2))
      (0 : E × E →L[F] E) (p 0) := by rw [hp0]; exact hd
  have hh := (hd'.comp 0 hp).add (hu.2.2.add hv.2.2)
  rw [ContinuousLinearMap.zero_comp, zero_add] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hu.2.1 (e.open_target.mem_nhds hu0), hv.2.1 (e.open_target.mem_nhds hv0)]
    with z hz hz'
  simp only [p, Pi.add_apply, sub_add_cancel, e.right_inv hz, e.right_inv hz']

variable {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {T : Type} [NormedAddCommGroup T] [NormedSpace F T] {b : OpenPartialHomeomorph T H}

private theorem pair {u : Z → G} {v : Z → H} {A : Z →L[F] E} {B : Z →L[F] T}
    (hu : Tangent e u A) (hv : Tangent b v B) (w : Z → G × H) (D : Z ≃L[F] E × T)
    (hd : ∀ z, D z = (A z,B z))
    (heq : ∀ᶠ z in 𝓝 (0 : Z), (w 0)⁻¹ * w z = (u z,v z)) :
    ContinuousAt w 0 ∧ HasStrictFDerivAt (fun z => (e.prod b).symm ((w 0)⁻¹ * w z))
      (D : Z →L[F] E × T) 0 := by
  constructor
  · have h : ContinuousAt (fun z => w 0 * (u z,v z)) 0 :=
      continuousAt_const.mul (hu.2.1.prodMk hv.2.1)
    apply h.congr_of_eventuallyEq
    filter_upwards [heq] with z hz
    exact (inv_mul_eq_iff_eq_mul.mp hz)
  · have hD : (D : Z →L[F] E × T) = A.prod B := ContinuousLinearMap.ext hd
    rw [hD]
    apply (hu.2.2.prodMk hv.2.2).congr_of_eventuallyEq
    filter_upwards [heq] with z hz
    rw [hz]
    rfl

end SliceDifferential

open SliceDifferential in
theorem sliceDifferential : SliceDifferentialStatement.{g,h,f} := by
  intro F _ M T _ _ _ _ _ _ _ _ _ _ G _ _ _ H _ _ _ θ ι m e b C L he hb hι hθ hm hl c
  let X := (ContinuousLinearMap.fst F M T).comp (ContinuousLinearMap.fst F (M × T) T)
  let Y := (ContinuousLinearMap.snd F M T).comp (ContinuousLinearMap.fst F (M × T) T)
  let Z := ContinuousLinearMap.snd F (M × T) T
  let i := ContinuousLinearMap.inl F M T
  let j := ContinuousLinearMap.inr F M T
  let D := ContinuousLinearMap.id F T - L
  let P := (C : M →L[F] M) - ContinuousLinearMap.id F M
  have hx : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [map_zero] using X.continuous.tendsto 0
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by simpa only [map_zero] using Y.continuous.tendsto 0
  have hz : Tendsto Z (𝓝 0) (𝓝 0) := by simpa only [map_zero] using Z.continuous.tendsto 0
  have he0 : e (0,0) = 1 := he.2.1
  have hb0 := hb.2.1
  obtain ⟨A, B, ha, hd, hA, hB⟩ := sliceModulus C D
  refine ⟨A, B, ?_, ?_, by rw [hA, hB]; simp⟩
  · have ha₁ := SliceDifferential.mul he (linear he (i.comp X)) (linear he (j.comp Z))
    have ha₂ := SliceDifferential.mul hb (SliceDifferential.mul hb
      (linear hb (-(L.comp Z))) (linear hb Y)) (linear hb Z)
    refine pair ha₁ ha₂ (sliceSource ι c b) A ?_ ?_
    · rintro ⟨⟨x,y⟩,z⟩
      rw [ha]
      change ((x,z),y + (z - L z)) = ((x,0) + (0,z), -L z + y + z)
      simp [sub_eq_add_neg, add_left_comm, add_comm]
    · filter_upwards [hz hι, hz hl] with p hp hp'
      change ι (b p.2) = e (0,p.2) at hp
      change m⁻¹ * (b p.2)⁻¹ * m = b (-L p.2) at hp'
      have hs : sliceSource ι c b 0 = (1,m) := by simp [sliceSource, c, he0, hb0]
      rw [hs]
      apply Prod.ext
      · change (1 : G)⁻¹ * (e (p.1.1,0) * ι (b p.2)) = e (p.1.1,0) * e (0,p.2)
        rw [inv_one, one_mul, hp]
      · change m⁻¹ * ((b p.2)⁻¹ * (m * b p.1.2) * b p.2) = b (-L p.2) * b p.1.2 * b p.2
        rw [← hp']
        simp only [mul_assoc]
  · have hd₁ := SliceDifferential.mul he (SliceDifferential.mul he
      (linear he (i.comp (P.comp X))) (linear he (j.comp Y))) (linear he (i.comp X))
    have hd₂ := linear hb Z
    refine pair hd₁ hd₂ (sliceTarget θ ι c b) B ?_ ?_
    · rintro ⟨⟨x,y⟩,z⟩
      rw [hd]
      change ((C x,y),z) = ((C x - x,0) + (0,y) + (x,0),z)
      simp
    · filter_upwards [hy hι, hx hθ, hx hm] with p hp hp' hp''
      change ι (b p.1.2) = e (0,p.1.2) at hp
      change (θ (e (p.1.1,0)))⁻¹ = e (p.1.1,0) at hp'
      change (ι m)⁻¹ * e (p.1.1,0) * ι m = e (C p.1.1 - p.1.1,0) at hp''
      have hs : sliceTarget θ ι c b 0 = (ι m,1) := by simp [sliceTarget, c, he0, hb0]
      rw [hs]
      apply Prod.ext
      · change (ι m)⁻¹ * (e (p.1.1,0) * ι (m * b p.1.2) * (θ (e (p.1.1,0)))⁻¹) =
          e (C p.1.1 - p.1.1,0) * e (0,p.1.2) * e (p.1.1,0)
        rw [map_mul, hp, hp', ← hp'']
        simp only [mul_assoc]
      · change (1 : H)⁻¹ * b p.2 = b p.2
        rw [inv_one, one_mul]

end Langlands.Endoscopy.Generic
