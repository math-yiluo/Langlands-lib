import Langlands.Endoscopy.Generic.TwistedCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Constructing the twisted coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter
open scoped _root_.Topology

universe g h f

namespace TwistedCoordinates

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

variable [CompleteSpace E]

private theorem chart (he : ChartAddition F e) {u : E → G}
    (hu : Tangent e u (ContinuousLinearMap.id F E)) {V : Set E} (hV : V ∈ 𝓝 0) :
    ∃ c : OpenPartialHomeomorph E G, 0 ∈ c.source ∧ c 0 = 1 ∧
      (∀ x ∈ c.source, x ∈ V ∧ c x = u x) ∧
      HasStrictFDerivAt (fun p : E × E => c.symm (c p.1 * e p.2) - (p.1 + p.2))
        (0 : (E × E) →L[F] E) 0 := by
  have hd : HasStrictFDerivAt (fun x => e.symm (u x))
      (ContinuousLinearEquiv.refl F E : E →L[F] E) 0 := hu.2.2
  have hz : e.symm (u 0) = 0 := by rw [hu.1, ← he.2.1, e.left_inv he.1]
  have hu0 : u 0 ∈ e.target := by rw [hu.1, ← he.2.1]; exact e.map_source he.1
  let d := (hd.toOpenPartialHomeomorph _).trans e
  have hd0 : 0 ∈ d.source := ⟨hd.mem_toOpenPartialHomeomorph_source,
    show e.symm (u 0) ∈ e.source by rw [hz]; exact he.1⟩
  obtain ⟨W, hW, hWo, hW0⟩ := mem_nhds_iff.mp (inter_mem hV (hu.2.1 (e.open_target.mem_nhds hu0)))
  let c := d.restrOpen W hWo
  have hc0 : 0 ∈ c.source := ⟨hd0, hW0⟩
  have hc : ∀ x ∈ c.source, c x = u x := fun _ hx => e.right_inv (hW hx.2).2
  have hc1 := (hc 0 hc0).trans hu.1
  refine ⟨c, hc0, hc1, fun x hx => ⟨(hW hx.2).1, hc x hx⟩, ?_⟩
  have hi : HasStrictFDerivAt (fun x => c.symm (e x)) (ContinuousLinearMap.id F E) 0 := by
    have hleft : ∀ᶠ x in 𝓝 0, c.symm (e (e.symm (u x))) = x := by
      filter_upwards [c.open_source.mem_nhds hc0] with x hx
      rw [e.right_inv (hW hx.2).2, ← hc x hx, c.left_inv hx]
    have h := hd.to_local_left_inverse (g := fun x => c.symm (e x)) hleft
    rw [hz] at h
    exact h
  let X := ContinuousLinearMap.fst F E E
  let Y := ContinuousLinearMap.snd F E E
  have hx : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [map_zero] using X.continuous.tendsto 0
  have hcX : Tangent e (fun p => c (X p)) X := by
    refine ⟨hc1, (c.continuousAt (by rw [map_zero]; exact hc0)).comp
      X.continuous.continuousAt, ?_⟩
    have hd' : HasStrictFDerivAt (fun x => e.symm (u x)) (ContinuousLinearMap.id F E) (X 0) := by
      rw [map_zero]; exact hu.2.2
    apply (hd'.comp 0 X.hasStrictFDerivAt).congr_of_eventuallyEq
    filter_upwards [hx (c.open_source.mem_nhds hc0)] with p hp
    rw [hc _ hp]
  let w := fun p => c (X p) * e (Y p)
  have hw : Tangent e w (X + Y) := mul he hcX (linear he Y)
  have hw0 : e.symm (w 0) = 0 := by rw [hw.1, ← he.2.1, e.left_inv he.1]
  have hi' : HasStrictFDerivAt (fun x => c.symm (e x)) (ContinuousLinearMap.id F E)
      (e.symm (w 0)) := by rw [hw0]; exact hi
  have hsum : HasStrictFDerivAt (fun p => c.symm (w p)) (X + Y) 0 := by
    apply (hi'.comp 0 hw.2.2).congr_of_eventuallyEq
    have hw1 : w 0 ∈ e.target := by rw [hw.1, ← hu.1]; exact hu0
    filter_upwards [hw.2.1 (e.open_target.mem_nhds hw1)] with p hp
    rw [e.right_inv hp]
  have hh := hsum.sub (X + Y).hasStrictFDerivAt
  rw [sub_self] at hh
  exact hh

end TwistedCoordinates

open TwistedCoordinates in
theorem twistedCoordinates : TwistedCoordinatesStatement.{g,h} := by
  intro F _ _ M T _ _ _ _ _ _ G _ _ _ H _ _ θ ι e f g he hf0 hf1 hι hθ
  let X := ContinuousLinearMap.fst F M T
  let Y := ContinuousLinearMap.snd F M T
  let i := ContinuousLinearMap.inl F M T
  let j := ContinuousLinearMap.inr F M T
  let P := (2 : F)⁻¹ • X
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by simpa only [map_zero] using Y.continuous.tendsto 0
  have hp : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [map_zero] using P.continuous.tendsto 0
  let V := {p : M × T | p.2 ∈ f.source ∧ ι (f p.2) = e (0,p.2)}
  have hv : V ∈ 𝓝 0 := inter_mem (hy (f.open_source.mem_nhds hf0)) (hy hι)
  have hd := TwistedCoordinates.mul he (linear he (i.comp X)) (linear he (j.comp Y))
  have hid : i.comp X + j.comp Y = ContinuousLinearMap.id F (M × T) := by
    ext p <;> simp [i, j, X, Y]
  rw [hid] at hd
  obtain ⟨d, hd0, _, hde, _⟩ := chart he hd hv
  let a : M ≃ₜ M := Homeomorph.smul (Units.mk0 (2 : F) two_ne_zero)⁻¹
  let b := a.toOpenPartialHomeomorph.prod f.symm
  let r := b.trans d
  have hr0 : (0,1) ∈ r.source := by
    refine ⟨⟨Set.mem_univ _, show (1 : H) ∈ f.target by rw [← hf1]; exact f.map_source hf0⟩, ?_⟩
    change ((2 : F)⁻¹ • (0 : M), f.symm 1) ∈ d.source
    rw [smul_zero, ← hf1, f.left_inv hf0]
    exact hd0
  have hre : ∀ p ∈ r.source, r p = g p.1 * ι p.2 := by
    intro p h
    obtain ⟨⟨_, hi⟩, h'⟩ := hde (b p) h.2
    change ι (f (f.symm p.2)) = e (0, f.symm p.2) at hi
    rw [f.right_inv h.1.2] at hi
    change d (b p) = g p.1 * ι p.2
    rw [h', hi]
    rfl
  have hq := TwistedCoordinates.mul he (TwistedCoordinates.mul he (linear he (i.comp P))
    (linear he (j.comp Y))) (linear he (i.comp P))
  have hid' : i.comp P + j.comp Y + i.comp P = ContinuousLinearMap.id F (M × T) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · change (2 : F)⁻¹ • p.1 + 0 + (2 : F)⁻¹ • p.1 = p.1
      rw [add_zero, ← two_smul F, smul_inv_smul₀ two_ne_zero]
    · change (0 : T) + p.2 + 0 = p.2
      rw [zero_add, add_zero]
  rw [hid'] at hq
  let W := {p : M × T | (θ (g p.1))⁻¹ = g p.1}
  have hw : W ∈ 𝓝 0 := hp hθ
  obtain ⟨q, hq0, hq1, hqe, hdiff⟩ := chart he hq (inter_mem hv hw)
  have hqr : ∀ p ∈ q.source, p.2 ∈ f.source ∧ q p = g p.1 * ι (f p.2) * (θ (g p.1))⁻¹ := by
    intro p h
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hqe p h
    change (θ (g p.1))⁻¹ = g p.1 at h₃
    refine ⟨h₁, ?_⟩
    rw [h₄, h₂, h₃]
    rfl
  refine ⟨r, q, hr0, hre, hq0, hq1, hqr, ?_, hdiff⟩
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using i.continuous.tendsto 0
  have heq : ∀ x, i x ∈ q.source → q (i x) = g x * (θ (g x))⁻¹ := by
    intro x hx
    rw [(hqr _ hx).2]
    change g x * ι (f 0) * (θ (g x))⁻¹ = _
    rw [hf1, map_one, mul_one]
  refine ⟨i ⁻¹' q.source, hi (q.open_source.mem_nhds hq0), ?_⟩
  intro x hx y hy hxy
  exact congrArg Prod.fst (q.injOn hx hy ((heq x hx).trans (hxy.trans (heq y hy).symm)))

end Langlands.Endoscopy.Generic
