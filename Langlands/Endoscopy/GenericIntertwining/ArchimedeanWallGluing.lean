import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPlancherel

/-! # One regular family across the imaginary wall coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Filter Function _root_.Topology
open scoped _root_.Topology

universe u v b c i

variable {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E] {π : E →L[ℂ] ℂ}

private theorem eq_by_transverse_limit (v : E) (hv : π v = 1) {t : E} (ht : (π t).re = 0)
    {f g : E → ℂ} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (he : ∀ x, (π x).re ≠ 0 → f x = g x) : f t = g t := by
  let p := fun r : ℝ => t + (r : ℂ) • v
  have h : Tendsto p (𝓝[≠] (0 : ℝ)) (𝓝 t) := by
    have hc : Continuous p := by unfold p; fun_prop
    simpa [p] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp h) (hg.tendsto.comp h)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact he (p r) (by simpa [p, hv, ht] using (show r ≠ 0 from hr))

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {r : E → P.ComplexDual} {s : E → Q.ComplexDual}
  {W U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}

/-- The chosen family agrees with the given family off the imaginary wall
coordinates and is regular and unitary above them. -/
def Regularizes (π : E →L[ℂ] ℂ)
    (W U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))) : Prop :=
  (∀ t, (π t).re ≠ 0 → U t = W t) ∧ ∀ t, (π t).re = 0 → UnitaryAt U t

theorem Regularizes.eq_of_continuousAt (h : Regularizes π W U) (v : E) (hv : π v = 1)
    {t : E} (hw : ∀ F L, ContinuousAt (pictureCoefficient (r t) (s t) W F L) t) :
    U t = W t := by
  by_cases ht : (π t).re = 0
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro F
    apply embed_injective τ (s t)
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have he := eq_by_transverse_limit v hv ht
      ((h.2 t ht).2.2 (r t) (s t) F L).continuousAt (hw F L)
      (fun x hx => by simp only [pictureCoefficient, h.1 x hx])
    simpa only [pictureCoefficient, inPicture_base] using! he
  · exact h.1 t ht

theorem Regularizes.eq_scaled {c : ℂ → ℂ}
    (h : Regularizes π (fun x => c (π x) • W x) U) (v : E) (hv : π v = 1)
    {t : E} (hc : ContinuousAt c (π t))
    (hw : ∀ F L, ContinuousAt (pictureCoefficient (r t) (s t) W F L) t) :
    U t = c (π t) • W t := by
  apply h.eq_of_continuousAt v hv
  intro F L
  have he : pictureCoefficient (r t) (s t) (fun x => c (π x) • W x) F L =
      fun x => c (π x) * pictureCoefficient (r t) (s t) W F L x := by
    funext x
    simp only [pictureCoefficient, inPicture_smul, map_smul, smul_eq_mul]
  rw [he]
  exact (hc.comp (f := π) π.continuous.continuousAt).mul (hw F L)

theorem Regularizes.unique {V : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
    (h : Regularizes π W U) (k : Regularizes π W V) (v : E) (hv : π v = 1) : U = V := by
  funext t
  by_cases ht : (π t).re = 0
  · have h' : Regularizes π V U :=
      ⟨fun x hx => (h.1 x hx).trans (k.1 x hx).symm, h.2⟩
    exact h'.eq_of_continuousAt v hv fun F L => ((k.2 t ht).2.2 _ _ F L).continuousAt
  · exact (h.1 t ht).trans (k.1 t ht).symm

/-- Choose on each imaginary fiber the extension constructed at its coordinate. -/
def glue (π : E →L[ℂ] ℂ) (W : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)))
    (H : ∀ _ : {z : ℂ // z.re = 0}, ∀ t,
      (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))) (t : E) :
    (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)) :=
  if h : (π t).re = 0 then H ⟨π t, h⟩ t else W t

theorem glue_regularizes (v : E) (hv : π v = 1)
    (H : ∀ _ : {z : ℂ // z.re = 0}, ∀ t,
      (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)))
    (he : ∀ a t, (π t).re ≠ 0 → H a t = W t)
    (hu : ∀ a t, π t = a.val → UnitaryAt (H a) t) : Regularizes π W (glue π W H) := by
  constructor
  · intro t ht
    exact dite_eq_right ht
  intro t ht
  let a : {z : ℂ // z.re = 0} := ⟨π t, ht⟩
  have h := hu a t rfl
  have heq : glue π W H t = H a t := dite_eq_left ht
  refine ⟨heq.symm ▸ h.1, ?_, ?_⟩
  · rw [heq]
    exact h.2.1
  intro x y F L
  apply (h.2.2 x y F L).congr
  filter_upwards [(h.2.2 x y F L).eventually_continuousAt] with w hw
  by_cases hw' : (π w).re = 0
  · let b : {z : ℂ // z.re = 0} := ⟨π w, hw'⟩
    have he' := eq_by_transverse_limit v hv hw' hw
      ((hu b w rfl).2.2 x y F L).continuousAt
      (fun u h' => by simp only [pictureCoefficient, he a u h', he b u h'])
    have hh : glue π W H w = H b w := dite_eq_left hw'
    simpa only [pictureCoefficient, hh] using he'
  · simp only [pictureCoefficient, he a w hw', glue, dite_eq_right hw']

variable {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {J : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
  {K : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))}
  {D : WallSpectrum}

theorem Along.scale {l : Filter ℂ} (hj : Along π l J A) (c : ℂ → ℂ) :
    Along π l (fun t => c (π t) • J t) (fun z => c z • A z) := by
  filter_upwards [hj] with z hz
  intro t ht x y
  exact LinearMap.ext fun F => by rw [inPicture_smul, inPicture_smul, ht, hz t ht]

set_option maxHeartbeats 1000000 in
/-- One family of regular values in both directions. The inverse identities
hold simultaneously above punctured neighborhoods of all wall coordinates. -/
theorem regularize_arthur
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (hp : Continuous p) (hq : Continuous q)
    (v : E) (hv : π v = 1) (hr : Continuous r) (hs : Continuous s)
    (hA : ∀ a : ℂ, a.re = 0 → Poles A a) (hB : ∀ a : ℂ, a.re = 0 → Poles B a)
    (hadj : ∀ a : ℂ, a.re = 0 → AdjointAlong A B a)
    (hpr : ∀ a, Plancherel D A B a) (hJ : ∀ a, Along π (𝓝[≠] a) J A)
    (hK : ∀ a, Along π (𝓝[≠] a) K B) :
    ∃ (U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)))
      (V : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))),
      Regularizes π (fun t => D.forward (π t) • J t) U ∧
      Regularizes π (fun t => D.backward (π t) • K t) V ∧
      (∀ t, (π t).re = 0 → LeftInverse (V t) (U t) ∧ RightInverse (V t) (U t)) ∧
      ∀ a, ∀ᶠ z in 𝓝[≠] a, ∀ t, π t = z → LeftInverse (V t) (U t) ∧ RightInverse (V t) (U t) := by
  have h (a : {z : ℂ // z.re = 0}) := (hpr a.val).extend a.property hσ hτ
    hp.continuousAt hq.continuousAt (hA _ a.property) (hB _ a.property)
    (hadj _ a.property) v hv hr hs (hJ _) (hK _)
  choose H L he hu hi using h
  let U := glue π (fun t => D.forward (π t) • J t) H
  let V := glue π (fun t => D.backward (π t) • K t) L
  have hU : Regularizes π (fun t => D.forward (π t) • J t) U :=
    glue_regularizes v hv H (fun a t ht => (he a t (fun e => ht (e ▸ a.property))).1)
      (fun a t ht => (hu a t ht).1)
  have hV : Regularizes π (fun t => D.backward (π t) • K t) V :=
    glue_regularizes v hv L (fun a t ht => (he a t (fun e => ht (e ▸ a.property))).2)
      (fun a t ht => (hu a t ht).2)
  have hInv (t : E) (ht : (π t).re = 0) : LeftInverse (V t) (U t) ∧ RightInverse (V t) (U t) := by
    simp only [U, V, glue, dite_eq_left ht]
    exact (hi ⟨π t, ht⟩).self_of_nhds t rfl
  refine ⟨U, V, hU, hV, hInv, fun a => ?_⟩
  filter_upwards [((hJ a).scale D.forward).inverse ((hK a).scale D.backward)
    (hpr a).inverse] with z hz
  intro t ht
  by_cases h' : (π t).re = 0
  · exact hInv t h'
  · rw [hU.1 t h', hV.1 t h']
    exact hz t ht

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
