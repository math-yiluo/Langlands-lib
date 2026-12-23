import Langlands.Endoscopy.GeometricTransfer.RayInversion
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Detection of chamber expansions by regular directions -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace RayJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous term of the expansion at the origin. -/
def homogeneous (f : E → ℂ) (n : ℕ) (v : E) : ℂ :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => v)

theorem line_coeff {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) (v : E) :
    coeff (fun t : ℝ => f (t • v)) n = homogeneous f n v := by
  let g := ContinuousLinearMap.toSpanSingleton ℝ v
  obtain ⟨u, hu, hd⟩ := (contDiffAt_infty.mp hf n).contDiffOn le_rfl (by simp)
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp hu
  have hp : IsOpen (g ⁻¹' s) := ho.preimage g.continuous
  have hm : g 0 ∈ s := by rw [map_zero]; exact hz
  have h := g.iteratedFDerivWithin_comp_right (hd.mono hs) ho.uniqueDiffOn hp.uniqueDiffOn hm
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hp (show (0 : ℝ) ∈ g ⁻¹' s from hm),
    iteratedFDerivWithin_of_isOpen n ho hm, map_zero] at h
  change coeff (f ∘ g) n = _
  rw [coeff, iteratedDeriv_eq_iteratedFDeriv, h]
  simp [homogeneous, g]

theorem homogeneous_analytic (f : E → ℂ) (n : ℕ) :
    AnalyticOnNhd ℝ (homogeneous f n) univ := by
  let d : E →L[ℝ] (Fin n → E) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  intro x _
  exact (analyticAt_const (v := (n.factorial : ℝ)⁻¹)).smul
    ((iteratedFDeriv ℝ n f 0).analyticAt.comp (d.analyticAt x))

theorem homogeneous_zero {f : E → ℂ} {Ω : Set E} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (n : ℕ) (h : ∀ v ∈ Ω, homogeneous f n v = 0) : homogeneous f n = 0 := by
  obtain ⟨x, hx⟩ := hne
  apply (homogeneous_analytic f n).eq_of_eventuallyEq (fun _ _ => analyticAt_zero) (z₀ := x)
  filter_upwards [ho.mem_nhds hx] with v hv
  exact h v hv

end RayJet

namespace ArchOrbital
open RayJet
universe u v w

/-- One chamber chart at a semisimple point. The open set of directions
need only be a nonempty open part of the regular chamber. -/
structure Chamber (A : ArchOrbital.{u,v,w}) where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  Ω : Set E
  openSet : IsOpen Ω
  nonempty : Ω.Nonempty
  point : Ω → ℝ → A.tests.Index
  extend : A.Q → E → ℂ
  smooth : ∀ x, ContDiffAt ℝ ∞ (extend x) 0
  evaluates : ∀ x (v : Ω), ∀ᶠ t in 𝓝[>] (0 : ℝ),
    extend x (t • v.val) = A.tests.eval (point v t) x
  continuous : ∀ n (v : Ω), Continuous (fun f => homogeneous (extend (A.proj f)) n v.val)

namespace Chamber
attribute [scoped instance] norm space
variable {A : ArchOrbital.{u,v,w}} (C : A.Chamber)

def ray (v : C.Ω) : A.Ray where
  point := C.point v
  extend x t := C.extend x (t • v.val)
  smooth x := by
    have h := C.smooth x
    apply ContDiffAt.comp (f := fun t : ℝ => t • v.val) (g := C.extend x)
    · simpa using h
    · exact contDiffAt_id.smul contDiffAt_const
  evaluates x := C.evaluates x v
  continuous n := by
    simp_rw [line_coeff (C.smooth _) n v.val]
    exact C.continuous n v

theorem read_ray (x : A.Q) (v : C.Ω) (n : ℕ) :
    (C.ray v).read n x = homogeneous (C.extend x) n v.val :=
  line_coeff (C.smooth x) n v.val

theorem flat (x : A.Q) (h : ∀ v : C.Ω, ∀ n, (C.ray v).read n x = 0) :
    ∀ n, homogeneous (C.extend x) n = 0 := by
  intro n
  apply homogeneous_zero C.openSet C.nonempty
  intro v hv
  exact (C.read_ray x ⟨v, hv⟩ n).symm.trans (h _ n)

variable {D : Type} (charts : D → A.Chamber) {S : Set A.X}
  (over : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)

/-- The directional coordinates on all the chart patches. -/
def regular : A.Local S →L[ℂ] (Σ d, (charts d).Ω) × ℕ → ℂ :=
  Ray.coordinates (fun p => (charts p.1).ray p.2) (fun p => over p.1 p.2)

theorem regular_zero (x : A.Q) :
    regular charts over (A.localize S x) = 0 ↔
      ∀ d n, homogeneous ((charts d).extend x) n = 0 := by
  constructor
  · intro h d
    exact (charts d).flat x fun v n => congrFun h (⟨d, v⟩, n)
  · intro h
    funext p
    exact ((charts p.1.1).read_ray x p.1.2 p.2).trans (congrFun (h p.1.1 p.2) p.1.2.val)

theorem regular_injective
    (full : ∀ x, (∀ d n, homogeneous ((charts d).extend x) n = 0) → A.localize S x = 0) :
    Function.Injective (regular charts over) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨x, rfl⟩ := (A.germKernel S).mkQ_surjective z
  exact full x ((regular_zero charts over x).mp hz)

variable {I : Type*} {B : I → ArchOrbital.{u,v,w}}
  {U : ∀ i, Set (B i).X} {L : ∀ i, A.Q →L[ℂ] (B i).Q}

/-- Inversion on any regular open patches suffices when the full chamber
expansions detect the localization. -/
def directions
    (full : ∀ x, (∀ d n, homogeneous ((charts d).extend x) n = 0) → A.localize S x = 0)
    (inv : ∀ d (v : (charts d).Ω), Ray.Inversion U L ((charts d).ray v)) :
    Ray.Directions S U L where
  D := Σ d, (charts d).Ω
  ray p := (charts p.1).ray p.2
  over p := over p.1 p.2
  separates := regular_injective charts over full
  inverse p := inv p.1 p.2

end Chamber
end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
