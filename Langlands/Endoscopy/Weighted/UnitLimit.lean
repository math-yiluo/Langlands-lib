import Langlands.Endoscopy.Weighted.OrbitalBasis
import Langlands.Endoscopy.Weighted.IntervalDescent

/-! Linear realization of the limiting prescription on orbit representatives. -/

noncomputable section
open Filter Topology MeasureTheory Module Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm Unramified OrbitalGerm LeviRootRow
universe u v s w t m l₁ l₂ l₃

namespace Unramified
variable {T : Type t} (l : Filter T)

/-- The domain on which the scalar limit is determined. -/
def convergentFamilies : Submodule ℂ (T → ℂ) where
  carrier := {f | ∃ c, Tendsto f l (𝓝 c)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, ha.add hb⟩
  smul_mem' := by
    rintro c f ⟨a, ha⟩
    exact ⟨c • a, ha.const_smul c⟩

variable [l.NeBot]

def limitOnConvergent : convergentFamilies l →ₗ[ℂ] ℂ where
  toFun f := limUnder l f.val
  map_add' f g := ((tendsto_nhds_limUnder f.property).add
    (tendsto_nhds_limUnder g.property)).limUnder_eq
  map_smul' c f := ((tendsto_nhds_limUnder f.property).const_smul c).limUnder_eq

/-- An auxiliary linear extension, used only where the limit exists. -/
def linearLimit : (T → ℂ) →ₗ[ℂ] ℂ := (limitOnConvergent l).exists_extend.choose

theorem linearLimit_eq {f : T → ℂ} {c : ℂ} (h : Tendsto f l (𝓝 c)) :
    linearLimit l f = c := by
  have he := LinearMap.congr_fun (limitOnConvergent l).exists_extend.choose_spec
    (⟨f, c, h⟩ : convergentFamilies l)
  exact he.trans h.limUnder_eq

end Unramified

namespace OrbitalGerm.OrbitalSpace.PointMeasures
variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {O : OrbitalSpace B q} (M : O.PointMeasures)
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {T : Type t} (l : Filter T) [l.NeBot]

/-- Interpolate entire shifted families in the distribution argument. -/
def interpolate : (O.RelevantOrbit → T → ℂ) →ₗ[ℂ] Dist B →ₗ[ℂ] T → ℂ :=
  (M.extendValues (fun k => (LinearMap.proj k : (O.RelevantOrbit → T → ℂ) →ₗ[ℂ] T → ℂ))).flip

theorem interpolate_apply (w : O.RelevantOrbit → T → ℂ) (k : O.RelevantOrbit) :
    M.interpolate w (M.basicValue k) = w k := by
  unfold interpolate
  rw [LinearMap.flip_apply, M.extendValues_apply]
  rfl

/-- The linear form determined on the geometric subspace by the limits of
convergent families on the chosen orbit representatives. -/
def limitForm : (O.RelevantOrbit → T → ℂ) →ₗ[ℂ] Form B :=
  (LinearMap.compRight ℂ (linearLimit l)).comp M.interpolate

theorem limitForm_apply {w : O.RelevantOrbit → T → ℂ} {k : O.RelevantOrbit} {c : ℂ}
    (h : Tendsto (w k) l (𝓝 c)) : M.limitForm l w (M.basicValue k) = c := by
  change linearLimit l (M.interpolate w (M.basicValue k)) = c
  rw [M.interpolate_apply]
  exact linearLimit_eq l h

/-- All geometric inputs inherit convergence by finite linearity. -/
theorem limitForm_tendsto (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) {w : O.RelevantOrbit → T → ℂ}
    (h : ∀ k, ∃ c, Tendsto (w k) l (𝓝 c)) {τ : Dist B}
    (hτ : τ ∈ geometric B (classFilter q)) :
    Tendsto (M.interpolate w τ) l (𝓝 (M.limitForm l w τ)) := by
  rw [← M.span_basicValue hu] at hτ
  induction hτ using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨k, rfl⟩ := hη
    obtain ⟨c, hc⟩ := h k
    rw [M.interpolate_apply, M.limitForm_apply l hc]
    exact hc
  | zero => rw [map_zero, map_zero]; exact tendsto_const_nhds
  | add x y _ _ hx hy => rw [map_add, map_add]; exact hx.add hy
  | smul a x _ hx => rw [map_smul, map_smul]; exact hx.const_smul a

theorem limitForm_unique (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) {w : O.RelevantOrbit → T → ℂ}
    {J : Form B} (h : ∀ k, Tendsto (w k) l (𝓝 (J (M.basicValue k))))
    {τ : Dist B} (hτ : τ ∈ geometric B (classFilter q)) : M.limitForm l w τ = J τ :=
  M.eq_on_geometric hu (fun k => M.limitForm_apply l (h k)) hτ

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : UnitVolume G) (Z : TwistedSpace G X)
  (x₀ : X) (hx : μ.K.map (Z.ad x₀).toMonoidHom = μ.K)

/-- Construct the ordinary form from test-linear shifted sums. Only the
convergent specializations on geometric distributions are intrinsic. -/
def limitOrdinary (W : Measure G → (X → ℂ) →ₗ[ℂ] O.RelevantOrbit → T → ℂ) : Ordinary B where
  G := G
  measure := μ
  X := X
  space := Z
  point := x₀
  normalizes := hx
  J ν := (M.limitForm l).comp (W ν)

theorem limitOrdinary_r (W : Measure G → (X → ℂ) →ₗ[ℂ] O.RelevantOrbit → T → ℂ) :
    (M.limitOrdinary l μ Z x₀ hx W).r = M.limitForm l
      (W μ.μ (((Z.chart x₀) '' (μ.K : Set G)).indicator fun _ => 1)) := rfl

variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {R : LeviRootRow A H}
  {Ω I : Type} [Fintype Ω] [Fintype I] {S : Finset (I → ℤ)} {x : Ω → E} {χ : Ω → I → ℤ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r : R.RootList L S x χ} {c : Ω → ℝ} {J : ↥(segment L H) → Torus F I → ℂ}

theorem normalized_of_shifted (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j)
    (hS : SeparatesConstants F S) [NeBot (𝓝[positions F S] 1)]
    {w : O.RelevantOrbit → Torus F I → ℂ} {η : Dist B}
    (h : r.OnOrbit.{t,m,w,l₁,l₂,l₃} c J)
    (he : M.interpolate w η =ᶠ[𝓝[positions F S] 1] intervalSum A x χ c J) :
    r.Normalized.{w,t,m,l₁,l₂,l₃} c J (M.limitForm (𝓝[positions F S] 1) w η) := by
  refine ⟨h, ?_⟩
  exact linearLimit_eq _ ((h.normalization joins hS).1.congr' he.symm)

end OrbitalGerm.OrbitalSpace.PointMeasures
namespace LeviRootRow
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H L : ι} {Ω I : Type} [Fintype Ω] [Fintype I]
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Form the shifted sum before choosing a test, allowing the directions
and their weights to depend on the orbit representative. -/
def intervalTests (A : LeviSpaces ι E) (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ)
    (J : ↥(segment L H) → Torus F I → V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] Torus F I → ℂ where
  toFun f := intervalSum A x χ c (fun R i => J R i f)
  map_add' f g := by
    funext a
    simp only [intervalSum, map_add, mul_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a f := by
    funext b
    simp only [intervalSum, map_smul, mul_smul_comm, Pi.smul_apply, Finset.smul_sum,
      RingHom.id_apply]

end LeviRootRow
end Langlands.Endoscopy.Weighted
