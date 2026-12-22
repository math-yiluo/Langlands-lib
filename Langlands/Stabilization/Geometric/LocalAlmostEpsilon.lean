import Langlands.Stabilization.Geometric.LocalEpsilon
import Langlands.Stabilization.Local.OrbitalExtension

/-! # The local maps of Arthur's Proposition 3.1 with values in almost compact classes -/

noncomputable section
open Filter Topology Set
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart

set_option autoImplicit false

universe u v w s t l

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w}

/-- An almost compact class built from a compact class has the same orbital values. -/
theorem eval_ofCompact (O : OrbitalChart D ι) (x : O.compact.Q) (i : ι) :
    O.almost.eval i (O.ofCompact x) = O.compact.eval i x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change O.value i (D.compactCut (point (O.ht i)) f) = O.value i f
  rw [O.atHeight]
  simp [point]

/-- The height slice of an almost compact class keeps the orbital values of that height. -/
theorem eval_component (O : OrbitalChart D ι) (y : B) (x : O.almost.Q) (i : ι) :
    O.compact.eval i (O.component y x) = point y (O.ht i) * O.almost.eval i x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change O.value i (D.slice y f) = point y (O.ht i) * O.value i (D.slice (O.ht i) f)
  by_cases h : O.ht i = y
  · subst h
    simp [point]
  · have e : D.compactCut (point y) (D.slice y f) = D.slice y f := by
      apply Subtype.ext
      funext g
      change point y (D.height g) * (point y (D.height g) * f.val g) =
        point y (D.height g) * f.val g
      by_cases hg : D.height g = y <;> simp [point, hg]
    rw [← e, O.atHeight]
    simp [point, h]

/-- Evaluation at a regular index lies in the local dual at its own class. -/
theorem eval_mem_geometricAt {A : Tests.{u,w}} {Z : Type s} [TopologicalSpace Z]
    {q : A.Index → Z} (i : A.Index) : A.eval i ∈ geometricAt A (classFilter q (q i)) := by
  rw [geometricAt, Submodule.mem_dualAnnihilator]
  intro x hx
  have hx' : ∀ᶠ j in classFilter q (q i), A.eval j x = 0 := hx
  rw [classFilter, Filter.eventually_comap] at hx'
  exact hx'.self_of_nhds i rfl

variable {Y : Type s} [TopologicalSpace Y] {p : ι → Y}

/-- Near a class, an almost compact class agrees with its slice at the height of that
class, when heights factor through a locally constant function of the class. -/
theorem eventually_eval_component (O : OrbitalChart D ι) {hY : Y → B}
    (hloc : IsLocallyConstant hY) (hht : ∀ i, O.ht i = hY (p i)) (x : O.almost.Q) (c : Y) :
    ∀ᶠ i in classFilter p c, O.compact.eval i (O.component (hY c) x) = O.almost.eval i x := by
  have h : ∀ᶠ i in classFilter p c, hY (p i) = hY c := (hloc.eventually_eq c).comap p
  filter_upwards [h] with i hi
  rw [eval_component, hht, hi]
  simp [point]

/-- The construction of Arthur, *A stable trace formula III*, Proposition 3.1, with values
in almost compact orbital classes. `Φ f` is the regular difference and `κ f` the almost
compact correction `c^E_M(f) - c_M(f)`. -/
theorem almostEpsilon_construction [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] (O : OrbitalChart D ι) (P : OrbitalSpace O.compact p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ i, O.ht i = hY (p i))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests O.compact (classFilter p c)))
    (g : Y → Dist O.compact →ₗ[ℂ] Dist O.compact)
    (hg : ∀ c, IsGerm O.compact (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (κ : H →ₗ[ℂ] O.almost.Q)
    (δ : ∀ c, H → geometricAt O.compact (classFilter p c) →ₗ[ℂ] ℂ)
    (expansion : ∀ f c, ∀ᶠ i in classFilter p c, Φ f i = δ c f (germAt (hg c) i))
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ i, Φ f i + O.almost.eval i (κ f) ≠ 0 → p i ∈ K) :
    (∃! ε : H →ₗ[ℂ] O.almost.Q, ∀ f i, O.almost.eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] O.almost.Q, (∀ f i, O.almost.eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range O.ofCompact) ∧
      ∀ f c (τ : geometricAt O.compact (classFilter p c)),
        τ.1 (O.component (hY c) (ε f)) = δ c f τ := by
  let κ₀ : H →ₗ[ℂ] (ι → ℂ) := LinearMap.pi (fun i => O.almost.eval i) ∘ₗ κ
  have hκ₀ : ∀ f i, κ₀ f i = O.almost.eval i (κ f) := fun _ _ => rfl
  obtain ⟨⟨cε, hcε, -⟩, hsing⟩ := epsilon_construction P hfin g hg Φ κ₀ δ expansion
    (fun f c => ⟨O.component (hY c) (κ f), eventually_eval_component O hloc hht (κ f) c⟩)
    bounded
  have key : ∀ ε : H →ₗ[ℂ] O.almost.Q, (∀ f i, O.almost.eval i (ε f) = Φ f i) →
      ∀ f, ε f + κ f = O.ofCompact (cε f) := fun ε hε f =>
    (orbitalQuotient O.almost).2 _ _ fun i => by
      rw [map_add, hε, eval_ofCompact, hcε, hκ₀]
  refine ⟨⟨O.ofCompact ∘ₗ cε - κ, fun f i => ?_, fun ε hε => ?_⟩, fun ε hε => ⟨fun f => ?_, ?_⟩⟩
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, eval_ofCompact, hcε, hκ₀,
      add_sub_cancel_right]
  · ext f
    rw [LinearMap.sub_apply, LinearMap.comp_apply, ← key ε hε f, add_sub_cancel_right]
  · exact ⟨cε f, (key ε hε f).symm⟩
  · intro f c τ
    refine hsing f c _ ?_ τ
    filter_upwards [eventually_eval_component O hloc hht (ε f) c] with i hi
    rw [hi, hε]

/-- Vanishing on a chosen set of induced elements of each local dual: the cuspidality of an
almost compact class, read on the height slice at each class. -/
def IsCuspidalOn (O : OrbitalChart D ι) (hY : Y → B)
    (Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))) (x : O.almost.Q) : Prop :=
  ∀ c, ∀ τ ∈ Ind c, τ.1 (O.component (hY c) x) = 0

/-- Cuspidality by descent (Arthur, *A stable trace formula III*, p. 34). Suppose that at
every induced element the singular difference is a sum over Levi subgroups of coefficients
times differences, that the coefficient of the top Levi vanishes, and that the differences
of the proper Levi subgroups vanish by induction. Then the local map is cuspidal. -/
theorem isCuspidalOn_of_descent (O : OrbitalChart D ι) {hY : Y → B}
    {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
    {H : Type t} (δ : ∀ c, H → geometricAt O.compact (classFilter p c) →ₗ[ℂ] ℂ)
    (x : O.almost.Q) (f : H)
    (hsing : ∀ c (τ : geometricAt O.compact (classFilter p c)),
      τ.1 (O.component (hY c) x) = δ c f τ)
    {𝓛 : Type l} [Fintype 𝓛] (top : 𝓛) (d : ∀ c, geometricAt O.compact (classFilter p c) → 𝓛 → ℂ)
    (Iε I : ∀ c, geometricAt O.compact (classFilter p c) → 𝓛 → ℂ)
    (descent : ∀ c, ∀ τ ∈ Ind c, δ c f τ = ∑ L, d c τ L * (Iε c τ L - I c τ L))
    (coeff : ∀ c, ∀ τ ∈ Ind c, d c τ top = 0)
    (induction : ∀ c, ∀ τ ∈ Ind c, ∀ L, L ≠ top → Iε c τ L = I c τ L) :
    IsCuspidalOn O hY Ind x := by
  intro c τ hτ
  rw [hsing, descent c τ hτ]
  refine Finset.sum_eq_zero fun L _ => ?_
  by_cases hL : L = top
  · rw [hL, coeff c τ hτ, zero_mul]
  · rw [induction c τ hτ L hL, sub_self, mul_zero]

end Langlands.Stabilization.Geometric
