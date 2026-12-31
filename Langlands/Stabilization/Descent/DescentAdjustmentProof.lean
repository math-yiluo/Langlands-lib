import Langlands.Stabilization.Descent.DescentAdjustment

/-! # Cancellation and adelic adjustment in MW VII.6.9 (7) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Filter DescentSquare DescentDiagram DescentAdjustment
open scoped RestrictedProduct

universe u v

private theorem cancel_change {L : DescentSquare.{u}} {P : L.Ambient} (z : LocalChange P) :
    L.q3.cycles z.sharp * z.change = 1 := by
  apply Subtype.ext
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) ?_)
  · change z.sharp.val.2.1 σ * z.change.val.2.1 σ = 1
    apply P.injSC
    rw [map_mul, map_one, z.sharpB, z.changeB]
    group
  · change L.n z.sharp.val.2.2 * z.change.val.2.2 = 1
    apply L.inj
    rw [z.sharpC, map_mul, L.twist, z.changeC, map_one, div_mul_div_cancel, div_self']

variable {ι : Type v} {M : ι → DescentSquare.{u}} (R : Places M)

private theorem prepare (hr : R.Laws) (x : Πʳ i, [R.G i, R.K i]) (y : ∀ i, R.C i) :
    ∃ h k, R.Prepared h k ∧ ∀ i, R.f i (h i) * R.b i (k i) = R.f i (x i) * R.b i (y i) := by
  classical
  obtain ⟨hv, hg, ht, _, _⟩ := hr
  let A (i : ι) := i ∉ R.V ∧ ∃ t ∈ R.torus i, R.b i t = R.f i (x i) * R.b i (y i)
  have ha : ∀ᶠ i in cofinite, A i := by
    filter_upwards [R.V.eventually_cofinite_notMem, x.eventually, hg, ht] with i hi hx h₁ h₂
    obtain ⟨k, hk⟩ := h₁ _ hx
    obtain ⟨t, ht', he⟩ := h₂ (k * y i)
    exact ⟨hi, t, ht', by rw [hk, ← map_mul, he]⟩
  have localChoice (i : ι) : ∃ (g : R.G i) (c : R.C i),
      (i ∈ R.V → c = 1) ∧ (A i → g = 1 ∧ c ∈ R.torus i) ∧
      R.f i g * R.b i c = R.f i (x i) * R.b i (y i) := by
    by_cases hi : A i
    · obtain ⟨hn, t, ht', he⟩ := hi
      exact ⟨1, t, fun h => (hn h).elim, fun _ => ⟨rfl, ht'⟩, by rw [map_one, one_mul, he]⟩
    by_cases hv' : i ∈ R.V
    · exact ⟨x i, 1, fun _ => rfl, fun h => (hi h).elim, by rw [map_one, hv i hv' (y i)]⟩
    · exact ⟨x i, y i, fun h => (hv' h).elim, fun h => (hi h).elim, rfl⟩
  choose h k hv' ha' he using localChoice
  exact ⟨h, k, ⟨hv', ha.mono ha'⟩, he⟩

private theorem good_translate (hr : R.Laws) {d : ∀ i, R.D i} (hd : R.Good d)
    {h : ∀ i, R.G i} {k : ∀ i, R.C i} (hk : R.Prepared h k) : R.Good (R.translate d h k) := by
  obtain ⟨_, _, _, h₁, h₂⟩ := hr
  refine ⟨fun i => h₁ i _ (hd.1 i) _ _ (hk.1 i), ?_⟩
  filter_upwards [hk.2, hd.2, h₂] with i hi hdi ht
  unfold Places.translate
  rw [hi.1]
  exact ht _ hdi _ hi.2

/-- Moving the obstruction into the first image, conditional on the local transport data. -/
theorem descentAdjustment : DescentAdjustmentStatement.{u, v} := by
  refine ⟨fun z => cancel_change z, ?_⟩
  intro ι M R hr
  refine ⟨prepare R hr, ?_⟩
  intro Q₁ Q₂ Q₃ Q _ _ _ _ _ _ _ _ q₁ q₂ q₃ N reduce P rep h₂ h₃ hmove d q hd hrep hq
  obtain ⟨u, hu, _, ⟨t, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hq
  obtain ⟨_, ⟨β, rfl⟩, _, ⟨s, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hu
  obtain ⟨x, a, ha, hx⟩ := h₂ s
  obtain ⟨y, b, hb, hy⟩ := h₃ t
  obtain ⟨h, k, hk, he⟩ := prepare R hr x y
  obtain ⟨c, hc, hl⟩ := hmove _ _ hd hrep h k hk
  -- The product of the original local classes agrees with that of the prepared movers.
  have heq : a * b * c = 1 := by
    apply RestrictedProduct.ext
    intro i
    obtain ⟨z, hz, hz'⟩ := hl i
    change a i * b i * c i = 1
    rw [hx, hy, ← he, hz, hz']
    have hlocal := congrArg (M i).target.classOf (cancel_change z)
    rw [map_mul, map_one] at hlocal
    exact hlocal
  have hred : reduce a * reduce b * reduce c = 1 := by
    rw [← map_mul, ← map_mul, heq, map_one]
  refine ⟨h, k, β, hk, good_translate R hr hd hk, ?_⟩
  change rep _ (q₁ β * q₂ s * q₃ t * reduce c) at hc
  rw [ha, hb, mul_assoc (q₁ β) (reduce a), mul_assoc (q₁ β), hred, mul_one] at hc
  exact hc

end Langlands.Stabilization.Descent
