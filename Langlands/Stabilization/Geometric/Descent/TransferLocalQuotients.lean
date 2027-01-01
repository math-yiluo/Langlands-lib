import Langlands.Stabilization.Geometric.Descent.TransferMultiplier

/-! # Local quotients and the limit on a simultaneous regular germ -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

variable {F : Type} [Field F] [NumberField F] {H : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus H} {l : H.Index}

attribute [local instance] GeometricTests.partTopology

/-- Local functions extending the regular quotients near the identity
 of a descendant. Only their properties as multipliers are recorded here. -/
structure LocalQuotients (Z : GlobalCentralTorus H) (S : Finset (Place F)) (l : H.Index) where
  value : ∀ v : S, ∀ i, ((H.localGroup v.val).component i).points → ℂ
  stable : ∀ (v : S) i j (x : ((H.localGroup v.val).component i).points)
    (y : ((H.localGroup v.val).component j).points) (t : Z.LocalPoints v.val),
    (H.localGroup v.val).toMultipleGroup.GeometricallyConjugate (i := i) (j := j) x
      (rationalPoints.map ((Z.localTorus v.val).embed j) t * y) → value v i x = value v j y
  derived : ∀ (v : S) (x : ((H.localGroup v.val).component (H.indices S l v)).points),
    x ∈ (derivedSubgroup ((H.localGroup v.val).component (H.indices S l v)).G).carrier
      (Over.mk (𝟙 _)) → value v _ x = value v (H.indices S l v) 1
  continuous : ∀ v : S,
    letI := ((H.localGroup v.val).component (H.indices S l v)).pointTopology
    ContinuousAt (value v (H.indices S l v)) 1

namespace LocalQuotients

variable (r : LocalQuotients Z S l)

/-- Product of the local limiting constants. -/
def limit : ℂ := ∏ v : S, r.value v (H.indices S l v) 1

def multiplier : SliceMultiplier Z S l r.limit where
  value x := ∏ v : S, r.value v (x.1 v) (x.2 v)
  stable x y h := by
    apply Finset.prod_congr rfl
    intro v _
    obtain ⟨t, ht⟩ := h v
    exact r.stable v _ _ _ _ t ht
  derived x h := Finset.prod_congr rfl fun v _ => r.derived v (x v) (h v)

variable {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {d : LocalDescendant q x (H.indices S l)} {χ : q.globalKernel.Character} {ζ : Z.Character}
    (J : JordanSlice d χ ζ)

theorem tendsto_local (v : S) :
    Tendsto (fun a : J.Sample => r.value v (H.indices S l v) (a.y.val v)) J.atOne
      (𝓝 (r.value v (H.indices S l v) 1)) := by
  let : ∀ w : S, TopologicalSpace ((H.localGroup w.val).component (H.indices S l w)).points :=
    fun w => ((H.localGroup w.val).component (H.indices S l w)).pointTopology
  let : TopologicalSpace (H.ComponentPoints S (H.indices S l)) := inferInstanceAs
    (TopologicalSpace (∀ w : S, ((H.localGroup w.val).component (H.indices S l w)).points))
  have hp : Continuous (fun y : Z.domain S (H.indices S l) => y.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  have h : Tendsto JordanSlice.Sample.y J.atOne (𝓝 1) := tendsto_comap
  exact (r.continuous v).tendsto.comp ((hp.tendsto 1).comp h)

theorem tendsto : Tendsto (fun a : J.Sample => r.multiplier.value ⟨_, a.y.val⟩)
    J.atOne (𝓝 r.limit) := by
  exact tendsto_finsetProd _ fun v _ => r.tendsto_local J v

/-- Identify an independently specified limit of a regular quotient on
 any nontrivial family approaching the slice. -/
theorem identify {I : Type*} {L : Filter I} [L.NeBot] {a : I → J.Sample}
    (ha : Tendsto a L J.atOne) {f g : I → ℂ} {c : ℂ}
    (he : ∀ᶠ i in L, f i = r.multiplier.value ⟨_, (a i).y.val⟩ * g i)
    (hn : ∀ᶠ i in L, g i ≠ 0) (hc : Tendsto (fun i => f i / g i) L (𝓝 c)) :
    c = r.limit := by
  apply tendsto_nhds_unique hc
  apply ((r.tendsto J).comp ha).congr'
  filter_upwards [he, hn] with i h hi
  rw [h, mul_div_cancel_right₀ _ hi]
  rfl

end LocalQuotients
end Langlands.Stabilization.Geometric.Descent.Transfer
