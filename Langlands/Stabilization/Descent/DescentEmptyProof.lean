import Langlands.Stabilization.Descent.DescentEmpty

/-! # From the transfer quotient to the empty fibre proposition -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open TwistedElliptic DescentParameters DescentDiagram DescentSquare DescentGauge

universe u

private theorem realize_first (gauge : DescentGaugeStatement.{u})
    (weyl : DescentWeylComparisonStatement.{u}) (prim : DescentPrimitiveStatement.{u})
    (orbit : DescentOrbitStatement.{u,u})
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [Subsingleton D.A]
    {ι F : Type u} {target : ι → Set F} {q : D.H0}
    (h : DescentEmpty.FirstImage (D := D) target q) : Nonempty ↥(DescentEmpty.fibre target) := by
  obtain ⟨R, x, y, V, β, t, hr, hx, hy, hv, ht, hb, hu, hgeom⟩ := h
  obtain ⟨a, z, A, hz, h₁, h₂, ha, _⟩ :=
    (gauge R hr x y V β t hv ht hb hu).2 (hx.trans hy.symm)
  have hk (σ : Γ) : β σ / R.adjust V a σ ∈ R.proj.ker := by
    rw [← (ha σ).1]
    exact (ha σ).2
  obtain ⟨P, W, M, L, hp, hpr, hw, hm, hl, hclass⟩ := hgeom a z hz h₁ h₂ hk
  have hc := (weyl W (R.adjust V a) β A hw hp ha).2.2
  obtain ⟨_, _, _, _, _, hgeo, hfixed, hinner, hmatch⟩ := (orbit prim M L hp hc hpr hm hl).2
  obtain ⟨f, hf⟩ := hclass _ hgeo hfixed hinner
  exact ⟨⟨f, fun i => hf i (hmatch i)⟩⟩

/-- MW VII.6.9, conditional on the comparison and geometric input data. -/
theorem descentEmpty : DescentEmptyStatement.{u} := by
  intro roots ratio adjust gauge weyl prim orbit Γ _ _ D _ _ ι F target
    Q₁ Q₂ Q₃ _ _ _ _ _ _ q₁ q₂ q₃ M R N reduce B rep hr hmove h₂ h₃ hfirst
    P S A W J _ _ _ _ p₁ p₂ X _ r Z s a e _ dual q δ hann hcomp hrep H Y
  obtain ⟨he, hne⟩ := ratio roots p₁ p₂ r Z s a e dual (imageGroup q₁ q₂ q₃) q δ hann hcomp
  let χ : H →* ℂˣ :=
    { toFun := fun p => dual p.val q
      map_one' := by change dual 1 q = 1; rw [map_one]; rfl
      map_mul' := fun x y => by change dual (x.val * y.val) q = _; rw [map_mul]; rfl }
  have realize (hj : Nonempty J) (hq : q ∈ imageGroup q₁ q₂ q₃) : Nonempty ↥Y := by
    obtain ⟨d, hd, hq'⟩ := hrep hj
    obtain ⟨_, _, b, _, hg, hb⟩ :=
      (adjust.2 R hr).2 q₁ q₂ q₃ reduce B rep h₂ h₃ hmove d q hd hq' hq
    exact realize_first gauge weyl prim orbit (hfirst _ b hg hb)
  refine ⟨χ, fun _ => rfl, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨E, hE⟩ := (he j).1
    exact ⟨E, fun p => (hE p).2⟩
  · exact fun hj hχ => realize hj ((hann _).mpr fun p hp => hχ ⟨p, hp⟩)
  · intro hy
    by_contra hn
    obtain ⟨hj, hq⟩ := hne.mp hn
    obtain ⟨f⟩ := realize hj hq
    exact hy.false f

end Langlands.Stabilization.Descent
