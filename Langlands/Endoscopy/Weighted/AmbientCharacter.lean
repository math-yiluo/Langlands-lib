import Langlands.Endoscopy.Weighted.AbelianLift

/-! # Restriction of the ambient character to a descended group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

variable {Γ U V G₀ Gsc Gbar : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G₀] [Group Gsc] [Group Gbar] [MulDistribMulAction Γ Gsc]
  {C : TorusComplex Γ U V} {π : Gsc →* Gbar}

/-- Torus coordinates for abelianization in the ambient group. The inverse
image of the ambient torus under the covering map is the torus in `Gsc`. -/
structure TorusAbelianization (C : TorusComplex Γ U V) (G₀ : Type*) [Group G₀]
    (π : Gsc →* Gbar) where
  sc : U →* Gsc
  injective : Function.Injective sc
  equivariant : ∀ σ u, sc (C.act₀ σ u) = σ • sc u
  torus : V →* Gbar
  faithful : Function.Injective torus
  cover : ∀ u, torus (C.d u) = π (sc u)
  preimage : ∀ h v, π h = torus v → ∃ u, sc u = h
  rat : G₀ →* Gbar

namespace TorusAbelianization
variable (F : TorusAbelianization C G₀ π)

/-- The total cocycle obtained by factoring a rational element as the
product of a geometric simply connected lift and a torus element. -/
def Rep (a : G₀) (h : Gsc) (x : (Γ → U) × V) : Prop :=
  C.IsCycle x ∧ F.rat a = π h * F.torus x.2 ∧ ∀ σ, F.sc (x.1 σ) = (σ • h)⁻¹ * h

theorem change {a : G₀} {h k : Gsc} {x y : (Γ → U) × V}
    (hx : F.Rep a h x) (hy : F.Rep a k y) : ∃ u, y = x * C.boundary u := by
  have he : π (k⁻¹ * h) = F.torus (y.2 * x.2⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← hx.2.1, hy.2.1,
      inv_mul_cancel_left]
  obtain ⟨u, hu⟩ := F.preimage _ _ he
  refine ⟨u, Prod.ext (funext fun σ => F.injective ?_) (F.faithful ?_)⟩
  · change F.sc (y.1 σ) = F.sc (x.1 σ * (u⁻¹ * C.act₀ σ u))
    rw [show x.1 σ * (u⁻¹ * C.act₀ σ u) = C.act₀ σ u * x.1 σ * u⁻¹ by ac_rfl,
      map_mul, map_mul, F.equivariant, hu, map_inv, hu, hx.2.2, hy.2.2, smul_mul', smul_inv']
    group
  · change F.torus y.2 = F.torus (x.2 * C.d u)
    rw [mul_comm, map_mul, F.cover, hu, he, map_mul, map_inv, inv_mul_cancel_right]

variable {W B N : Type*} [Group W] [CommGroup B] [CommGroup N]
  {D : TorusComplex W B N} {P : TorusComplex.Pairing C D}
  {ω : G₀ →* ℂˣ} {y : (W → B) × N}

/-- A character is given by a dual cycle if it agrees with the pairing
on one abelianization representative of each rational point. -/
def HasParameter (ω : G₀ →* ℂˣ) (P : TorusComplex.Pairing C D) (y : (W → B) × N) : Prop :=
  D.IsCycle y ∧ ∀ a, ∃ h x, F.Rep a h x ∧ ω a = P.pair x y

theorem eval (hω : F.HasParameter ω P y) {a : G₀} {h : Gsc} {x : (Γ → U) × V}
    (hx : F.Rep a h x) : ω a = P.pair x y := by
  obtain ⟨k, z, hz, he⟩ := hω.2 a
  obtain ⟨u, rfl⟩ := F.change hx hz
  exact he.trans (P.change_left _ _ _ hx.1 hω.1 hz.1)

theorem trivial_on_sc (hω : F.HasParameter ω P y) (hr : C.regular 1)
    {a : G₀} {h : Gsc} (hf : ∀ σ : Γ, σ • h = h) (ha : F.rat a = π h) : ω a = 1 := by
  have h1 : F.Rep a h 1 := by
    refine ⟨⟨hr, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ha, hf]
  have he := P.mul_left 1 1 y h1.1 h1.1 (by simpa using h1.1) hω.1
  rw [one_mul] at he
  rw [F.eval hω h1]
  exact mul_left_cancel (a := P.pair 1 y) (he.symm.trans (mul_one _).symm)

end TorusAbelianization

namespace AbelianLift
variable {S R Y A V₀ H : Type*} [TopologicalSpace Γ] [Group R] [Group S]
  [MulDistribMulAction Γ S] [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  {x : MulAction.fixedPoints Γ Y} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup V₀]
  [Group H] [MulDistribMulAction Γ H] {d : LieOrbitFactor S x A} {l : RationalLifts Γ S R}
  {E : TorusComplex Γ A V₀} {M : AbelianLift d l E H} {F : TorusAbelianization C G₀ π}
  {i : R →* G₀} {f : S →* Gsc}

/-- Compatibility of the two rational point maps, the two covering maps
and the torus coordinates under the embedding of the centralizer. -/
structure Inclusion (M : AbelianLift d l E H) (F : TorusAbelianization C G₀ π)
    (i : R →* G₀) (f : S →* Gsc) where
  inc : H →* Gbar
  p : E.Map C
  equivariant : ∀ (σ : Γ) t, f (σ • t) = σ • f t
  rational : ∀ a, F.rat (i a) = inc (M.rat a)
  cover : ∀ t, π (f t) = inc (M.sc t)
  torus : ∀ v, F.torus (p.f₁ v) = inc (M.torus v)
  stabilizer : ∀ c : isotropy S x, F.sc (p.f₀ (d.e c)) = f c.val

namespace Inclusion
variable (e : Inclusion M F i f)

theorem rep (a : R) :
    F.Rep (i a) (f (l.lift a).val) (e.p.push (M.representative a)) := by
  refine ⟨e.p.cycle (M.cycle a), ?_, fun σ => ?_⟩
  · change F.rat (i a) = π (f (l.lift a).val) * F.torus (e.p.f₁ (M.b a))
    rw [e.rational, M.split, map_mul, e.cover, e.torus]
  · change F.sc (e.p.f₀ (((M.z a).val σ)⁻¹)) = _
    rw [map_inv, map_inv, M.z_eq, e.stabilizer]
    change (f ((l.lift a).val⁻¹ * σ • (l.lift a).val))⁻¹ = _
    rw [map_mul, map_inv, e.equivariant, mul_inv_rev, inv_inv]

variable {W B N B₀ N₀ : Type*} [Group W] [CommGroup B] [CommGroup N] [CommGroup B₀]
  [CommGroup N₀] {D : TorusComplex W B N} {D₀ : TorusComplex W B₀ N₀}
  {P : TorusComplex.Pairing C D} {Q : TorusComplex.Pairing E D₀} {ω : G₀ →* ℂˣ}

theorem restrict {y : (W → B) × N} (hω : F.HasParameter ω P y)
    (q : D.Map D₀) (hn : TorusComplex.Natural e.p q Q P) :
    ω.comp i = M.character Q (q.cycle hω.1) := by
  apply MonoidHom.ext
  intro a
  exact (F.eval hω (e.rep a)).trans (hn _ _ (M.cycle a) hω.1).symm

variable {U₁ V₁ B₁ N₁ : Type*} [CommGroup U₁] [CommGroup V₁] [CommGroup B₁] [CommGroup N₁]
  {C₁ : TorusComplex Γ U₁ V₁} {D₁ : TorusComplex W B₁ N₁}

/-- Restriction of the ambient Langlands character is exactly the weight
for right conjugation, via projection of the endoscopic relation. -/
theorem weight_eq_restrict {α : W → B} (hω : F.HasParameter ω P (α, 1))
    (q : D.Map D₀) (hn : TorusComplex.Natural e.p q Q P)
    (P₁ : TorusComplex.Pairing C₁ D₁) (j : KernelTorusMap A C₁)
    (hl : ∀ z, E.regular z → IsLocallyConstant z)
    (r : N₁ →* N₀) (he : ∀ w v, r (D₁.act₁ w v) = D₀.act₁ w (r v))
    (hd : ∀ u, r (D₁.d u) = 1) (hr : D₀.regular 1)
    (ht : TorusComplex.Natural (M.toTwisted j hl) (fromTwisted D₁ D₀ r he hd hr) Q P₁)
    {y : (W → B₁) × N₁} (hy : D₁.IsCycle y) (hχ : j.character P₁ hy = d.χ)
    (θ : MulAut B) (hp : ∀ b, q.f₀ (θ b) = q.f₀ b) (s : B) (t twist : W → B)
    (hs : D₀.d (q.f₀ s) = r y.2) (ha : ∀ w, s = α w * (t w * (θ (t w))⁻¹) * twist w)
    (hw : ∀ w, q.f₀ (twist w) = D₀.act₀ w (q.f₀ s)) :
    l.weight d M.center = ω.comp i := by
  have hα : D₀.IsCycle (q.f₀ ∘ α, 1) := by
    simpa only [TorusComplex.Map.push, map_one] using q.cycle hω.1
  rw [e.restrict hω q hn, ← M.character_eq_weight P₁ Q j hl r he hd hr ht hy hχ hα _ hs
    (projected_relation θ q.f₀ hp s α t twist ha hw)]
  apply MonoidHom.ext
  intro a
  change Q.pair (M.representative a) (q.f₀ ∘ α, 1) = Q.pair _ (q.push (α, 1))
  rw [TorusComplex.Map.push, map_one]

end Inclusion
end AbelianLift
end Langlands.Endoscopy.Weighted
