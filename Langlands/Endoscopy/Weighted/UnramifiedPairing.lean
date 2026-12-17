import Langlands.Endoscopy.Weighted.UnramifiedCocycle
import Langlands.Endoscopy.Weighted.AbsoluteTorusFactor

/-! # Reduction to unramified reciprocity for a torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal TwistedConjugacy LocalDuality Langlands.GroupTheory

variable {Γ U V W U' V' Λ : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup U] [CommGroup V]
  [Group W] [TopologicalSpace W] [CommGroup U'] [TopologicalSpace U'] [CommGroup V'] [CommGroup Λ]
  {C : TorusComplex Γ U V} {D : TorusComplex W U' V'}

/-- Inclusion of the complex of points in the geometric complex. -/
def pointMap (C : TorusComplex Γ U V) (h : C.regular 1) : (TorusComplex.points C.act₁).Map C where
  f₀ := 1
  f₁ := MonoidHom.id V
  eq₀ := by simp
  eq₁ := by simp [TorusComplex.points]
  comm := by simp [TorusComplex.points]
  regular _ _ := h

/-- Projection to the Weil cochain of the dual torus. -/
def parameterMap (D : TorusComplex W U' V') (h : ∀ z, D.regular z → Continuous z) :
    D.Map (TorusComplex.parameters D.act₀) where
  f₀ := MonoidHom.id U'
  f₁ := 1
  eq₀ := by simp [TorusComplex.parameters]
  eq₁ _ _ := Subsingleton.elim _ _
  comm _ := Subsingleton.elim _ _
  regular _ hz := h _ hz

/-- Compatibility of the complex pairing with ordinary torus reciprocity.
The valuation lattice is written multiplicatively. The Frobenius convention
is the one used by the evaluation formula on the ordinary torus. -/
structure PointReciprocity (P : TorusComplex.Pairing C D) (Λ : Type*) [CommGroup Λ] where
  reg : C.regular 1
  cont : ∀ z, D.regular z → Continuous z
  ordinary : TorusComplex.Pairing (TorusComplex.points C.act₁) (TorusComplex.parameters D.act₀)
  natural : TorusComplex.Natural (pointMap C reg) (parameterMap D cont) ordinary P
  val : V →* Λ
  eval : Λ →* U' →* ℂˣ
  inertia : Subgroup W
  Fr : W
  formula : ∀ b z, (∀ σ, C.act₁ σ b = b) → (TorusComplex.parameters D.act₀).IsCycle z →
    (∀ i ∈ inertia, z.1 i = 1) → ordinary.pair (1, b) z = eval (val b) (z.1 Fr)

namespace PointReciprocity
variable {P : TorusComplex.Pairing C D} (R : PointReciprocity P Λ)
  {x : (Γ → U) × V} {y : (W → U') × V'}

theorem point (b : V) (hb : ∀ σ, C.act₁ σ b = b) (hy : D.IsCycle y)
    (hu : ∀ i ∈ R.inertia, y.1 i = 1) : P.pair (1, b) y = R.eval (R.val b) (y.1 R.Fr) := by
  have hx : (TorusComplex.points C.act₁).IsCycle (1, b) := by
    refine ⟨IsLocallyConstant.const _, fun _ _ => Subsingleton.elim _ _, fun σ => ?_⟩
    simp [TorusComplex.points, hb]
  exact (R.natural _ _ hx hy).symm.trans
    (R.formula b _ hb ((parameterMap D R.cont).cycle hy) hu)

/-- A coboundary in degree zero leaves just a fixed point in degree one. -/
theorem reduce (hx : C.IsCycle x) (hy : D.IsCycle y) (hu : ∀ i ∈ R.inertia, y.1 i = 1)
    (u : U) (he : ∀ σ, x.1 σ = u⁻¹ * C.act₀ σ u) (hd : R.val (C.d u) = 1) :
    P.pair x y = R.eval (R.val x.2) (y.1 R.Fr) := by
  let b := x.2 / C.d u
  have hb (σ : Γ) : C.act₁ σ b = b := by
    have h := hx.2.2 σ
    rw [he, map_mul, map_inv, C.equivariant] at h
    dsimp [b]
    rw [map_div, show C.act₁ σ x.2 = x.2 * ((C.d u)⁻¹ * C.act₁ σ (C.d u)) by rw [h, mul_inv_cancel_left]]
    simp [div_eq_mul_inv, mul_assoc]
  have hrep : x = (1, b) * C.boundary u := by
    refine Prod.ext (funext fun σ => ?_) ?_
    · simp [TorusComplex.boundary, he]
    · simp [TorusComplex.boundary, b]
  have hb' : C.IsCycle (1, b) := by
    refine ⟨R.reg, fun σ τ => ?_, fun σ => ?_⟩
    · simp
    · simp [hb]
  calc
    P.pair x y = P.pair (1, b) y := by
      rw [hrep]
      exact P.change_left _ _ _ hb' hy (hrep ▸ hx)
    _ = R.eval (R.val x.2) (y.1 R.Fr) := by rw [R.point b hb hy hu]; simp [b, hd]

variable {A Q : Type*} [Group A] [Group Q] {F : Monoid.End Q} [CompactSpace Γ]

/-- The integral lift only needs to be unramified in degree zero.
The residual pairing detects the valuation of the degree-one component. -/
theorem unramified (hx : C.IsCycle x) (hy : D.IsCycle y) (hu : ∀ i ∈ R.inertia, y.1 i = 1)
    (I : IntegralFrobenius Γ A F) (hl : LangSurjective F) (f : A →* U)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = C.act₀ σ (f a))
    (hd : ∀ a, R.val (C.d (f a)) = 1) (z : Γ → A) (hz : IsLocallyConstant z)
    (hxz : ∀ σ, x.1 σ = f (z σ)) (hi : ∀ i ∈ I.inertia, x.1 i = 1) :
    P.pair x y = R.eval (R.val x.2) (y.1 R.Fr) := by
  have hc (σ τ : Γ) : z (σ * τ) = z σ * I.act σ (z τ) := by
    apply hf
    rw [map_mul, he, ← hxz, ← hxz, ← hxz, hx.2.1]
  have hi' (i : Γ) (h : i ∈ I.inertia) : z i = 1 := by
    apply hf
    rw [← hxz, hi i h, map_one]
  obtain ⟨a, ha⟩ := I.boundary z hz hc hi' hl
  apply R.reduce hx hy hu (f a) _ (hd a)
  intro σ
  rw [hxz, ha, map_mul, map_inv, he]

/-- Triviality on an integral unramified cycle, using only membership
in the image of integral points for each value of the cocycle. -/
theorem integral (hx : C.IsCycle x) (hy : D.IsCycle y) (hu : ∀ i ∈ R.inertia, y.1 i = 1)
    (I : IntegralFrobenius Γ A F) (hl : LangSurjective F) (f : A →* U)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = C.act₀ σ (f a))
    (hd : ∀ a, R.val (C.d (f a)) = 1) (hlc : IsLocallyConstant x.1)
    (hxz : ∀ σ, x.1 σ ∈ Set.range f) (hi : ∀ i ∈ I.inertia, x.1 i = 1)
    (hv : R.val x.2 = 1) : P.pair x y = 1 := by
  choose z hz using hxz
  have hlz : IsLocallyConstant z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
    exact ((IsLocallyConstant.iff_eventually_eq _).1 hlc σ).mono fun τ h =>
      hf ((hz τ).trans (h.trans (hz σ).symm))
  rw [R.unramified hx hy hu I hl f hf he hd z hlz (fun σ => (hz σ).symm) hi, hv, map_one]
  rfl

end PointReciprocity

variable {G H X L M A Q : Type*} [Group G] [Group H] [MulDistribMulAction Γ G] [MulAction Γ X]
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group A] [Group Q] {F : Monoid.End Q} [CompactSpace Γ]
  {B : TwistedSpace H X} {π : G →* H} {ρ : L →* M}
  {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Field (E i)] [∀ i, CharZero (E i)]

/-- Normalization at an adapted pair, assuming unit arguments for
the extended characters and unramified integral torus data. -/
theorem mwAbsolute_integral (P : TorusComplex.Pairing C D) (R : PointReciprocity P Λ)
    (T : PinnedTorus C B π) (Z : WeilTorus D ρ)
    (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i) (hreg : ∀ i, (r i).Regular (ν i))
    (v : ∀ i, E i → ℤ) (hχ : ∀ i, (r i).Unramified (v i)) (ha : ∀ i, v i (r i).a = 0)
    (h2 : ∀ i, v i 2 = 0) (hm : ∀ i, ν i - 1 ≠ 0 → Even (v i (ν i - 1)))
    (hp : ∀ i, ν i + 1 ≠ 0 → Even (v i (ν i + 1)))
    (hu : ∀ i ∈ R.inertia, Z.t i = 1)
    (I : IntegralFrobenius Γ A F) (hl : LangSurjective F) (f : A →* U)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = C.act₀ σ (f a))
    (hd : ∀ a, R.val (C.d (f a)) = 1) (hlc : IsLocallyConstant T.v)
    (hxz : ∀ σ, T.v σ ∈ Set.range f) (hi : ∀ i ∈ I.inertia, T.v i = 1)
    (hv : R.val T.ν = 1) : mwAbsolute P T Z r ν hreg 1 1 = 1 :=
  mwAbsolute_adapted P T Z r ν hreg v hχ ha h2 hm hp
    (R.integral T.cycle Z.cycle hu I hl f hf he hd hlc hxz hi hv)

end Langlands.Endoscopy.Weighted
