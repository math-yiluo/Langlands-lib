import Langlands.Stabilization.Descent.DescentMass

/-! # Computing the mass in a row of the descent average -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Module

namespace Langlands.Stabilization.Descent

open Global DescentDiagram DescentFibre DescentUniform Tamagawa TwistedElliptic
open Endoscopy.LocalDuality Endoscopy.SimultaneousTransfer

universe u

namespace DescentMass

private lemma finiteDual (A : Type) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] :
    FiniteDimensional ℝ (A →+ ℝ) := by
  let b := Module.Free.chooseBasis ℤ A
  let ev : (A →+ ℝ) →ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ A → ℝ) :=
    { toFun := fun f i => f (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective ev
  intro f g h
  have he : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => congrFun h i
  exact AddMonoidHom.ext fun x => LinearMap.congr_fun he x

variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 800000 in
private theorem cokernel (hinter : TamagawaIntersectionStatement.{0, u, 0})
    (hind : TamagawaIndexStatement.{0, u, 0, 0})
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} (R : TorusResolution i) (m : Volume.{u}) {B : Type} [AddCommGroup B]
    (r : stableX R →+ B) [Finite r.ker] [r.range.FiniteIndex] (τG C : ℝ)
    (hne : τG ≠ 0) (h : Lattices R m r τG C) :
    (R.d : ℝ) = ((Nat.card r.ker : ℝ) / r.range.index)⁻¹ * τG * C⁻¹ *
      (ZLattice.covolume m.lattice m.μ)⁻¹ := by
  obtain ⟨a, b, hv, hd, hb, hadj, ht, hinj, U, W, _, _, _, _, L, M, _, ρ, _, p, hs, hp, hc, ho, hk,
    _, _, θ, A, D, _, _, _, _, S, T, _, _, _, _, _, _, Δ, ι, _, ba, bb, LG, _, _, j, l, hi, he, hC⟩ := h
  have hθ : Function.Injective (thetaRestriction R θ) :=
    fun _ _ e => hi (congrArg r e)
  let Z := (neutralIn Δ.E.ker).comap Δ.σ
  obtain ⟨_, hpos, hrel⟩ := hinter R θ hθ A D S T Δ
  have : Finite (Multiplicative Z ⧸ Subgroup.connectedComponentOfOne (Multiplicative Z)) :=
    Nat.finite_of_card_ne_zero hpos.ne'
  have := finiteDual (ambientX R)
  rw [hC]
  exact ((hind R a b hv hd hb hadj ht hinj U W L M ρ p hs hp hc ho hk).2 θ
    (Multiplicative Z) hrel B r ι ba bb m.E m.μ LG m.lattice j l hi he τG hne).2

omit [NumberField F] in
private theorem connected (hc : TamagawaComparisonStatement.{0, u})
    (V : Finset (Place F)) (m : Volume.{u}) (J : Place F → Type)
    [∀ v, Group (J v)] [∀ v, Finite (J v)] {M B : Type} [AddCommGroup M] [AddCommGroup B]
    (r : M →+ B) [Finite r.ker] [r.range.FiniteIndex] (τI : ℝ) (h : Comparison V m J r τI) :
    τI = m.τ * ((Nat.card r.ker : ℝ) / r.range.index) * (m.G.index : ℝ)⁻¹ *
      m.GV.index * (Nat.card (∀ v : V, J v) : ℝ)⁻¹ := by
  obtain ⟨_, _, L, Z, _, _, c, X, _, μ, _, _, _, _, t, p, κ, vol, hker, hgen, ht, hp, hl, hv, hH, hI⟩ := h
  rw [← hker]
  exact (hc m.I m.G L m.IV (∀ v : V, J v) Z c M B r X μ t p κ vol m.τ τI
    hgen ht hp hl hv hH hI).2

private lemma cancel (n τ τI d z x C t h j v : ℝ) (hτ : τ ≠ 0) (hz : z ≠ 0) (hx : x ≠ 0)
    (hn : n = τI / τ * d * z) (hi : τI = t * x * h⁻¹ * j * z⁻¹)
    (hd : d = x⁻¹ * τ * C⁻¹ * v⁻¹) : n = C⁻¹ * t * h⁻¹ * j * v⁻¹ := by
  rw [hn, hi, hd]
  field_simp

end DescentMass

open DescentMass

set_option maxHeartbeats 1200000 in
theorem descentMass : DescentMassStatement := by
  intro hcount hprod hquot hvol hmeasure hc hinter hind F _ _ V hV Q₁ Q₂ Q _ _ _ _ _ _ T _ _
    q₁ q₂ q₃ hN B D _ U _ Y m C a hcard hdata
  have hfirst := ((hmeasure hcount hprod hquot hvol V hV).2 q₁ q₂ q₃ hN).2
  have hratio : Y.Ratio C m := by
    intro d
    -- The fixed lift supplies precisely the nonemptiness needed by the measure formula.
    have : Nonempty D := ⟨d⟩
    obtain ⟨I, G, _, _, i, R, B', _, r, _, _, J, _, _, τI, τG, A, _, H, e, hτ, hreal, hcomp, hlat,
      _, _⟩ := hdata d
    have h₁ := hfirst D J R.d τI τG hτ hreal
    rw [← hcard, ← Nat.cast_prod, ← Nat.card_pi] at h₁
    have h₂ := connected hc V (m d) J r τI hcomp
    have h₃ := cokernel hinter hind R (m d) r τG C hτ hlat
    have hx : (Nat.card r.ker : ℝ) / r.range.index ≠ 0 :=
      div_ne_zero (by exact_mod_cast (Nat.card_pos (α := r.ker)).ne')
        (by exact_mod_cast r.range.index_ne_zero_of_finite)
    have hz : (Nat.card (∀ v : V, J v) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := ∀ v : V, J v)).ne'
    exact DescentMass.cancel _ _ _ _ _ _ _ _ _ _ _ hτ hz hx h₁ h₂ h₃
  refine ⟨hratio, ?_, ?_⟩
  · intro d
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, e, _, _, _, _, ha, he⟩ := hdata d
    rw [ha, ← he, show (H.map e.toMonoidHom).index = H.index from H.index_map_equiv e]
  intro d
  have : Nonempty D := ⟨d⟩
  have hne : (Nat.card Y.P : ℝ) / Nat.card D ≠ 0 :=
    div_ne_zero (by exact_mod_cast (Nat.card_pos (α := Y.P)).ne')
      (by exact_mod_cast (Nat.card_pos (α := D)).ne')
  rw [hratio d] at hne
  refine ⟨fun h => hne (by rw [h]; simp), ⟨fun h => hne (by rw [h]; simp)⟩,
    fun h => hne (by rw [h]; simp)⟩

end Langlands.Stabilization.Descent
