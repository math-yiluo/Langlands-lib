import Langlands.Stabilization.Local.WeightedPadic.RationalHeights
import Langlands.Stabilization.Local.Weighted.HeightLatticeProof
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Realized heights, translated cutoffs and dual projection -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}

set_option maxHeartbeats 600000 in
/-- Evaluate a homomorphism on the fixed characters and compare the two images. -/
private theorem compareImages (M : SourceSpace F) :
    ∃! h : heightLattice M.α ≃+ Weighted.HeightImage M.α,
      ∀ m : rationalPoints M.G, h ((rationalHeightChart M.α 0).height m) =
        (Weighted.twistedHeight M.α).height m := by
  let i : Weighted.FixedCharacter M.α → invariantCharacters M.α :=
    fun χ => ⟨χ.val, sub_eq_zero.mpr χ.property⟩
  let f : heightLattice M.α →+ Weighted.HeightImage M.α := {
    toFun := fun h => ⟨fun χ => h.val (i χ), by
      rcases h with ⟨_, m, rfl⟩
      exact ⟨m, rfl⟩⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  have hf (m : Additive (rationalPoints M.G)) :
      f ((leviHeight M.α).rangeRestrict m) = (Weighted.twistedLog M.α).rangeRestrict m := rfl
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro χ
      exact congrFun (congrArg Subtype.val hab)
        (⟨χ.val, sub_eq_zero.mp χ.property⟩ : Weighted.FixedCharacter M.α)
    · intro h
      obtain ⟨m, rfl⟩ := (Weighted.twistedLog M.α).rangeRestrict_surjective h
      exact ⟨_, hf m⟩
  let e := AddEquiv.ofBijective f bij
  have he (m : rationalPoints M.G) : e ((rationalHeightChart M.α 0).height m) =
      (Weighted.twistedHeight M.α).height m := by
    simp only [HeightChart.height, rationalHeightChart, Weighted.twistedHeight, zero_add]
    exact hf (Additive.ofMul m)
  refine ⟨e, he, ?_⟩
  intro h hh
  apply AddEquiv.ext
  intro a
  obtain ⟨m, rfl⟩ := (leviHeight M.α).rangeRestrict_surjective a
  have ha : (rationalHeightChart M.α 0).height m.toMul = (leviHeight M.α).rangeRestrict m :=
    zero_add _
  rw [← ha, hh, he]

theorem hasLatticeCoordinates (M : SourceSpace F) : HasLatticeCoordinates M := by
  obtain ⟨full, e, _⟩ := (Weighted.heightLatticeLaws F M.G M.D.reductive M.α).2.2.2
  refine ⟨compareImages M, ?_, full, ⟨e⟩⟩
  intro δ m
  have hc : ((rationalTwist M.α).chart δ).symm m = m / δ := by
    rw [Equiv.symm_apply_eq]
    exact (div_mul_cancel m δ).symm
  rw [affineHeight, hc, ofMul_div, map_sub]
  simp only [HeightChart.height, rationalHeightChart, zero_add]

/-- A homomorphism out of a full lattice extends by prescribing the real basis values. -/
private theorem extendLatticeMap (full : FullLattice Λ) (p : Λ →+ Γ) :
    ∃ P : E →ₗ[ℝ] B, ∀ x : Λ, P x.val = (p x).val := by
  obtain ⟨n, b, rfl⟩ := full
  let H := Submodule.span ℤ (Set.range b)
  let d := b.restrictScalars ℤ
  let f := Γ.subtype.comp p
  let P := b.constr ℝ (fun i => f (d i))
  have h (i) : P (b i) = f (d i) := Module.Basis.constr_basis _ _ _ _
  have he : (P.restrictScalars ℤ).comp H.subtype = f.toIntLinearMap := by
    apply d.ext
    intro i
    change P (b.restrictScalars ℤ i : E) = f (d i)
    rw [Module.Basis.restrictScalars_apply, h]
  exact ⟨P, fun x => LinearMap.congr_fun he x⟩

/-- The phases on the lattice distinguish real dual parameters modulo periods. -/
theorem realTorus_ext {s t : RealTorus Λ} (h : ∀ x : Λ, phase x s = phase x t) : s = t := by
  obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective t
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  intro x
  have hx := h x
  rw [phase_mk, phase_mk, Complex.exp_eq_exp_iff_exp_sub_eq_one,
    Complex.exp_eq_one_iff] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  rw [LinearMap.sub_apply]
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [Complex.ofReal_sub, sub_mul, ha]
  push_cast
  rw [mul_assoc (a : ℂ)]

/-- Pullback along any additive lattice projection with full source. -/
theorem existsUnique_dualProjection (full : FullLattice Λ) (p : Λ →+ Γ) :
    ∃! pull : RealTorus Γ →+ RealTorus Λ, DualProjection p pull := by
  obtain ⟨P, hp⟩ := extendLatticeMap full p
  let pull := QuotientAddGroup.map (periods Γ) (periods Λ) P.dualMap.toAddMonoidHom (by
    intro l hl
    change l.comp P ∈ periods Λ
    intro x
    change ∃ a : ℤ, l (P x.val) = a * (2 * Real.pi)
    rw [hp]
    exact hl (p x))
  have h : DualProjection p pull := by
    intro x t
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective t
    change phase x (QuotientAddGroup.mk (l.comp P)) = _
    rw [phase_mk, phase_mk, LinearMap.comp_apply, hp]
  refine ⟨pull, h, ?_⟩
  intro k hk
  apply AddMonoidHom.ext
  intro t
  exact realTorus_ext fun x => (hk x t).trans (h x t).symm

omit [Module ℝ B] in
/-- Adding back the height of the Levi origin recovers the original chart. -/
private theorem basedAmbient_add (L : SourceLevi X M) (g : Weighted.HeightImage X.α ≃+ Γ)
    (u : rationalPoints X.G) :
    (basedAmbient L g).height u + g ((Weighted.twistedHeight X.α).height L.L.z) =
      g ((Weighted.twistedHeight X.α).height u) := by
  let C := Weighted.twistedHeight X.α
  change -g (C.height L.L.z) + g C.origin + g (C.linear (Additive.ofMul u)) +
    g (C.height L.L.z) = g (C.origin + C.linear (Additive.ofMul u))
  rw [map_add g C.origin, add_assoc (-g (C.height L.L.z)), neg_add_cancel_comm]

set_option maxHeartbeats 600000 in
/-- Lattice coordinates, affine compatibility and dual projection for a rational Levi. -/
theorem rationalHeights : RationalHeightsStatement.{v,w} := by
  intro F _ _ _ _ _ X M L
  refine ⟨hasLatticeCoordinates M, hasLatticeCoordinates X, ?_⟩
  intro E _ _ Λ B _ _ Γ e g full _ C D p
  have ha (x : Λ) : g (projectHeight L e x) = p x + g (C.height L.L.z) :=
    map_add g (Weighted.leviHeightLinear L.L (e.symm x)) (C.height L.L.z)
  have hb (u : rationalPoints X.G) :
      (basedAmbient L g).height u + g (C.height L.L.z) = g (C.height u) :=
    basedAmbient_add L g u
  refine ⟨ha, ?_, ?_, ?_, existsUnique_dualProjection full p, (spectralMeasure Λ full).2.2.1⟩
  · intro m
    have hm : projectHeight L e (e (D.height m)) = C.height (L.L.chart.j m) := by
      rw [projectHeight, e.symm_apply_apply]
      exact (Weighted.leviHeightLaws L.L).2.1 m
    refine ⟨hm, ?_⟩
    exact add_right_cancel ((ha (e (D.height m))).symm.trans
      ((congrArg g hm).trans (hb (L.L.chart.j m)).symm))
  · intro j
    exact zero_add (e (D.height j.val))
  · intro b b'
    constructor
    · apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext u
      change b (g.symm ((basedAmbient L g).height u + g (C.height L.L.z))) * f u =
        b (C.height u) * f u
      rw [hb, g.symm_apply_apply]
    · intro x
      change b (g.symm (p x + g (C.height L.L.z))) = _
      rw [← ha, g.symm_apply_apply]

end Langlands.Stabilization.Local.WeightedPadic
