import Langlands.Stabilization.Geometric.TestMultipliers
import Mathlib.Algebra.Ring.GeomSum

/-! # Interpolation of finite lists of invariant distributions -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} {N : D.RegularNormalization}

attribute [local instance] GeometricTests.partTopology

namespace DistributionBasis.StableMultipliers

variable (M : D.StableMultipliers N)

theorem support_act (a : M.R) (f : T.space) : T.support (M.act a f) ⊆ T.support f := by
  let _ := GeometricTests.domainTopology Z V
  apply Set.image_mono
  apply closure_mono
  intro x hx
  exact fun h => hx (show a.val x * f.val x = 0 by rw [h, mul_zero])

theorem act_stablyNull (a : M.R) {f : T.space} (hf : f ∈ D.stablyNull) :
    M.act a f ∈ D.stablyNull := by
  apply (N.null _).mpr
  intro δ
  obtain ⟨c, hc⟩ := M.regular a δ
  have hi (i : ↥δ.orbits) : (N.lifts δ).value i (M.act a f) = c * (N.lifts δ).value i f := by
    unfold RegularLifts.value OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
    rw [← integral_const_mul]
    congr 1
    funext q
    refine Quotient.inductionOn q fun g => ?_
    change a.val _ * f.val _ = c * f.val _
    rw [MonoidHom.id_apply, hc i g]
  simp_rw [hi]
  rw [← Finset.mul_sum, (N.null f).mp hf δ, mul_zero]

private theorem multiple {γ : D.Γ} {a b : M.R} (hab : a ∣ b)
    (ha : ∀ f : T.space, D.invariant γ (M.act a f) = 0) (f : T.space) :
    D.invariant γ (M.act b f) = 0 := by
  obtain ⟨d, rfl⟩ := hab
  have h : M.act (a * d) f = M.act a (M.act d f) := by
    apply Subtype.ext
    exact mul_assoc a.val d.val f.val
  rw [h, ha]

private theorem killOffPart (hs : M.Separates) (ho : M.FiniteOrder) (p : ζ.Part V)
    (s : Finset D.Γ) : ∃ b : M.R, Set.EqOn b.val 1 (ζ.heightLocus V p) ∧
      ∀ γ ∈ s, γ.1 ≠ p → ∀ f : T.space, D.invariant γ (M.act b f) = 0 := by
  have h (γ : D.Γ) : ∃ a : M.R, Set.EqOn a.val 1 (ζ.heightLocus V p) ∧
      (γ.1 ≠ p → ∀ f : T.space, D.invariant γ (M.act a f) = 0) := by
    by_cases he : γ.1 = p
    · exact ⟨1, fun _ _ => rfl, fun hn => (hn he).elim⟩
    obtain ⟨a, hp, hγ⟩ := hs p γ.1 (Ne.symm he)
    obtain ⟨n, hn⟩ := ho γ a hγ
    refine ⟨a ^ n, ?_, fun _ => hn⟩
    intro x hx
    change (a.val ^ n) x = 1
    rw [Pi.pow_apply, hp hx, Pi.one_apply, one_pow]
  choose m hm he using h
  refine ⟨∏ γ ∈ s, m γ, ?_, fun γ hγ hn =>
    M.multiple (Finset.dvd_prod_of_mem m hγ) (he γ hn)⟩
  intro x hx
  change (M.R.val (∏ γ ∈ s, m γ)) x = 1
  rw [map_prod, Finset.prod_apply]
  exact Finset.prod_eq_one fun γ _ => hm γ hx

/-- A single multiplier interpolates the whole finite list simultaneously
for every input test. -/
theorem interpolate (hs : M.Separates) (ho : M.FiniteOrder) (p : ζ.Part V)
    (s : Finset D.Γ) : ∃ a : M.R, ∀ γ ∈ s, ∀ f : T.space,
      D.invariant γ (M.act a f) = if γ.1 = p then D.invariant γ f else 0 := by
  obtain ⟨b, hb, hz⟩ := M.killOffPart hs ho p s
  have h (γ : D.Γ) : ∃ n : ℕ, γ.1 = p → ∀ f : T.space,
      D.invariant γ (M.act ((1 - b) ^ n) f) = 0 := by
    by_cases he : γ.1 = p
    · obtain ⟨n, hn⟩ := ho γ (1 - b) (by
        rw [he]
        intro x hx
        change 1 - b.val x = 0
        rw [hb hx, Pi.one_apply, sub_self])
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hi => (he hi).elim⟩
  choose n hn using h
  let r := s.sup n
  let d := (1 - b) ^ r
  refine ⟨1 - d, ?_⟩
  intro γ hγ f
  split_ifs with he
  · have hd : D.invariant γ (M.act d f) = 0 :=
      M.multiple (pow_dvd_pow (1 - b) (Finset.le_sup hγ)) (hn γ he) f
    have heq : M.act (1 - d) f = f - M.act d f := by
      apply Subtype.ext
      change (1 - d.val) * f.val = f.val - d.val * f.val
      rw [sub_mul, one_mul]
    rw [heq, map_sub, hd, sub_zero]
  · have hb' : b ∣ 1 - d := by
      simpa only [sub_sub_cancel] using one_sub_dvd_one_sub_pow (1 - b) r
    exact M.multiple hb' (hz γ hγ he) f

private theorem variation (hs : M.Separates) (ho : M.FiniteOrder) (k : GeometricRange)
    (hg : ∀ p : ζ.Part V, k.allowed p → ∀ f : T.space, ∃ g ∈ k.tests T,
      Disjoint (T.support (f - g)) (ζ.locus V p) ∧ (f ∈ D.stablyNull → g ∈ D.stablyNull)) :
    D.LocalVariation k := by
  intro p hp f
  obtain ⟨g, hg, hdis, hn⟩ := hg p hp f
  refine ⟨T.support g, ⟨{g}, by simp⟩, ?_⟩
  intro s
  obtain ⟨a, ha⟩ := M.interpolate hs ho p s
  refine ⟨M.act a g, ?_, M.support_act a g, fun hf => M.act_stablyNull a (hn hf), ?_⟩
  · cases k with
    | orbital => exact Submodule.mem_top
    | elliptic => exact Admissible.mono hg (Set.image_mono (M.support_act a g))
  intro γ hγ
  rw [ha γ hγ]
  split_ifs with he
  · have hz : D.invariant γ (f - g) = 0 := by
      obtain ⟨C, _, hc, hv⟩ := D.supported γ
      apply hv
      refine hdis.mono_right ?_
      rintro x ⟨c, hC, hx⟩
      exact ⟨_, he ▸ D.liesOver γ, c, hc c hC, hx⟩
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  · rfl

end DistributionBasis.StableMultipliers

/-- Finite order gives both variations, with the extra germ hypothesis
only for the elliptic range. -/
theorem testMultipliers : TestMultipliersStatement.{u} := by
  intro F _ _ G Z ζ V T D N M hs ho
  refine ⟨M.variation hs ho .orbital ?_, M.variation hs ho .elliptic⟩
  intro p _ f
  refine ⟨f, Submodule.mem_top, ?_, id⟩
  let _ := GeometricTests.domainTopology Z V
  rw [sub_self]
  change Disjoint (GeometricTests.forgetHeight Z V ''
    closure (Function.support (0 : Z.Domain V → ℂ))) _
  rw [Function.support_zero, closure_empty, Set.image_empty]
  exact Set.disjoint_empty _ |>.symm

end Langlands.Stabilization.Geometric
