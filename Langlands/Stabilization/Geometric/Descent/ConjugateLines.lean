import Langlands.Stabilization.Geometric.Descent.DescendantRescale

/-! # Choosing a component-invariant normalization of the unipotent basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport

/-- Take the same nonzero vector on every occurrence of a line. -/
private theorem scales {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I → V) (hn : ∀ i, v i ≠ 0) :
    ∃ w : I → ℂˣ, ∀ i b (z : ℂˣ), v i = (z : ℂ) • v b → w b = w i * z := by
  let L (i : I) : {s : Set V // s.Nonempty} :=
    ⟨Set.range fun z : ℂˣ => (z : ℂ) • v i, Set.range_nonempty _⟩
  let e : {s : Set V // s.Nonempty} → V := fun s => s.property.choose
  have h (i : I) : ∃ a : ℂˣ, (a : ℂ) • v i = e (L i) := (L i).property.choose_spec
  choose w hw using h
  refine ⟨w, fun i b z hz => ?_⟩
  have he : L i = L b := by
    apply Subtype.ext
    apply Set.Subset.antisymm
    · rintro _ ⟨r, rfl⟩
      refine ⟨r * z, ?_⟩
      dsimp only
      rw [hz, Units.val_mul, mul_smul]
    · rintro _ ⟨r, rfl⟩
      refine ⟨r / z, ?_⟩
      dsimp only
      rw [hz, smul_smul, ← Units.val_mul, div_mul_cancel]
  apply Units.ext
  apply smul_left_injective ℂ (hn b)
  dsimp only
  rw [hw b, ← he, ← hw i, hz, Units.val_mul, mul_smul]

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary)

/-- Lifted conjugation carries each coordinate to a scalar multiple of a
coordinate. No permutation or choice of the scalars is part of the data. -/
structure ConjugateLines (R : J.GermTransport A D .ordinary) : Prop where
  tests : ∀ g f, ∃ t, ConjugateTest (d.testValues U) g f t
  lines : ∀ g (i : ↥(D.ΓunipAt k)), ∃ (b : ↥(D.ΓunipAt k)) (z : ℂˣ),
    ∀ f t, ConjugateTest (d.testValues U) g f t →
      D.invariant i.val t = (z : ℂ) * D.invariant b.val f
  nonzero : ∀ i, R.ordinary i ≠ 0

include R in
private theorem inner_compare {l l' : localLifts q x}
    (he : localLiftProjection q x l = localLiftProjection q x l')
    (i : ↥(D.ΓunipAt k)) {f t t' : U.space}
    (ht : ConjugateTest (d.testValues U) l f t)
    (ht' : ConjugateTest (d.testValues U) l' f t') :
    D.invariant i.val t = D.invariant i.val t' := by
  have hk : l⁻¹ * l' ∈ (localLiftProjection q x).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  apply R.inner hk i
  intro y
  rw [ht', ht, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- The scalar relating two conjugate coordinates can be read after transport.
Right multiplication permutes the summands of the component mean. -/
theorem transport_scalar
    (htest : ∀ g f, ∃ t, ConjugateTest (d.testValues U) g f t)
    (g : localLifts q x) (i b : ↥(D.ΓunipAt k)) (z : ℂˣ)
    (h : ∀ f t, ConjugateTest (d.testValues U) g f t →
      D.invariant i.val t = (z : ℂ) * D.invariant b.val f) :
    R.ordinary i = (z : ℂ) • R.ordinary b := by
  ext f
  obtain ⟨t, v, hv, he⟩ := R.descend f
  obtain ⟨u, rfl, hu⟩ := (show d.RationalMean t v from hv)
  unfold ordinary
  rw [R.transport_eval _ he, LinearMap.smul_apply, R.transport_eval _ he, smul_eq_mul]
  let _ := Fintype.ofFinite (LocalRationalComponents x)
  have hr (c : LocalRationalComponents x) :
      D.invariant i.val (u (c * localLiftProjection q x g)) =
        (z : ℂ) * D.invariant b.val (u c) := by
    obtain ⟨l, hl, ht⟩ := hu c
    obtain ⟨l', hl', ht'⟩ := hu (c * localLiftProjection q x g)
    obtain ⟨s, hs⟩ := htest g (u c)
    have hls : ConjugateTest (d.testValues U) (l * g) t s := by
      intro y
      rw [hs, ht, map_mul]
      rfl
    exact (R.inner_compare (by rw [hl', map_mul, hl]) i ht' hls).trans (h _ _ hs)
  have hsum : (∑ c, D.invariant i.val (u c)) = ∑ c, (z : ℂ) * D.invariant b.val (u c) :=
    (Equiv.sum_comp (Equiv.mulRight (localLiftProjection q x g))
      (fun c => D.invariant i.val (u c))).symm.trans (Finset.sum_congr rfl fun c _ => hr c)
  unfold componentMean
  rw [map_smul, map_smul, map_sum, map_sum, hsum, ← Finset.mul_sum,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

variable {R}

theorem ConjugateLines.normalize (h : R.ConjugateLines) :
    ∃ s : D.Γ → ℂˣ, (∀ i ∉ D.ΓunipAt k, s i = 1) ∧ D.FixesRegular s ∧
      ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k) := by
  obtain ⟨w, hw⟩ := scales R.ordinary h.nonzero
  let r := if hr : ∃ i, D.RegularUnip k i then w hr.choose else 1
  let s (a : D.Γ) := if ha : a ∈ D.ΓunipAt k then r⁻¹ * w ⟨a, ha⟩ else 1
  have hs (i : ↥(D.ΓunipAt k)) : s i.val = r⁻¹ * w i := dite_eq_left i.property
  have hreg : D.FixesRegular s := by
    intro δ c hc
    by_cases ha : D.orbital c ∈ D.ΓunipAt k
    · let i : ↥(D.ΓunipAt k) := ⟨_, ha⟩
      have hi : D.RegularUnip k i := ⟨δ, c, hc, rfl⟩
      have hr : ∃ a, D.RegularUnip k a := ⟨i, hi⟩
      rw [show D.orbital c = i.val from rfl, hs, show r = w i by
        unfold r
        rw [dite_eq_left hr, hr.choose_spec.unique hi], inv_mul_cancel]
    · exact dite_eq_right ha
  refine ⟨s, fun _ ha => dite_eq_right ha, hreg, h.tests, ?_, ?_⟩
  · exact fun _ hl i _ _ ht => (R.rescaleDescendant hreg).inner hl i ht
  · intro g i
    obtain ⟨b, z, hz⟩ := h.lines g i
    have hw' := hw i b z (R.transport_scalar h.tests g i b z hz)
    refine ⟨b, fun f t ht => ?_⟩
    change (D.rescale s).invariant b.val f = (D.rescale s).invariant i.val t
    rw [D.rescale_invariant, D.rescale_invariant, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, hs, hs, hw', hz f t ht, ← mul_assoc r⁻¹, Units.val_mul, mul_assoc]

theorem conjugateLines_iff : R.ConjugateLines ↔
    ∃ s : D.Γ → ℂˣ, (∀ i ∉ D.ΓunipAt k, s i = 1) ∧ D.FixesRegular s ∧
      ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k) := by
  refine ⟨ConjugateLines.normalize, ?_⟩
  rintro ⟨s, _, hs, hc⟩
  refine ⟨hc.tests, ?_, fun i hi => ?_⟩
  · intro g i
    obtain ⟨b, hb⟩ := hc.preserved g i
    refine ⟨b, s b.val / s i.val, fun f t ht => ?_⟩
    have he : (D.rescale s).invariant b.val f = (D.rescale s).invariant i.val t := hb f t ht
    rw [D.rescale_invariant, D.rescale_invariant, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul] at he
    rw [Units.val_div_eq_div_val, div_mul_eq_mul_div, he, mul_div_cancel_left₀ _ (s i.val).ne_zero]
  · apply (R.rescaleDescendant hs).ordinary_ne_zero hc i
    rw [R.rescaleDescendant_apply, hi, smul_zero]

end Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport
