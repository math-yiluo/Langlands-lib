import Langlands.Stabilization.Geometric.Descent.JordanLabels
import Langlands.Stabilization.Geometric.OrbitalLift

/-! # Comparing singular orbital measures by regular germ matching -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    (R : J.GermTransport A D .ordinary)
    {p : RationalOrbit χ S} {b : RationalOrbit ζ S}

/-- A comparison of ordinary integrals at the two rational lifts for every pair
of tests whose normalized regular integrals agree near the identity on the slice. -/
def MatchesMeasure (m : OrbitalLift.QuotientMeasure p.heightPoint)
    (n : OrbitalLift.QuotientMeasure b.heightPoint) (z : ℂˣ) : Prop :=
  ∀ (f : T.space) (t : U.space),
    (∀ᶠ a in J.atOne, a.ambient.integral R.ambient .ordinary f *
      (a.descendant.ratio R.descendant : ℂ) =
      a.descendant.integral R.descendant .ordinary t * (a.ambient.ratio R.ambient : ℂ)) →
    OrbitalLift.value m f = (z : ℂ) * OrbitalLift.value n t

variable {m : OrbitalLift.QuotientMeasure p.heightPoint}
    {n : OrbitalLift.QuotientMeasure b.heightPoint} {c r : ℂˣ}
    (hm : p.HasOrbitalRatio A m c) (hn : b.HasOrbitalRatio D n r)
    {a : ↥(D.ΓunipAt k)} (ha : D.orbital b.orbitalClass = a.val)

include hm hn ha in
theorem matchesMeasure_iff_smul (z : ℂˣ) : R.MatchesMeasure m n z ↔
    (c : ℂ) • A.invariant (A.orbital p.orbitalClass) = ((z * r : ℂˣ) : ℂ) • R.ordinary a := by
  have he (f : T.space) (t : U.space)
      (ht : J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary t) :
      R.ordinary a f = D.invariant (D.orbital b.orbitalClass) t := by
    unfold ordinary
    rw [R.transport_eval _ ht, ha]
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    obtain ⟨t, ht⟩ := R.exists_test f
    have hv := h f t ((J.germ_eq_iff_integral .ordinary R.ambient R.descendant f t).mp ht)
    rw [hm.value_eq, hn.value_eq, ← mul_assoc, ← Units.val_mul, ← he f t ht] at hv
    exact hv
  · intro h f t ht
    have hv := DFunLike.congr_fun h f
    rw [LinearMap.smul_apply, LinearMap.smul_apply, he f t
      ((J.germ_eq_iff_integral .ordinary R.ambient R.descendant f t).mpr ht)] at hv
    rw [hm.value_eq, hn.value_eq, ← mul_assoc, ← Units.val_mul]
    exact hv

private theorem scaled_basis_eq {I M : Type*} [AddCommGroup M] [Module ℂ M] {v : I → M}
    (hi : LinearIndependent ℂ v) {i j : I} {c r : ℂˣ}
    (h : (c : ℂ) • v i = (r : ℂ) • v j) : i = j ∧ c = r := by
  have he : Finsupp.single i (c : ℂ) = Finsupp.single j (r : ℂ) :=
    hi (by simpa [Finsupp.linearCombination_apply] using h)
  rcases (Finsupp.single_eq_single_iff ..).mp he with ⟨hij, hcr⟩ | ⟨hc, _⟩
  · exact ⟨hij, Units.ext hcr⟩
  · exact (c.ne_zero hc).elim

variable (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    (hB : R.BasisOn (J.ordinaryFamily A (A.orbital p.orbitalClass).1))

include hm hn ha h hB in
theorem matchesMeasure_iff (z : ℂˣ) : R.MatchesMeasure m n z ↔
    A.invariant (A.orbital p.orbitalClass) = R.ordinary a ∧ c = z * r := by
  rw [R.matchesMeasure_iff_smul hm hn ha]
  constructor
  · intro he
    let w := (A.orbital p.orbitalClass).1
    let l := R.ordinaryLabelsEquiv h hB ⟨d.invariantOrbit D a, Set.mem_range_self _⟩
    have hl : A.invariant ⟨w, l.val⟩ = R.ordinary a := R.ordinaryLabelsEquiv_apply h hB a
    rw [← hl] at he ⊢
    have hi : LinearIndependent ℂ (fun i : A.gamma w => A.invariant ⟨w, i⟩) :=
      (A.A w).linearIndependent.map' (A.U w).subtype (Submodule.ker_subtype _)
    obtain ⟨hi', hc⟩ := scaled_basis_eq hi (i := (A.orbital p.orbitalClass).2) (j := l.val) he
    exact ⟨congrArg (fun i : A.gamma w => A.invariant ⟨w, i⟩) hi', hc⟩
  · rintro ⟨he, hc⟩
    rw [he, hc]

include hm hn ha h hB in
theorem matchesMeasure_iff_orbit {y : ↥(D.ΓunipAt k)}
    (hy : A.invariant (A.orbital p.orbitalClass) = R.ordinary y) (z : ℂˣ) :
    R.MatchesMeasure m n z ↔ a ∈ d.invariantOrbit D y ∧ c = z * r := by
  rw [R.matchesMeasure_iff hm hn ha h hB, hy, eq_comm (a := R.ordinary y), R.ordinary_eq_iff h]

end Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport
