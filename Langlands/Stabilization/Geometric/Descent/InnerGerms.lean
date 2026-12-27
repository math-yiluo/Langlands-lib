import Langlands.Stabilization.Geometric.Descent.GermTransport
import Langlands.Stabilization.Geometric.LocalOrbitalSpace
import Langlands.Stabilization.Geometric.UnipotentCellIntegrals
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection

/-! # Inner conjugation on unipotent forms detected by ordinary germs -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}

private theorem value_inner {y : Z.domain S k} (m : OrbitalLift.QuotientMeasure y)
    (g : Z.domain S k) {f t : U.space}
    (ht : ∀ a : Z.domain S k, t.val ⟨k, a⟩ = f.val ⟨k, MulAut.conj g a⟩) :
    OrbitalLift.value m t = OrbitalLift.value m f := by
  unfold OrbitalLift.value
  rw [show (fun a : Z.domain S k => t.val ⟨k, a⟩) =
    (fun a => f.val ⟨k, g * a * g⁻¹⟩) from funext ht]
  exact orbitalIntegral_conjugate_function y m g (fun a => f.val ⟨k, a⟩)

set_option maxHeartbeats 500000 in
theorem RegularPoint.ordinary_inner {y : H.ComponentPoints S k}
    (a : RegularPoint ζ (S := S) ⟨k, y⟩) (N : D.RegularNormalization)
    (g : Z.domain S k) {f t : U.space}
    (ht : ∀ z : Z.domain S k, t.val ⟨k, z⟩ = f.val ⟨k, MulAut.conj g z⟩) :
    a.form D .ordinary f = a.form D .ordinary t := by
  let L := N.lifts a.stable
  have h := a.mem
  rw [← L.represents a.orbit] at h
  obtain ⟨_, _, e⟩ := h
  have hk : k = L.component a.orbit := congrArg Sigma.fst e
  have aux {i : H.Indices S} (hi : k = i) {b : Z.domain S i}
      (m : OrbitalLift.QuotientMeasure b) : OrbitalLift.value m t = OrbitalLift.value m f := by
    subst i
    exact value_inner m g ht
  apply mul_left_cancel₀ (Units.ne_zero (a.ratio N))
  rw [← a.integral_eq N, ← a.integral_eq N]
  exact (aux hk (L.measure a.orbit)).symm

private theorem testValues_zero (d : LocalDescendant q x k) (f : U.space)
    {a : H.ComponentPoints S k} (ha : a ∉ Z.domain S k) :
    d.testValues U f (d.pointsEquiv a) = 0 := by
  simp [LocalDescendant.testValues, ha]

set_option maxHeartbeats 500000 in
/-- The neutral lifts act by conjugation by elements of the height domain.
The central correction works simultaneously for all test functions. -/
theorem LocalDescendant.inner_tests (d : LocalDescendant q x k) (U : GeometricTests ζ S)
    {l : localLifts q x} (hl : l ∈ (localLiftProjection q x).ker) :
    ∃ g : Z.domain S k, ∀ f t : U.space, ConjugateTest (d.testValues U) l f t ↔
      ∀ a : Z.domain S k, t.val ⟨k, a⟩ = f.val ⟨k, MulAut.conj g a⟩ := by
  let b := d.pointsEquiv.symm ⟨l, hl⟩
  obtain ⟨z, hz, h⟩ := (Z.heightCorrection U.arch) k b
  let g : Z.domain S k := ⟨b * z, h⟩
  have he (a : H.ComponentPoints S k) :
      localLiftConjugation q x l (d.pointsEquiv a) = d.pointsEquiv (MulAut.conj g.val a) := by
    change _ = d.pointsEquiv (MulAut.conj (b * z) a)
    rw [map_mul, MulAut.mul_apply, MulAut.conj_apply z, ← Subgroup.mem_center_iff.mp hz,
      mul_inv_cancel_right, MulAut.conj_apply, map_mul, map_mul, map_inv]
    simp only [b, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨g, fun f t => ⟨fun ht a => ?_, fun ht p => ?_⟩⟩
  · rw [← d.testValues_apply t, ht, he]
    exact d.testValues_apply f (MulAut.conj g a)
  · obtain ⟨a, rfl⟩ := d.pointsEquiv.surjective p
    rw [he]
    by_cases ha : a ∈ Z.domain S k
    · exact (d.testValues_apply t ⟨a, ha⟩).trans
        ((ht ⟨a, ha⟩).trans (d.testValues_apply f (MulAut.conj g ⟨a, ha⟩)).symm)
    · have hn : MulAut.conj g.val a ∉ Z.domain S k := by
        intro hx
        apply ha
        have hy := (Z.domain S k).mul_mem
          ((Z.domain S k).mul_mem ((Z.domain S k).inv_mem g.property) hx) g.property
        simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using hy
      exact (testValues_zero d t ha).trans (testValues_zero d f hn).symm

/-- Closure of restrictions to the indicated component under inner conjugation
by elements of its height domain. -/
def InnerClosedAt {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    (U : GeometricTests ζ S) (k : H.Indices S) : Prop :=
  ∀ (g : Z.domain S k) (f : U.space), ∃ t : U.space,
    ∀ a : Z.domain S k, t.val ⟨k, a⟩ = f.val ⟨k, MulAut.conj g a⟩

theorem ConjugationCompatible.innerClosedAt
    (hc : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k)) :
    InnerClosedAt U k := by
  intro g f
  obtain ⟨t, ht⟩ := hc.tests (d.pointsEquiv g.val).val f
  refine ⟨t, fun a => ?_⟩
  rw [← d.testValues_apply t, ht, ← d.testValues_apply f]
  apply congrArg (d.testValues U f)
  change _ = d.pointsEquiv (g.val * a.val * g.val⁻¹)
  rw [map_mul, map_mul, map_inv]
  rfl

namespace JordanSlice.GermTransport

variable (R : J.GermTransport A D .ordinary)

include R in
theorem inner {l : localLifts q x} (hl : l ∈ (localLiftProjection q x).ker)
    (i : ↥(D.ΓunipAt k)) {f t : U.space} (ht : ConjugateTest (d.testValues U) l f t) :
    D.invariantUnipAt k i f = D.invariantUnipAt k i t := by
  obtain ⟨g, hg⟩ := d.inner_tests U hl
  apply R.eq_of_germ_eq (E := D.invariantUnipAt k i) (Set.mem_range_self i)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun a : J.Sample => a.descendant.ordinary_inner R.descendant g
    ((hg f t).mp ht)

include R in
theorem compatible_iff_of_subsingleton (hs : Subsingleton (LocalRationalComponents x)) :
    ConjugationCompatible (d.testValues U) (D.invariantUnipAt k) ↔ InnerClosedAt U k := by
  refine ⟨ConjugationCompatible.innerClosedAt, fun hU => ?_⟩
  have hl (l : localLifts q x) : l ∈ (localLiftProjection q x).ker := hs.elim _ _
  refine ⟨fun l f => ?_, fun _ h i _ _ ht => R.inner h i ht,
    fun l i => ⟨i, fun _ _ ht => R.inner (hl l) i ht⟩⟩
  obtain ⟨g, hg⟩ := d.inner_tests U (hl l)
  obtain ⟨t, ht⟩ := hU g f
  exact ⟨t, (hg f t).mpr ht⟩

include R in
/-- For connected full centralizers, closure of the test space under inner
conjugation suffices for compatibility of the entire unipotent basis. -/
theorem compatible_of_connected (hc : ∀ v : S, ConnectedSpace
    (fullCentralizer ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive
      (x v)).group.X.left) (hU : InnerClosedAt U k) :
    ConjugationCompatible (d.testValues U) (D.invariantUnipAt k) :=
  (R.compatible_iff_of_subsingleton (subsingleton_localRationalComponents (y := x) hc)).mpr hU

end JordanSlice.GermTransport
end Langlands.Stabilization.Geometric.Descent
