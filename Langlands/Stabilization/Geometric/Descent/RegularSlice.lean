import Langlands.Stabilization.Geometric.Descent.ConjugateLines
import Langlands.Stabilization.Geometric.Descent.LocalOrbitalMatch
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # The identity coordinate on a regular ordinary Jordan slice -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {R : J.GermTransport A D .ordinary}

namespace JordanSlice

theorem commute_inclusion (J : JordanSlice d χ ζ) (v : S)
    (y : ((H.localGroup v.val).component (k v)).points) :
    Commute (J.s.val v) (rationalPoints.map (d.map v) y) := by
  have hh := (d.mem_range_iff v _).mp ⟨y, rfl⟩
  have he : x v = rationalPoints.map ((q.localExtension v.val).map (j v)) (J.s.val v) :=
    congrFun J.projects.symm v
  rw [he] at hh
  exact (RationalComponentRatio.commute_of_mem_range_descendantι
    ((q.localExtension v.val).componentQuotient (j v)) (J.s.val v) _ hh).symm

set_option maxHeartbeats 700000 in
/-- Semisimplicity of the product implies semisimplicity of its descendant
factor, provided the latter has a Jordan decomposition. -/
theorem semisimple_factor (J : JordanSlice d χ ζ) (y : Z.domain S k)
    (hr : ∀ v : S, ((G.localGroup v.val).component (j v)).Semisimple ((J.point y).val v))
    {t : H.ComponentPoints S k} (hp : GlobalCentralTorus.JordanPair H k y.val t) :
    y.val = t := by
  apply d.inclusion_injective
  funext v
  have hpart : ((G.localGroup v.val).component (j v)).HasSemisimplePart
      ((J.point y).val v) (J.s.val v * d.inclusion t v) := by
    obtain ⟨hs, u, hu, htu, he⟩ := hp v
    refine ⟨(J.semisimple v).mul_of_commute (hs.map (d.map v)) (J.commute_inclusion v _),
      _, hu.map (d.map v), (J.commute_inclusion v u).mul_left
        (htu.map (rationalPoints.map (d.map v))), ?_⟩
    change J.s.val v * rationalPoints.map (d.map v) (y.val v) = _
    rw [he, map_mul, ← mul_assoc]
    rfl
  have hh := hpart.unique ⟨hr v, 1, by intro n ρ; simp, Commute.one_right _, (mul_one _).symm⟩
  exact (mul_left_cancel (show J.s.val v * d.inclusion t v = J.s.val v * d.inclusion y.val v
    from hh)).symm

namespace GermTransport

/-- In addition to regular classes, keep the identity orbit fixed whether
or not it is regular. -/
def FixesIdentity (D : DistributionBasis ζ S U) (k : H.Indices S) (s : D.Γ → ℂˣ) : Prop :=
  ∀ c : ζ.OrbitalClass S, c.val = Z.orbit (Z.domain S) k 1 → s (D.orbital c) = 1

private theorem compatibility_smul {I : Type*} (B C : I ↪ (U.space →ₗ[ℂ] ℂ)) (r : ℂˣ)
    (he : ∀ i f, C i f = (r : ℂ) • B i f)
    (hc : ConjugationCompatible (d.testValues U) B) :
    ConjugationCompatible (d.testValues U) C := by
  refine ⟨hc.tests, ?_, ?_⟩
  · intro g hg i f t ht
    rw [he, he, hc.inner g hg i f t ht]
  · intro g i
    obtain ⟨b, hb⟩ := hc.preserved g i
    refine ⟨b, fun f t ht => ?_⟩
    rw [he, he, hb f t ht]

private theorem compatibility_change {w s : D.Γ → ℂˣ} (r : ℂˣ)
    (hs : ∀ a : ↥(D.ΓunipAt k), s a.val = r * w a.val)
    (hc : ConjugationCompatible (d.testValues U) ((D.rescale w).invariantUnipAt k)) :
    ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k) := by
  refine compatibility_smul (I := ↥(D.ΓunipAt k)) ((D.rescale w).invariantUnipAt k)
    ((D.rescale s).invariantUnipAt k) r ?_ hc
  intro a f
  change (D.rescale s).invariant a.val f = (r : ℂ) • (D.rescale w).invariant a.val f
  rw [D.rescale_invariant, D.rescale_invariant, LinearMap.smul_apply, LinearMap.smul_apply,
    hs a, Units.val_mul, mul_smul]

theorem ConjugateLines.normalize_identity (h : R.ConjugateLines) :
    ∃ s : D.Γ → ℂˣ, (∀ i ∉ D.ΓunipAt k, s i = 1) ∧ FixesIdentity D k s ∧ D.FixesRegular s ∧
      ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k) := by
  obtain ⟨w, _, _, hc⟩ := h.normalize
  let r := if hr : ∃ c : ζ.OrbitalClass S, c.val = Z.orbit (Z.domain S) k 1
    then w (D.orbital hr.choose) else 1
  let s (i : D.Γ) := if i ∈ D.ΓunipAt k then r⁻¹ * w i else 1
  have hid : FixesIdentity D k s := by
    intro c he
    by_cases hi : D.orbital c ∈ D.ΓunipAt k
    · have hr : ∃ b : ζ.OrbitalClass S, b.val = Z.orbit (Z.domain S) k 1 := ⟨c, he⟩
      have heq : hr.choose = c := Subtype.ext (hr.choose_spec.trans he.symm)
      unfold s r
      rw [ite_eq_left hi, dite_eq_left hr, heq, inv_mul_cancel]
    · exact ite_eq_right hi
  refine ⟨s, fun _ hi => ite_eq_right hi, hid, ?_,
    compatibility_change (s := s) (w := w) r⁻¹ (fun a => ite_eq_left a.property) hc⟩
  intro δ c hmem
  by_cases hi : D.orbital c ∈ D.ΓunipAt k
  · exact hid c (DistributionBasis.regularUnip_orbit δ hmem hi)
  · exact ite_eq_right hi

end GermTransport
end JordanSlice

namespace LocalOrbitalMatch

variable {a : χ.OrbitalClass S} (M : LocalOrbitalMatch R a)

theorem identity_of_regular {δ : χ.RegularStableClass S} (ha : a ∈ δ.orbits) :
    M.b.val = Z.orbit (Z.domain S) k 1 := by
  have hm : (⟨j, (J.point M.y).val⟩ : G.Points S) ∈ a.val := by
    rw [← M.ambient.represents]
    exact q.globalKernel.mem_orbit (q.globalKernel.domain S) _ _
  have hry := fun v => (δ.regular a ha _ hm v).1.1
  obtain ⟨l, y, t, he, _, hp⟩ := D.orbitalPart M.b
  have hy : (⟨k, M.y.val⟩ : H.Points S) ∈ Z.orbit (Z.domain S) l y.val := by
    rw [← he, ← M.descendant.represents]
    exact Z.mem_orbit (Z.domain S) _ _
  obtain ⟨z, g, hz⟩ := hy
  obtain rfl : l = k := (congrArg Sigma.fst hz).symm
  have hy' := eq_of_heq (Sigma.mk.inj hz).2
  have ht := (show GlobalCentralTorus.JordanPair H l y.val t.val from hp).translate (Z := Z) z g.val
  rw [← hy'] at ht
  have ht' := J.semisimple_factor M.y hry ht
  rw [← ht'] at ht
  exact ((D.orbitalPart M.b).unique
    ⟨l, M.y, M.y, M.descendant.represents.symm, M.descendant.represents.symm, ht⟩).symm.trans
      M.unipotent

end LocalOrbitalMatch
end Langlands.Stabilization.Geometric.Descent
