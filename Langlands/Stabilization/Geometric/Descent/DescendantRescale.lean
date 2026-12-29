import Langlands.Stabilization.Geometric.Descent.InnerGerms
import Langlands.Stabilization.Geometric.Descent.RescaleBasis
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple

/-! # Singular changes of scale on the descendant of an ordinary Jordan slice -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}

namespace DistributionBasis

/-- The regular orbital labels among the unipotent coordinates on one component. -/
def RegularUnip (D : DistributionBasis ζ S U) (k : H.Indices S) (a : ↥(D.ΓunipAt k)) : Prop :=
  ∃ (δ : ζ.RegularStableClass S) (c : ζ.OrbitalClass S), c ∈ δ.orbits ∧ D.orbital c = a.val

theorem regularUnip_orbit (δ : ζ.RegularStableClass S) {c : ζ.OrbitalClass S}
    (hc : c ∈ δ.orbits) (ha : D.orbital c ∈ D.ΓunipAt k) :
    c.val = Z.orbit (Z.domain S) k 1 := by
  obtain ⟨l, y, s, hy, hs, hpart⟩ := D.orbitalPart c
  have hmem : (⟨l, y.val⟩ : H.Points S) ∈ c.val := hy.symm ▸ Z.mem_orbit (Z.domain S) l _
  have he : s.val = y.val := by
    funext v
    exact (hpart v).unique ⟨(δ.regular c hc _ hmem v).1.1, 1,
      by intro n ρ; simp, Commute.one_right _, (mul_one _).symm⟩
  rw [he] at hs
  exact hy.trans (hs.symm.trans ha)

theorem RegularUnip.unique {a b : ↥(D.ΓunipAt k)}
    (ha : D.RegularUnip k a) (hb : D.RegularUnip k b) : a = b := by
  obtain ⟨δ, c, hc, hca⟩ := ha
  obtain ⟨ε, e, he, heb⟩ := hb
  apply Subtype.ext
  rw [← hca, ← heb]
  exact congrArg D.orbital (Subtype.ext ((regularUnip_orbit δ hc (hca.symm ▸ a.property :
    D.orbital c ∈ D.ΓunipAt k)).trans (regularUnip_orbit ε he (heb.symm ▸ b.property :
      D.orbital e ∈ D.ΓunipAt k)).symm))

end DistributionBasis

namespace Descent.JordanSlice

variable {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {s : D.Γ → ℂˣ} (hs : D.FixesRegular s)

theorem rescale_descendant (hs : D.FixesRegular s) (t : U.space) :
    J.descendantGerm (D.rescale s) .ordinary t = J.descendantGerm D .ordinary t := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun a => LinearMap.congr_fun (a.descendant.rescale_form hs .ordinary) t

theorem rescale_descendant_matches (hs : D.FixesRegular s) (f : T.space) (t : U.space) :
    J.Matches A (D.rescale s) .ordinary f t ↔ J.Matches A D .ordinary f t := by
  simp only [Matches, rescale_descendant hs]

namespace GermTransport

variable (R : J.GermTransport A D .ordinary)

/-- Rescaling singular descendant coordinates leaves the regular germs and
the component averages on tests unchanged. -/
def rescaleDescendant (hs : D.FixesRegular s) : J.GermTransport A (D.rescale s) .ordinary where
  sampled := R.sampled
  ambient := R.ambient
  descendant := hs.normalization R.descendant
  descend f := by
    obtain ⟨t, ht⟩ := R.descend f
    exact ⟨t, (rescale_descendant_matches hs f t).mpr ht⟩
  lift t := by
    obtain ⟨f, hf⟩ := R.lift t
    exact ⟨f, (rescale_descendant_matches hs f t).mpr hf⟩
  detects := by
    rintro _ ⟨a, rfl⟩ t ht
    rw [LinearMap.mem_ker, rescale_descendant hs] at ht
    change (D.rescale s).invariant a.val t = 0
    have h : D.invariant a.val t = 0 :=
      R.detects _ (Set.mem_range_self (f := D.invariantUnipAt k) a) (LinearMap.mem_ker.mpr ht)
    rw [D.rescale_invariant, LinearMap.smul_apply, h, smul_zero]

theorem rescaleDescendant_apply (hs : D.FixesRegular s) (a : ↥(D.ΓunipAt k)) :
    (R.rescaleDescendant hs).ordinary a = (s a.val : ℂ) • R.ordinary a := by
  ext f
  obtain ⟨t, ht⟩ := R.exists_test f
  have ht' := ht.trans (rescale_descendant (J := J) hs t).symm
  unfold ordinary
  rw [(R.rescaleDescendant hs).transport_eval _ ht', LinearMap.smul_apply,
    R.transport_eval _ ht, D.rescale_invariant, LinearMap.smul_apply]

end GermTransport
end Descent.JordanSlice
end Langlands.Stabilization.Geometric
