import Langlands.Covering.KaplanSzpruch.CoverTopology
import Langlands.Covering.KaplanSzpruch.ContractedLifts
import Langlands.Covering.KaplanSzpruch.ParabolicPoints
import Langlands.Covering.KaplanSzpruch.CartanBasis
import Langlands.Covering.KaplanSzpruch.UniformConjugation

/-! # Local splittings of finite central extensions of reductive groups -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits

namespace Langlands.Covering.KaplanSzpruch

/-- Kaplan–Szpruch §2, with the uniform conclusions of Lemmas 2.2 and 2.3. -/
theorem localSplittings : LocalSplittingsStatement.{u,v} := by
  intro F _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro E _ _ _ _ π hsur hcont hopen hfin hz
  have hπ := localCoverProperties (rationalPoint_isLocallyProfinite F G) hsur hcont hopen hfin hz
  have hl (P U : Subgroup (rationalPoints G)) (hp : IsParabolicPair (G := G) P U) :
      HasCanonicalLift π P U := by
    obtain ⟨_, hn, g, hg, hlim, hm⟩ := hp.contraction hG
    refine hasCanonicalLift_of_contracting hπ ?_ hg hlim ?_
    · intro p hmem
      refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨hn p hmem x, fun hx => ?_⟩
      simpa [mul_assoc] using hn _ (P.inv_mem hmem) _ hx
    · intro p hmem
      obtain ⟨x, hx, m, _, hmg, e⟩ := hm p hmem
      exact ⟨x, hx, m, hmg, e⟩
  refine ⟨hπ, fun P U hp => ⟨hl P U hp, hp.lift_unique hG hz⟩, ?_⟩
  intro H s ho hs
  obtain ⟨P, U, Q, W, M, T, C, hp, hq, hP, hQ, _, hf, hc, hC, hprod, hinj, hb⟩ :=
    exists_cartan_basis hG
  obtain ⟨t, ht, _⟩ := (hl P U hp).1
  obtain ⟨r, hr, _⟩ := (hl Q W hq).1
  obtain ⟨B, hB, hBo, hBc, hcomp⟩ :=
    uniform_compatible hπ ho hs hP hQ hf hc ht hr hC hprod hinj hb
  refine ⟨B, hB, hBo, hBc, hcomp, ?_⟩
  intro P' U' hp' t' ht'
  obtain ⟨_, _, g, hg, hlim, _⟩ := hp'.contraction hG
  exact agreement_of_contraction hπ ho hs hB hBo (hcomp B le_rfl) ht' hg hlim

end Langlands.Covering.KaplanSzpruch
