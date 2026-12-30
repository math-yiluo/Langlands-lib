import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalence
import Langlands.Endoscopy.TransferFactor.WeilInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.WeilDatumEquivalenceProof

/-! # Transport along an equivalence in the relative invariant -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

open Langlands.Endoscopy.TransferFactor.Weil.Inner EquivalenceTransport

/-- Equivalence invariance of the relative factor of an inner form, in the
matrix presentation of Langlands–Shelstad §4.4. -/
theorem innerFormRelativeFactorEquivalenceCharZero :
    InnerFormRelativeFactorEquivalenceCharZeroStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ _ _ W _ _ L aL D D' q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v x ψ u u' hx hd _ γH γH' γG γG' r r' hreg hreg' hr hr'
  -- The relative cocycle for D' supplies both conjugators needed for strong regularity.
  obtain ⟨c, c', U, l, p, hc, rfl⟩ := hr'
  obtain ⟨_, _, ⟨_, _, ⟨h, h', _, _, hh, hh', -⟩, -⟩, -⟩ := hc.deltaIIIOne.choose_spec
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have ht' := centralizerLeTorus_of_inner hd.reductive (sc a₀ c') ψ hreg' c'.image h' hh'
  obtain ⟨t, hb, hs, hQ, -⟩ := pull_choice v hx hd (isStronglyRegularPoint_imageInG a₀ c ht)
    hc.choice
  obtain ⟨t', hb', hs', hQ', -⟩ := pull_choice v hx hd (isStronglyRegularPoint_imageInG a₀ c' ht')
    hc.choice'
  let b := pull x c t
  let b' := pull x c' t'
  have hleft (ν : (sc a₀ c).scLattice K) :
      b.sT (ofAdd ((sc a₀ c).corootMap K ν)) = c.sT (ofAdd ((sc a₀ c).corootMap K ν)) :=
    DFunLike.congr_fun hs (ofAdd ν)
  have hright (ν : (sc a₀ c').scLattice K) :
      b'.sT (ofAdd ((sc a₀ c').corootMap K ν)) = c'.sT (ofAdd ((sc a₀ c').corootMap K ν)) :=
    DFunLike.congr_fun hs' (ofAdd ν)
  -- In IsSUElement only the two restriction equations involve the dual torus elements.
  -- The same lattice map φ and the same saturation condition work in both directions.
  let P := IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' γG γG' c.image c'.image
  have he : P b.sT b'.sT = P c.sT c'.sT := by
    funext w
    apply propext
    constructor <;>
      rintro ⟨a, κ, ha, ⟨g, g', e, e', d, d', f, f', φ, hg, hg', hd₁, hd₂, hf, hf', hφ,
        hl, hp, hsat⟩, hv⟩ <;>
      refine ⟨a, κ, ha, ⟨g, g', e, e', d, d', f, f', φ, hg, hg', hd₁, hd₂, hf, hf', hφ,
        ?_, ?_, hsat⟩, hv⟩
    · exact fun ν => (hl ν).trans (hleft ν)
    · exact fun ν => (hp ν).trans (hright ν)
    · exact fun ν => (hl ν).trans (hleft ν).symm
    · exact fun ν => (hp ν).trans (hright ν).symm
  have hval : ∃ w, P b.sT b'.sT w := by
    rw [he]
    exact hc.deltaIIIOne
  -- Equality of predicates lets us transport the choice made by deltaIIIOneRel.
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' γG γG' b.image b'.image b.sT b'.sT =
      deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' γG γG' c.image c'.image c.sT c'.sT :=
    congrArg value he
  -- We can now exhibit r' for D, still with the cochain and quotient from D'.
  refine independence (u' := u') v hd hreg hreg' hr ?_
  refine ⟨b, b', U, l, p, ⟨hc.twist, hc.quotient, hb, hb', hval⟩, ?_⟩
  rw [hQ, hQ', heq]

end Langlands.Endoscopy.TransferFactor.Weil
