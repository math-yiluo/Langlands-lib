import Langlands.Endoscopy.TransferFactor.WeilPointEquivalence
import Langlands.Endoscopy.TransferFactor.WeilPointChoice
import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalenceProof

/-! # Equivalence invariance with transport of rational endoscopic points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

open PointTransport

/-- The quasi-split and inner-form comparisons including the group isomorphism
of Langlands–Shelstad §1.2. -/
theorem pointEquivalence : PointEquivalenceStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ _ _ W _ _ L D E q G H J _ _ _ _ _ _ a₀ _ _ dsc dG dH dJ ℓ m
    pair art jH jJ s₀ sH v x α hx ht hd
  constructor
  · intro h g c b hg hc hb
    obtain ⟨P, β, r, hb', -, he⟩ := pull_choice v ht hd.rational.2.1 hb
    exact (deltaZeroEquivalence F K W L.untwisted 1 D E q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
      v x hx hd h g c _ hg hc hb').trans he
  intro G' _ ψ u u' hψ h h' g g' r s hg hg' hr hs
  -- Keep the relative quotient and the cochain from the evaluation for `E`.
  obtain ⟨c, c', U, l, p, hc, rfl⟩ := hs
  obtain ⟨P, β, t, hb, hQ, -⟩ := pull_choice v ht hd.rational.2.1 hc.choice
  obtain ⟨P', β', t', hb', hQ', -⟩ := pull_choice v ht hd.rational.2.1 hc.choice'
  let b := pull α c P β t
  let b' := pull α c' P' β' t'
  let A := IsDeltaIIIOneRelValue a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
    b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' g g' b.image b'.image b.sT b'.sT
  let B := IsDeltaIIIOneRelValue a₀ dG dJ m c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' g g' c.image c'.image c.sT c'.sT
  -- Only the two endoscopic coordinate conditions in `IsSUElement` need transport.
  have he : A = B := by
    funext w
    apply propext
    constructor <;> rintro ⟨a, κ, ha, ⟨z, z', e, e', d, d', f, f', φ, hz, hz', hd₁, hd₂,
      hf, hf', hφ, hl, hp, hsat⟩, hv⟩
    · obtain ⟨y, j, hy, hj⟩ := (coordinates ht c.inclusionH c.embedding e).mpr ⟨d, f, hd₁, hf⟩
      obtain ⟨y', j', hy', hj'⟩ := (coordinates ht c'.inclusionH c'.embedding e').mpr
        ⟨d', f', hd₂, hf'⟩
      exact ⟨a, κ, ha, ⟨z, z', e, e', y, y', j, j', φ, hz, hz', hy, hy', hj, hj', hφ,
        hl, hp, hsat⟩, hv⟩
    · obtain ⟨y, j, hy, hj⟩ := (coordinates ht c.inclusionH c.embedding e).mp ⟨d, f, hd₁, hf⟩
      obtain ⟨y', j', hy', hj'⟩ := (coordinates ht c'.inclusionH c'.embedding e').mp
        ⟨d', f', hd₂, hf'⟩
      exact ⟨a, κ, ha, ⟨z, z', e, e', y, y', j, j', φ, hz, hz', hy, hy', hj, hj', hφ,
        hl, hp, hsat⟩, hv⟩
  have hval : ∃ w, A w := by
    rw [he]
    exact hc.deltaIIIOne
  -- Equal predicates give the same chosen value, even without a uniqueness argument.
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' g g' b.image b'.image b.sT b'.sT =
      deltaIIIOneRel a₀ dG dJ m c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' g g' c.image c'.image c.sT c'.sT :=
    congrArg value he
  refine innerFormRelativeFactorEquivalenceCharZero F K W L.untwisted 1 D E q G G' H a₀ dsc dG dH
    ℓ pair art jH s₀ sH v x ψ u u' hx hd hψ h h' g g' r _ hg hg' hr ?_
  refine ⟨b, b', U, l, p, ⟨hc.twist, hc.quotient, hb, hb', hval⟩, ?_⟩
  rw [heq, show deltaQuasiSplitPart E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v b = _
    from hQ, show deltaQuasiSplitPart E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v b' = _
    from hQ']

end Langlands.Endoscopy.TransferFactor.Weil
