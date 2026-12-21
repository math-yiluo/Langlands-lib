import Langlands.Endoscopy.CoTempered.InitialShapeSplit
import Langlands.Endoscopy.CoTempered.JacquetSegments

/-! # The parameter change of §7.5 from the blocks of the short segments -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u w g r i o
variable {W : Type w}

/-- **The blocks of `μ - 1` short segments.** For `1 < μ`, the ordinary blocks
`JacquetSegments.pairs l d (μ - 1) 0` of `μ - 1` segments of length one starting at
`(d - 1)/2`, with their reflections, are `μ - 1` copies each of `(l, d - 1, 1)` and
`(l, 1 - d, 1)` (doubled centers, Deligne length one). -/
theorem JacquetSegments.pairs_zero_eq_replicate (l : W) (d μ : ℕ) (hμ : 1 < μ) :
    JacquetSegments.pairs l d (μ - 1) 0 =
      Multiset.replicate (μ - 1) (l, (d : ℤ) - 1, 1) +
        Multiset.replicate (μ - 1) (l, 1 - (d : ℤ), 1) := by
  rw [JacquetSegments.pairs_zero l d (μ - 1) (by omega), JacquetGamma.twists, nsmul_add,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton, neg_sub]

/-- **The block sum with `Q` from one presentation.** If `φπ = φπ' ⊕ Q` for one parameter `Q`
of shape `JacquetSegments.pairs l d (μ - 1) 0` on the base `ρ`, then `φπ = φπ' ⊕ Q'` for every
parameter `Q'` of shape `(μ - 1) · {(l, d - 1, 1), (l, 1 - d, 1)}` on `ρ`: the two shapes agree
(`JacquetSegments.pairs_zero_eq_replicate`), so `Q` and `Q'` are simultaneously conjugate
(`InitialFamilyShape.simConj`). -/
theorem isBlockSum_of_pairShape {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n n' : ℕ} {m : W → ℕ} {φπ : LRep nonarchimedean (weilSubgroup F E) n}
    {φπ' : LRep nonarchimedean (weilSubgroup F E) n'}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)} {l : W} {d μ : ℕ} (hμ : 1 < μ)
    (hQ : ∃ (kQ : ℕ) (Q : LRep nonarchimedean (weilSubgroup F E) kQ),
      IsBlockSum φπ φπ' Q ∧ InitialFamilyShape F E Q ρ (JacquetSegments.pairs l d (μ - 1) 0))
    {kQ' : ℕ} (Q' : LRep nonarchimedean (weilSubgroup F E) kQ')
    (hQ' : InitialFamilyShape F E Q' ρ (Multiset.replicate (μ - 1) (l, (d : ℤ) - 1, 1) +
      Multiset.replicate (μ - 1) (l, 1 - (d : ℤ), 1))) :
    IsBlockSum φπ φπ' Q' := by
  obtain ⟨kQ, Q, hs, hsh⟩ := hQ
  rw [JacquetSegments.pairs_zero_eq_replicate l d μ hμ] at hsh
  exact hs.congr (SimConj.refl _) (hsh.simConj hQ' fun _ _ => SimConj.refl _)

/-- **The parameter change of §7.5 from the segment blocks.** The hypotheses of
`StarChangeB.nonempty_of_shapes`, with its hypothesis on all parameters of shape
`(μ - 1) · {(l, d - 1, 1), (l, 1 - d, 1)}` replaced by one parameter `Q` of shape
`JacquetSegments.pairs l d (μ - 1) 0` on `ρ` with `φ_{π₀} = φπ₀' ⊕ Q`, and `1 < μ`, give the
splittings `StarChangeB X Y`. -/
theorem StarChangeB.nonempty_of_pairShape [DecidableEq W] {X Y : StarData.{u,g,r,i,o}}
    {n' : ℕ} (ψ₀' : ARep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (φπ₀' : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (hY : Y.factors = { X.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }) {m m' : W → ℕ}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m' b)}
    {φ₀ : Multiset (W × ℕ)} {l : W} {d μ : ℕ} (hd : 2 ≤ d) (hμ : μ - 1 ≤ φ₀.count (l, d))
    (hμ₁ : 1 < μ)
    (hχ : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep X.factors.ψ₀) ρ
      (initialStrings φ₀))
    (hχ' : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep ψ₀') ρ'
      (initialStrings (JacquetBlocks.residualB φ₀ l d μ)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB φ₀ l d μ,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)))
    (hQ : ∃ (kQ : ℕ) (Q : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kQ),
      IsBlockSum X.factors.φπ₀ φπ₀' Q ∧
        InitialFamilyShape X.factors.F X.factors.E Q ρ (JacquetSegments.pairs l d (μ - 1) 0)) :
    Nonempty (StarChangeB X Y) :=
  StarChangeB.nonempty_of_shapes ψ₀' φπ₀' hY hd hμ hχ hχ' hρ
    (fun Q h => isBlockSum_of_pairShape hμ₁ hQ Q h)

/-- **A choice of the parameter change of §7.5 from the segment blocks.** Under the hypotheses
of `StarChangeB.nonempty_of_pairShape`, a term of `StarChangeB X Y` (the splittings
`φ_{ψ₀} = K ⊕ Pup`, `φ_{ψ₀'} = K ⊕ Plow`, `Pup = Plow ⊕ Q` and `φ_{π₀} = φ_{π₀'} ⊕ Q`), chosen
by `Classical.choice`; the form required by the field `StarLiftB.change`. -/
noncomputable def StarChangeB.ofPairShape [DecidableEq W] {X Y : StarData.{u,g,r,i,o}}
    {n' : ℕ} (ψ₀' : ARep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (φπ₀' : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (hY : Y.factors = { X.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }) {m m' : W → ℕ}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m' b)}
    {φ₀ : Multiset (W × ℕ)} {l : W} {d μ : ℕ} (hd : 2 ≤ d) (hμ : μ - 1 ≤ φ₀.count (l, d))
    (hμ₁ : 1 < μ)
    (hχ : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep X.factors.ψ₀) ρ
      (initialStrings φ₀))
    (hχ' : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep ψ₀') ρ'
      (initialStrings (JacquetBlocks.residualB φ₀ l d μ)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB φ₀ l d μ,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)))
    (hQ : ∃ (kQ : ℕ) (Q : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kQ),
      IsBlockSum X.factors.φπ₀ φπ₀' Q ∧
        InitialFamilyShape X.factors.F X.factors.E Q ρ (JacquetSegments.pairs l d (μ - 1) 0)) :
    StarChangeB X Y :=
  Classical.choice (StarChangeB.nonempty_of_pairShape ψ₀' φπ₀' hY hd hμ hμ₁ hχ hχ' hρ hQ)

end Langlands.Endoscopy.CoTempered
