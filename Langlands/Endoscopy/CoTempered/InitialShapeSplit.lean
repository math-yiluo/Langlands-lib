import Langlands.Endoscopy.CoTempered.BlockSplit
import Langlands.Endoscopy.CoTempered.InitialFamilyPresents
import Langlands.Endoscopy.CoTempered.JacquetBlocks
import Langlands.Endoscopy.CoTempered.StarPacketB

/-! # Splitting block presentations of L-parameters -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u w g r i o
variable {W : Type w} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- **Splitting a shape.** A parameter whose shape is a sum of two multisets is the block sum
of two parameters having the two multisets as shapes, on the same base. -/
theorem InitialFamilyShape.split {M : ℕ} {m : W → ℕ}
    {χ : LRep nonarchimedean (weilSubgroup F E) M}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)} {Δ₁ Δ₂ : Multiset (W × ℤ × ℕ)}
    (h : InitialFamilyShape F E χ ρ (Δ₁ + Δ₂)) :
    ∃ (M₁ M₂ : ℕ) (χ₁ : LRep nonarchimedean (weilSubgroup F E) M₁)
      (χ₂ : LRep nonarchimedean (weilSubgroup F E) M₂), IsBlockSum χ χ₁ χ₂ ∧
      InitialFamilyShape F E χ₁ ρ Δ₁ ∧ InitialFamilyShape F E χ₂ ρ Δ₂ := by
  classical
  obtain ⟨N, hN, hP⟩ := h.exists_presents
  replace hN := hN.symm
  let π : W × ℤ × ℕ → W × ℤ × ℕ+ := fun l => (l.1, l.2.1, l.2.2.toPNat')
  have hπ : ∀ l ∈ Δ₁ + Δ₂, initialLabel (π l) = l := by
    intro l hl
    rw [← hN] at hl
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hl
    simp [π, initialLabel]
  have h₁ : (Δ₁.map π).map initialLabel = Δ₁ := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Δ₁]
    exact Multiset.map_congr rfl fun l hl => hπ l (Multiset.mem_add.2 (Or.inl hl))
  have h₂ : (Δ₂.map π).map initialLabel = Δ₂ := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Δ₂]
    exact Multiset.map_congr rfl fun l hl => hπ l (Multiset.mem_add.2 (Or.inr hl))
  have hsum : N = Δ₁.map π + Δ₂.map π :=
    Multiset.map_injective initialLabel_injective (by rw [Multiset.map_add, h₁, h₂, hN])
  rw [hsum] at hP
  obtain ⟨M₁, M₂, χ₁, χ₂, hs, hP₁, hP₂⟩ := Presents.exists_isBlockSum (φ := χ) hP
  exact ⟨M₁, M₂, χ₁, χ₂, hs, h₁ ▸ (initialFamilyShape_iff_presents χ₁ ρ _).2 hP₁,
    h₂ ▸ (initialFamilyShape_iff_presents χ₂ ρ _).2 hP₂⟩

/-- **Uniqueness of a shape.** Two parameters with the same shape, on bases that are
conjugate at every label that occurs, are simultaneously conjugate. -/
theorem InitialFamilyShape.simConj {M M' : ℕ} {m m' : W → ℕ}
    {χ : LRep nonarchimedean (weilSubgroup F E) M} {χ' : LRep nonarchimedean (weilSubgroup F E) M'}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m' b)} {Δ : Multiset (W × ℤ × ℕ)}
    (h : InitialFamilyShape F E χ ρ Δ) (h' : InitialFamilyShape F E χ' ρ' Δ)
    (hρ : ∀ l ∈ Δ, SimConj (weilValues (ρ l.1)) (weilValues (ρ' l.1))) :
    SimConj (fun t => (χ.val t : Matrix (Fin M) (Fin M) ℂ))
      (fun t => (χ'.val t : Matrix (Fin M') (Fin M') ℂ)) := by
  classical
  obtain ⟨N, hN, hP⟩ := h.exists_presents
  obtain ⟨N', hN', hP'⟩ := h'.exists_presents
  replace hN := hN.symm
  replace hN' := hN'.symm
  have hNN : N' = N := Multiset.map_injective initialLabel_injective (hN'.trans hN.symm)
  subst hNN
  have hmem : ∀ l ∈ N', initialLabel l ∈ Δ := fun l hl => hN ▸ Multiset.mem_map_of_mem _ hl
  have hQ := Presents.map_of_mem (B' := shapeBlock F E ρ') id id
    (fun l hl => blockEntry_simConj (hρ (initialLabel l) (hmem l hl)) l.2.1 l.2.2)
    (by rwa [Multiset.map_id])
  rw [Multiset.map_id] at hQ
  exact hQ.unique hP'

/-! ### The strings of the blocks of a multiset -/

theorem initialStrings_add (φ ψ : Multiset (W × ℕ)) :
    initialStrings (φ + ψ) = initialStrings φ + initialStrings ψ :=
  Multiset.add_bind _ _ _

theorem mem_initialStrings {φ : Multiset (W × ℕ)} {z : W × ℤ × ℕ} (h : z ∈ initialStrings φ) :
    ∃ a, (z.1, a) ∈ φ := by
  obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨y.2, hy⟩

/-- Lowering `S_(d+2)` to `S_d` removes the two end weights `±(d+1)`. -/
theorem initialStrings_lower (l : W) (d : ℕ) :
    initialStrings {(l, d + 2)} =
      (l, (d : ℤ) + 1, 1) ::ₘ (l, -((d : ℤ) + 1), 1) ::ₘ initialStrings {(l, d)} := by
  simp only [initialStrings, Multiset.singleton_bind, Fin.univ_val_map, Multiset.cons_coe,
    Multiset.coe_eq_coe]
  rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append]
  have hL : (List.ofFn fun i : Fin d =>
      (l, ((d + 2 : ℕ) : ℤ) - 1 - 2 * ((i.castSucc.succ : Fin (d + 1 + 1)) : ℕ), 1)) =
      List.ofFn fun i : Fin d => (l, (d : ℤ) - 1 - 2 * (i : ℕ), 1) := by
    congr 1
    funext i
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring_nf
  have h0 : (l, ((d + 2 : ℕ) : ℤ) - 1 - 2 * ((0 : Fin (d + 1 + 1)) : ℕ), 1) =
      (l, (d : ℤ) + 1, 1) := by
    simp only [Fin.val_zero]
    push_cast
    ring_nf
  have h1 : (l, ((d + 2 : ℕ) : ℤ) - 1 - 2 * (((Fin.last d).succ : Fin (d + 1 + 1)) : ℕ), 1) =
      (l, -((d : ℤ) + 1), 1) := by
    simp only [Fin.val_succ, Fin.val_last]
    push_cast
    ring_nf
  rw [hL, h0, h1]
  exact (List.perm_append_singleton _ _).cons _

theorem initialStrings_replicate_lower (l : W) (d k : ℕ) :
    initialStrings (Multiset.replicate k (l, d + 2)) =
      initialStrings (Multiset.replicate k (l, d)) +
        (Multiset.replicate k (l, (d : ℤ) + 1, 1) +
          Multiset.replicate k (l, -((d : ℤ) + 1), 1)) := by
  induction k with
  | zero => simp [initialStrings]
  | succ k ih =>
    simp only [Multiset.replicate_succ, ← Multiset.singleton_add, initialStrings_add, ih,
      initialStrings_lower]
    abel

theorem initialStrings_added (l : W) (d k : ℕ) :
    initialStrings (JacquetBlocks.added l (d + 2) k) =
      initialStrings (Multiset.replicate k (l, d)) := by
  unfold JacquetBlocks.added
  split_ifs with h
  · rfl
  · obtain rfl : d = 0 := by omega
    induction k with
    | zero => simp [initialStrings]
    | succ k ih =>
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, initialStrings_add, ← ih]
      simp [initialStrings]

/-! ### The parameter decompositions of the inductive case (b) -/

/-- **The four block sums of §7.5.** Let `χ` have shape `initialStrings φ₀` on the base `ρ`,
and `χ'` have shape `initialStrings` of the residual multiset `residualB φ₀ l d μ` on the
base `ρ'`, the two bases being conjugate at the labels of the residual multiset. Suppose
that `φπ` is the block sum of `φπ'` and every parameter of shape
`(μ - 1) · {(l, d - 1, 1), (l, 1 - d, 1)}` on `ρ`. Then there are `K`, `Pup`, `Plow`, `Q`
with `χ = K ⊕ Pup`, `χ' = K ⊕ Plow`, `Pup = Plow ⊕ Q` and `φπ = φπ' ⊕ Q`. -/
theorem exists_changeB_splits [DecidableEq W] {M M' n n' : ℕ} {m m' : W → ℕ}
    {χ : LRep nonarchimedean (weilSubgroup F E) M} {χ' : LRep nonarchimedean (weilSubgroup F E) M'}
    {φπ : LRep nonarchimedean (weilSubgroup F E) n}
    {φπ' : LRep nonarchimedean (weilSubgroup F E) n'}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m' b)}
    {φ₀ : Multiset (W × ℕ)} {l : W} {d μ : ℕ} (hd : 2 ≤ d) (hμ : μ - 1 ≤ φ₀.count (l, d))
    (hχ : InitialFamilyShape F E χ ρ (initialStrings φ₀))
    (hχ' : InitialFamilyShape F E χ' ρ' (initialStrings (JacquetBlocks.residualB φ₀ l d μ)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB φ₀ l d μ,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)))
    (hL : ∀ {kQ : ℕ} (Q : LRep nonarchimedean (weilSubgroup F E) kQ),
      InitialFamilyShape F E Q ρ (Multiset.replicate (μ - 1) (l, (d : ℤ) - 1, 1) +
        Multiset.replicate (μ - 1) (l, 1 - (d : ℤ), 1)) → IsBlockSum φπ φπ' Q) :
    ∃ (kK kP kM kQ : ℕ) (K : LRep nonarchimedean (weilSubgroup F E) kK)
      (Pup : LRep nonarchimedean (weilSubgroup F E) kP)
      (Plow : LRep nonarchimedean (weilSubgroup F E) kM)
      (Q : LRep nonarchimedean (weilSubgroup F E) kQ),
      IsBlockSum χ K Pup ∧ IsBlockSum χ' K Plow ∧ IsBlockSum Pup Plow Q ∧
        IsBlockSum φπ φπ' Q := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  set R := φ₀ - Multiset.replicate (μ - 1) (l, d + 2) with hR
  have hle : Multiset.replicate (μ - 1) (l, d + 2) ≤ φ₀ :=
    Multiset.le_count_iff_replicate_le.1 hμ
  have hφ₀ : φ₀ = R + Multiset.replicate (μ - 1) (l, d + 2) := (tsub_add_cancel_of_le hle).symm
  have hres : JacquetBlocks.residualB φ₀ l (d + 2) μ = R + JacquetBlocks.added l (d + 2) (μ - 1) :=
    rfl
  have hρ' : ∀ z ∈ initialStrings R + initialStrings (JacquetBlocks.added l (d + 2) (μ - 1)),
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)) := by
    intro z hz
    rw [← initialStrings_add, ← hres] at hz
    obtain ⟨a, ha⟩ := mem_initialStrings hz
    exact hρ (z.1, a) ha
  rw [hφ₀, initialStrings_add, initialStrings_replicate_lower, ← initialStrings_added] at hχ
  obtain ⟨kK, kP, K, Pup, hsplit, hK, hPup⟩ := hχ.split
  obtain ⟨kM, kQ, Plow, Q, hsplitP, hPlow, hQ⟩ := hPup.split
  rw [hres, initialStrings_add] at hχ'
  obtain ⟨kK', kM', K', Plow', hsplit', hK', hPlow'⟩ := hχ'.split
  refine ⟨kK, kP, kM, kQ, K, Pup, Plow, Q, hsplit, hsplit'.congr ?_ ?_, hsplitP, hL Q ?_⟩
  · exact (hK.simConj hK' fun z hz => hρ' z (Multiset.mem_add.2 (Or.inl hz))).symm
  · exact (hPlow.simConj hPlow' fun z hz => hρ' z (Multiset.mem_add.2 (Or.inr hz))).symm
  · convert hQ using 3 <;> push_cast <;> ring_nf

/-- **The parameter change of §7.5 from shapes.** If `Y` differs from `X` only in `ψ₀` and
`φ_{π₀}`, replaced by `ψ₀'` and `φπ₀'`, and the hypotheses of `exists_changeB_splits` hold for
`χ = φ_{ψ₀}` and `χ' = φ_{ψ₀'}`, then the splittings `StarChangeB X Y` exist. -/
theorem StarChangeB.nonempty_of_shapes [DecidableEq W] {X Y : StarData.{u,g,r,i,o}} {n' : ℕ}
    (ψ₀' : ARep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (φπ₀' : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (hY : Y.factors = { X.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }) {m m' : W → ℕ}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m' b)}
    {φ₀ : Multiset (W × ℕ)} {l : W} {d μ : ℕ} (hd : 2 ≤ d) (hμ : μ - 1 ≤ φ₀.count (l, d))
    (hχ : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep X.factors.ψ₀) ρ
      (initialStrings φ₀))
    (hχ' : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep ψ₀') ρ'
      (initialStrings (JacquetBlocks.residualB φ₀ l d μ)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB φ₀ l d μ,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)))
    (hL : ∀ {kQ : ℕ} (Q : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kQ),
      InitialFamilyShape X.factors.F X.factors.E Q ρ
        (Multiset.replicate (μ - 1) (l, (d : ℤ) - 1, 1) +
          Multiset.replicate (μ - 1) (l, 1 - (d : ℤ), 1)) →
        IsBlockSum X.factors.φπ₀ φπ₀' Q) :
    Nonempty (StarChangeB X Y) := by
  obtain ⟨kK, kP, kM, kQ, K, Pup, Plow, Q, h₁, h₂, h₃, h₄⟩ :=
    exists_changeB_splits hd hμ hχ hχ' hρ hL
  exact ⟨⟨n', ψ₀', φπ₀', hY, kK, kP, kM, kQ, K, Pup, Plow, Q, h₁, h₂, h₃, h₄⟩⟩

/-- **A choice of the parameter change of §7.5 from shapes.** Under the hypotheses of
`StarChangeB.nonempty_of_shapes`, a term of `StarChangeB X Y`, the splittings
`φ_{ψ₀} = K ⊕ Pup`, `φ_{ψ₀'} = K ⊕ Plow`, `Pup = Plow ⊕ Q` and `φ_{π₀} = φ_{π₀'} ⊕ Q`, chosen
by `Classical.choice`. This is the form required by the field `StarLiftB.change`. -/
noncomputable def StarChangeB.ofShapes [DecidableEq W] {X Y : StarData.{u,g,r,i,o}} {n' : ℕ}
    (ψ₀' : ARep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (φπ₀' : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n')
    (hY : Y.factors = { X.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }) {m m' : W → ℕ}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m b)}
    {ρ' : ∀ b, LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) (m' b)}
    {φ₀ : Multiset (W × ℕ)} {l : W} {d μ : ℕ} (hd : 2 ≤ d) (hμ : μ - 1 ≤ φ₀.count (l, d))
    (hχ : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep X.factors.ψ₀) ρ
      (initialStrings φ₀))
    (hχ' : InitialFamilyShape X.factors.F X.factors.E (associatedArtinRep ψ₀') ρ'
      (initialStrings (JacquetBlocks.residualB φ₀ l d μ)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB φ₀ l d μ,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1)))
    (hL : ∀ {kQ : ℕ} (Q : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kQ),
      InitialFamilyShape X.factors.F X.factors.E Q ρ
        (Multiset.replicate (μ - 1) (l, (d : ℤ) - 1, 1) +
          Multiset.replicate (μ - 1) (l, 1 - (d : ℤ), 1)) →
        IsBlockSum X.factors.φπ₀ φπ₀' Q) :
    StarChangeB X Y :=
  Classical.choice (StarChangeB.nonempty_of_shapes ψ₀' φπ₀' hY hd hμ hχ hχ' hρ hL)

end Langlands.Endoscopy.CoTempered
