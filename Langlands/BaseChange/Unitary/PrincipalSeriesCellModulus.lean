import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.HarmonicAnalysis.ClosedSubgroupProductModulus
import Langlands.Representation.Aubert.General.GroupTransport

/-!
# The Haar modulus identity of the Bruhat cells

Let `B` be Borel data `(M, U, P)` of a group `G` with opposite unipotent subgroup `Ū`, and let
`x` normalize `M`. Write `I = U ∩ x U x⁻¹` (`BorelData.cellRadical x`). If `U` is the product
`I · (U ∩ x Ū x⁻¹)` for every such `x`, and an automorphism `θ` of `G` exchanges `U` and `Ū`,
inverts `M` and maps `x` into `x M`, then for `l ∈ M`

`δ_B(l) · δ_B(x⁻¹ l x) = δ_I(l)²`,

where `δ_H` is the Haar modulus of conjugation on `H`
(`BorelData.modulus_mul_leviConj_eq_cellModulus_sq`). This is the hypothesis `hmod` of
`BorelData.jacquetStatement_of_bruhat`.
-/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl
open scoped NNReal

universe u

namespace BorelData

section ConjInter

variable {G : Type u} [Group G]

/-- The subgroup `W ∩ x V x⁻¹`. -/
def conjInter (W V : Subgroup G) (x : G) : Subgroup G :=
  W ⊓ V.map (MulAut.conj x).toMonoidHom

theorem mem_conjInter (W V : Subgroup G) (x h : G) :
    h ∈ conjInter W V x ↔ h ∈ W ∧ x⁻¹ * h * x ∈ V := by
  change (h ∈ W ∧ h ∈ V.map (MulAut.conj x).toMonoidHom) ↔ _
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

theorem isClosed_conjInter [TopologicalSpace G] [IsTopologicalGroup G] {W V : Subgroup G}
    (hW : IsClosed (W : Set G)) (hV : IsClosed (V : Set G)) (x : G) :
    IsClosed (conjInter W V x : Set G) := by
  have h : (conjInter W V x : Set G) =
      (W : Set G) ∩ (fun h => x⁻¹ * h * x) ⁻¹' (V : Set G) := by
    ext h
    exact mem_conjInter W V x h
  rw [h]
  exact hW.inter (hV.preimage (by fun_prop))

/-- A subgroup normalizing `W` and `V` normalizes `W ∩ x V x⁻¹` when `x` normalizes it. -/
theorem le_normalizer_conjInter {M W V : Subgroup G}
    (hMW : M ≤ Subgroup.normalizer (W : Set G)) (hMV : M ≤ Subgroup.normalizer (V : Set G))
    {x : G} (hx : x ∈ normalizer M) :
    M ≤ Subgroup.normalizer (conjInter W V x : Set G) := by
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro h
  rw [mem_conjInter, mem_conjInter]
  have hm' : x⁻¹ * m * x ∈ M := by
    have h' := (Subgroup.mem_normalizer_iff.mp (inv_mem hx) m).mp hm
    simpa only [inv_inv] using h'
  have he : x⁻¹ * (m * h * m⁻¹) * x = x⁻¹ * m * x * (x⁻¹ * h * x) * (x⁻¹ * m * x)⁻¹ := by
    group
  rw [he]
  exact and_congr (Subgroup.mem_normalizer_iff.mp (hMW hm) h)
    (Subgroup.mem_normalizer_iff.mp (hMV hm') (x⁻¹ * h * x))

end ConjInter

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] (B : BorelData G)

/-- **The Haar modulus identity of the Bruhat cells.** Suppose that `U` is unimodular, that
`M` normalizes the opposite subgroup `Ū`, that for every `x` normalizing `M` the map
`(a, v) ↦ a v⁻¹` is a homeomorphism `(U ∩ x U x⁻¹) × (U ∩ x Ū x⁻¹) ≃ U`, and that an
automorphism `θ` of `G` exchanges `U` and `Ū`, preserves and inverts `M`, and satisfies
`x⁻¹ θ(x) ∈ M` for `x` normalizing `M`. Then `δ_B(l) δ_B(x⁻¹ l x) = δ_{U ∩ x U x⁻¹}(l)²`. -/
theorem modulus_mul_leviConj_eq_cellModulus_sq
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (hunimod : Aubert.General.IsUnimodularModulus B.borel.U B.borel.closed_U)
    (hdec : ∀ x : normalizer B.borel.M,
      ∃ e : B.cellRadical x × conjInter B.borel.U B.opposite x ≃ₜ B.borel.U,
        ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹)
    (θ : G ≃ₜ* G) (hθU : ∀ g, g ∈ B.opposite ↔ θ g ∈ B.borel.U)
    (hθop : ∀ g, g ∈ B.borel.U ↔ θ g ∈ B.opposite)
    (hθM : ∀ g, g ∈ B.borel.M ↔ θ g ∈ B.borel.M)
    (hθinv : ∀ m ∈ B.borel.M, θ m = m⁻¹)
    (hθx : ∀ x ∈ normalizer B.borel.M, x⁻¹ * θ x ∈ B.borel.M)
    (x : normalizer B.borel.M) (l : B.borel.M) :
    (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj x l) =
      (B.cellModulus x l : ℝ≥0) ^ 2 := by
  have hU := B.borel.closed_U
  have hop := B.closed_opposite
  have hMU := B.borel.normalizes
  -- the subgroups in play
  have hI := B.isClosed_cellRadical (x : G)
  have hI' := B.isClosed_cellRadical ((x⁻¹ : normalizer B.borel.M) : G)
  have hV := isClosed_conjInter hU hop (x : G)
  have hV' := isClosed_conjInter hU hop ((x⁻¹ : normalizer B.borel.M) : G)
  have hV'' := isClosed_conjInter hop hU (x : G)
  have hMI := B.le_normalizer_cellRadical x
  have hMI' := B.le_normalizer_cellRadical x⁻¹
  have hMV := le_normalizer_conjInter hMU hMop x.2
  have hMV' := le_normalizer_conjInter hMU hMop (x⁻¹ : normalizer B.borel.M).2
  have hMV'' := le_normalizer_conjInter hMop hMU x.2
  -- the product decompositions of `U` at `x` and at `x⁻¹`
  obtain ⟨e, he⟩ := hdec x
  obtain ⟨e', he'⟩ := hdec x⁻¹
  have h1 : (B.borel.modulus l : ℝ≥0) =
      HaarModulus.closedRestrictCharacter _ hI _ hMI l *
        HaarModulus.closedRestrictCharacter _ hV _ hMV l :=
    HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition hU hI hV inf_le_left
      inf_le_left hMU hMI hMV hunimod e he l
  have h2 : (B.borel.modulus (B.leviConj x l) : ℝ≥0) =
      HaarModulus.closedRestrictCharacter _ hI' _ hMI' (B.leviConj x l) *
        HaarModulus.closedRestrictCharacter _ hV' _ hMV' (B.leviConj x l) :=
    HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition hU hI' hV' inf_le_left
      inf_le_left hMU hMI' hMV' hunimod e' he' (B.leviConj x l)
  -- conjugation by `x` carries `U ∩ x⁻¹ U x` to `U ∩ x U x⁻¹` and `U ∩ x⁻¹ Ū x` to `Ū ∩ x U x⁻¹`
  have hMM : ∀ y : G, y ∈ B.borel.M ↔ (x : G)⁻¹ * y * x ∈ B.borel.M := by
    intro y
    have h := Subgroup.mem_normalizer_iff.mp (inv_mem x.2) y
    simpa only [inv_inv] using h
  have hII' : ∀ y : G, y ∈ B.cellRadical (x : G) ↔
      (x : G)⁻¹ * y * x ∈ B.cellRadical ((x⁻¹ : normalizer B.borel.M) : G) := by
    intro y
    rw [B.mem_cellRadical, B.mem_cellRadical, Subgroup.coe_inv, inv_inv,
      show (x : G) * ((x : G)⁻¹ * y * x) * (x : G)⁻¹ = y by group]
    exact and_comm
  have hV''V' : ∀ y : G, y ∈ conjInter B.opposite B.borel.U (x : G) ↔
      (x : G)⁻¹ * y * x ∈ conjInter B.borel.U B.opposite ((x⁻¹ : normalizer B.borel.M) : G) := by
    intro y
    rw [mem_conjInter, mem_conjInter, Subgroup.coe_inv, inv_inv,
      show (x : G) * ((x : G)⁻¹ * y * x) * (x : G)⁻¹ = y by group]
    exact and_comm
  have hc : Aubert.General.conjugationEquiv (x : G) hMM l = B.leviConj x l := Subtype.ext rfl
  have h3 := Aubert.General.closedRestrictCharacter_conj (x : G) hII' hMM hI' hI hMI' hMI l
  have h4 := Aubert.General.closedRestrictCharacter_conj (x : G) hV''V' hMM hV' hV'' hMV' hMV'' l
  rw [hc] at h3 h4
  -- `θ` carries `U ∩ x Ū x⁻¹` to `Ū ∩ x U x⁻¹` and inverts `M`
  have hVV'' : ∀ y : G, y ∈ conjInter B.borel.U B.opposite (x : G) ↔
      θ y ∈ conjInter B.opposite B.borel.U (x : G) := by
    intro y
    rw [mem_conjInter, mem_conjInter]
    refine and_congr (hθop y) ?_
    have hm := hθx x x.2
    have hθxe : θ x = x * ((x : G)⁻¹ * θ x) := by group
    rw [hθU, map_mul, map_mul, map_inv, hθxe]
    rw [Subgroup.mem_normalizer_iff.mp (hMU (inv_mem hm)) ((x : G)⁻¹ * θ y * x)]
    rw [show ((x : G)⁻¹ * θ x)⁻¹ * ((x : G)⁻¹ * θ y * x) * ((x : G)⁻¹ * θ x)⁻¹⁻¹ =
      ((x : G) * ((x : G)⁻¹ * θ x))⁻¹ * θ y * ((x : G) * ((x : G)⁻¹ * θ x)) by group]
  have hs : Aubert.General.GroupTransport.subgroupEquiv θ hθM l = l⁻¹ :=
    Subtype.ext (hθinv l l.2)
  have h5 := Aubert.General.GroupTransport.closedRestrictCharacter_transport θ hVV'' hθM
    hV'' hV hMV'' hMV l
  rw [hs, map_inv] at h5
  -- combine
  have hcell : (B.cellModulus x l : ℝ≥0) = HaarModulus.closedRestrictCharacter _ hI _ hMI l :=
    rfl
  rw [h1, h2, hcell, ← h3, ← h4, h5]
  have hinv := Units.inv_mul (HaarModulus.closedRestrictCharacter _ hV'' _ hMV'' l)
  calc _ = (HaarModulus.closedRestrictCharacter _ hI _ hMI l : ℝ≥0) *
        HaarModulus.closedRestrictCharacter _ hI _ hMI l *
        (((HaarModulus.closedRestrictCharacter _ hV'' _ hMV'' l)⁻¹ : ℝ≥0ˣ) *
          (HaarModulus.closedRestrictCharacter _ hV'' _ hMV'' l : ℝ≥0)) := by ring
    _ = _ := by rw [hinv, mul_one, sq]

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
