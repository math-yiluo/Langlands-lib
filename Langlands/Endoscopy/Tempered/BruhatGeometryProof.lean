import Langlands.Endoscopy.Tempered.BruhatGeometryStatement
import Langlands.Topology.RenardOrbitQuotientProof
import Langlands.Representation.Intertwining.InnerLeviBoundaryTransfer

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Whittaker GenericIntertwining MulAction Set
universe g

namespace BruhatCover

private theorem ordering {H X : Type g} [Group H] [TopologicalSpace H] [SigmaCompactSpace H]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [MulAction H X]
    [ContinuousSMul H X] [Finite (orbitRel.Quotient H X)] (w : X) (hw : IsOpen (orbit H w)) :
    ∃ (n : ℕ) (r : Fin (n + 1) → X), r 0 = w ∧
      (∀ x, ∃ i, x ∈ orbit H (r i)) ∧
      (∀ i j, i ≠ j → Disjoint (orbit H (r i)) (orbit H (r j))) ∧
      ∀ i, IsOpen {x | ∃ j ≤ i, x ∈ orbit H (r j)} := by
  let C := (orbit H w)ᶜ
  have hinv : ∀ (a : H) x, x ∈ C → a • x ∈ C := by
    intro a x hx ha
    exact hx (by simpa using mem_orbit_of_mem_orbit a⁻¹ ha)
  obtain ⟨n, r, hr, hcov, hdisj, hopen⟩ :=
    Langlands.Topology.FiniteOrbitProof.exists_ordering_of_closed (H := H) _ C hw.isClosed_compl hinv rfl
  let t : Fin (n + 1) → X := Fin.cons w r
  have hzero : t 0 = w := Fin.cons_zero _ _
  have hsucc (i : Fin n) : t i.succ = r i := Fin.cons_succ _ _ _
  have hnone (i : Fin n) : Disjoint (orbit H w) (orbit H (r i)) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨a, rfl⟩
    exact hinv a _ (hr i) hx
  refine ⟨n, t, hzero, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ orbit H w
    · exact ⟨0, hzero.symm ▸ hx⟩
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i.succ, by rwa [hsucc]⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · simp only [hzero, hsucc]; exact hnone _
    · simp only [hzero, hsucc]; exact (hnone _).symm
    · simp only [hsucc]; exact hdisj (fun e => h (congrArg Fin.succ e))
  · intro k
    have heq : {x | ∃ j ≤ k, x ∈ orbit H (t j)} =
        Cᶜ ∪ {x | ∃ i : Fin n, i.val < k.val ∧ x ∈ orbit H (r i)} := by
      rw [show Cᶜ = orbit H w from compl_compl _]
      ext x
      constructor
      · rintro ⟨j, hj, hx⟩
        cases j using Fin.cases with
        | zero => exact Or.inl (by rwa [hzero] at hx)
        | succ i => exact Or.inr ⟨i, hj, by rwa [hsucc] at hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨0, Fin.zero_le _, by rwa [hzero]⟩
        · exact ⟨i.succ, hi, by rwa [hsucc]⟩
    rw [heq]
    exact hopen k

variable {G : Type g} [Group G] {P U B Z : Subgroup G} {W : Set G}

local instance cellAction (P U : Subgroup G) : MulAction (P × U) G where
  smul a x := a.1.val * x * a.2.val⁻¹
  one_smul x := by
    change (1 : G) * x * (1 : G)⁻¹ = x
    simp
  mul_smul a b x := by
    change (a.1.val * b.1.val) * x * (a.2.val * b.2.val)⁻¹ =
      a.1.val * (b.1.val * x * b.2.val⁻¹) * a.2.val⁻¹
    group

private theorem orbit_cell (P U : Subgroup G) (x : G) :
    orbit (P × U) x = Set.range (cellMap P U x) := by
  ext y
  constructor
  · rintro ⟨⟨p,u⟩, rfl⟩
    exact ⟨(p, u⁻¹), rfl⟩
  · rintro ⟨⟨p,u⟩, rfl⟩
    refine ⟨(p, u⁻¹), ?_⟩
    change p.val * x * (u.val⁻¹)⁻¹ = p.val * x * u.val
    rw [inv_inv]

private theorem in_cell (h : BruhatCover P U B Z W) {n x : G} (hn : n ∈ W)
    (he : DoubleCoset.mk B B n = DoubleCoset.mk B B x) : x ∈ Set.range (cellMap P U n) := by
  obtain ⟨p, hp, b, hb, rfl⟩ := DoubleCoset.eq.mp he
  obtain ⟨z, u, hzu⟩ := h.factors ⟨b, hb⟩
  change b = _ at hzu
  refine ⟨(⟨p * (n * z.val * n⁻¹), P.mul_mem (h.le hp) (h.carries n hn z)⟩, u), ?_⟩
  change p * (n * z.val * n⁻¹) * n * u.val = p * n * b
  rw [hzu]
  group

private theorem finite_cells (h : BruhatCover P U B Z W) : Finite (orbitRel.Quotient (P × U) G) := by
  let T := DoubleCoset.Quotient (B : Set G) B
  have hex : ∀ t : T, ∃ n ∈ W, DoubleCoset.mk B B n = t := by
    intro t
    induction t using Quotient.inductionOn with
    | h x => exact h.cover x
  choose r hr he using hex
  let _ : Finite T := h.finite
  refine Finite.of_surjective (fun t : T => Quotient.mk (orbitRel (P × U) G) (r t)) ?_
  intro t
  induction t using Quotient.inductionOn with
  | h x =>
    refine ⟨DoubleCoset.mk B B x, Eq.symm (Quotient.sound ?_)⟩
    change x ∈ orbit (P × U) (r (DoubleCoset.mk B B x))
    rw [orbit_cell]
    exact h.in_cell (hr _) (he _)

variable [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]

private theorem cells [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    (h : BruhatCover P U B Z W) (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (w : G) (hw : IsOpen (Set.range (cellMap P U w))) : HasBruhatCells P U w := by
  let _ : LocallyCompactSpace P := hp.locallyCompactSpace
  let _ : LocallyCompactSpace U := hu.locallyCompactSpace
  let _ : SigmaCompactSpace P := hp.sigmaCompactSpace
  let _ : SigmaCompactSpace U := hu.sigmaCompactSpace
  let _ := h.finite_cells
  let _ : ContinuousSMul (P × U) G := by
    constructor
    change Continuous (fun t : (P × U) × G => t.1.1.val * t.2 * t.1.2.val⁻¹)
    fun_prop
  rw [← orbit_cell] at hw
  obtain ⟨n, r, h0, hc, hd, ho⟩ := ordering w hw
  refine ⟨n, r, h0, ?_, ?_, ?_, ?_⟩
  · simpa only [orbit_cell] using hc
  · simpa only [orbit_cell] using hd
  · simpa only [orbit_cell] using ho
  intro i
  have hloc := Langlands.Topology.RenardOrbitQuotient.finiteOrbitsLocallyClosed (P × U) G
    Langlands.Topology.isLocallyProfinite_of_mathlib Langlands.Topology.isLocallyProfinite_of_mathlib
    h.finite_cells (r i)
  let _ := hloc.locallyCompactSpace
  let _ : ContinuousSMul (P × U) (orbit (P × U) (r i)) :=
    _root_.Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let y : orbit (P × U) (r i) := ⟨r i, mem_orbit_self _⟩
  let e := (Homeomorph.refl P).prodCongr (Homeomorph.inv U)
  let f := Homeomorph.setCongr (orbit_cell P U (r i))
  have hopen := f.isOpenMap.comp ((isOpenMap_smul_of_sigmaCompact (G := P × U) y).comp e.isOpenMap)
  have heq : Set.rangeFactorization (cellMap P U (r i)) = f ∘ (fun a : P × U => a • y) ∘ e := by
    funext a
    apply Subtype.ext
    change a.1.val * r i * a.2.val = a.1.val * r i * (a.2.val⁻¹)⁻¹
    rw [inv_inv]
  rw [heq]
  exact hopen

omit [T2Space G] in
private theorem half_of_stabilizer (D : Parabolic G) (hp : IsClosed (D.P : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    (x : G) (p : D.P) (u : U) (h : p.val * x = x * u.val) : D.half.toMonoidHom p = 1 := by
  obtain ⟨K, hK, hk⟩ := hl {u} isCompact_singleton
  let c : U →* G := (MulAut.conj x).toMonoidHom.comp U.subtype
  have hc : Continuous c := by
    change Continuous (fun v : U => x * v.val * x⁻¹)
    fun_prop
  let J := (K.map c).comap D.P.subtype
  have hJ : IsCompact (J : Set D.P) := hp.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.image hc)
  apply HaarModulus.closedHalfCharacter_eq_one_of_mem_isCompact D.N D.P D.closed
    D.split.le_normalizer J hJ
  refine ⟨u, hk (Set.mem_singleton _), ?_⟩
  change x * u.val * x⁻¹ = p.val
  rw [← h, mul_inv_cancel_right]

end BruhatCover

open BruhatCover in
theorem bruhatGeometry : BruhatGeometryStatement.{g} := by
  intro G _ _ _ _ _ _ _ D U B Z W w hp hu h hw
  have hc := h.cells hp hu w hw
  refine ⟨hc, ?_⟩
  intro χ V ψ hl hchar hsurj hbad
  refine ⟨w, hc, fun p u e => ⟨half_of_stabilizer D hp hl w p u e, hchar p u e⟩, hsurj, ?_⟩
  intro x hx
  obtain ⟨n, hn, he⟩ := h.cover x
  obtain ⟨⟨a, b⟩, rfl⟩ := h.in_cell hn he
  have hn' : n ∉ Set.range (cellMap D.P U w) := by
    rintro ⟨⟨c,d⟩, rfl⟩
    exact hx ⟨(a * c, d * b), by simp [cellMap, mul_assoc]⟩
  obtain ⟨u, hχ, hN⟩ := hbad n hn hn'
  let p : D.P := ⟨n * u.val * n⁻¹, D.split.unipotent_le hN⟩
  let v := b⁻¹ * u * b
  let t := a * p * a⁻¹
  have ht : t.val * cellMap D.P U n (a,b) = cellMap D.P U n (a,b) * v.val := by
    change a.val * (n * u.val * n⁻¹) * a.val⁻¹ * (a.val * n * b.val) =
      a.val * n * b.val * (b.val⁻¹ * u.val * b.val)
    group
  refine ⟨t, v, ht, half_of_stabilizer D hp hl _ t v ht, ?_, ?_⟩
  · have hq : D.split.projection p = 1 := (D.split.projection_eq_one_iff p).mpr hN
    simp [t, hq]
  · simpa [v, mul_comm, mul_left_comm, mul_assoc] using hχ

end Langlands.Endoscopy.Tempered
