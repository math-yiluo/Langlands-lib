import Langlands.Endoscopy.CoTempered.MixedKeyRows
import Langlands.Endoscopy.CoTempered.MixedScalarCoordinates

/-! # Hatted families have the same total character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open MixedKeyRows
open scoped Classical
universe u t v k i g r o w

namespace HattedTrace

/-- Two matrix representations with the same nonzero Jordan–Hölder multiset have the
same character. -/
theorem trace_eq_of_constituents {G : Type u} [Group G] [TopologicalSpace G] {n n' : ℕ}
    {τ : G →* ComplexGL n} {τ' : G →* ComplexGL n'}
    (h : matrixConstituents τ = matrixConstituents τ') (hne : matrixConstituents τ ≠ 0)
    (x : G) : Matrix.trace (τ x).val = Matrix.trace (τ' x).val := by
  have cont : (matrixObject τ).IsContinuous := by
    by_contra hc
    apply hne
    unfold matrixConstituents
    split
    · exact absurd ‹_› hc
    · rfl
  have cont' : (matrixObject τ').IsContinuous := by
    by_contra hc
    apply hne
    rw [h]
    unfold matrixConstituents
    split
    · exact absurd ‹_› hc
    · rfl
  let A : ContinuousObjects.{u,0} G := ⟨matrixObject τ, cont⟩
  let A' : ContinuousObjects.{u,0} G := ⟨matrixObject τ', cont'⟩
  have he : weilConstituents A = weilConstituents A' := by
    have h' := h
    unfold matrixConstituents at h'
    split at h'
    · exact h'
    · exact absurd cont ‹_›
  have hco : coefficients A = coefficients A' := by
    ext b
    exact (weilConstituents_count A b).symm.trans
      ((congrArg (fun M => ((M.count b : ℕ) : ℤ)) he).trans (weilConstituents_count A' b))
  have hx : A.val.representation.character x = A'.val.representation.character x := by
    rw [← weilExactTrace_coefficients x A, ← weilExactTrace_coefficients x A', hco]
  rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq]
  exact hx

/-- Sums over two index sets with the same multiset of labels agree when members with
equal labels have equal values. -/
theorem sum_eq_of_labels {L : Type*} {m m' : ℕ} (val : Fin m → ℂ) (val' : Fin m' → ℂ)
    (l : Fin m → L) (l' : Fin m' → L)
    (hl : Finset.univ.val.map l = Finset.univ.val.map l')
    (hv : ∀ j j', l j = l' j' → val j = val' j') : ∑ j, val j = ∑ j, val' j := by
  have ex : ∀ j', ∃ j, l j = l' j' := by
    intro j'
    have hmem : l' j' ∈ Finset.univ.val.map l := by
      rw [hl]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j')
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    exact ⟨j, hj⟩
  let gl : L → ℂ := fun a => if h : ∃ j', l' j' = a then val' h.choose else 0
  have hg' : ∀ j', val' j' = gl (l' j') := by
    intro j'
    have h : ∃ j₁, l' j₁ = l' j' := ⟨j', rfl⟩
    obtain ⟨j, hj⟩ := ex j'
    simp only [gl]
    split
    · rename_i h₁
      exact (hv j j' hj).symm.trans (hv j _ (hj.trans h₁.choose_spec.symm))
    · exact absurd h ‹_›
  have hg : ∀ j, val j = gl (l j) := by
    intro j
    have hmem : l j ∈ Finset.univ.val.map l' := by
      rw [← hl]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨j', -, hj'⟩ := Multiset.mem_map.mp hmem
    rw [hv j j' hj'.symm, hg' j', hj']
  calc ∑ j, val j = ∑ j, gl (l j) := Finset.sum_congr rfl fun j _ => hg j
    _ = ((Finset.univ.val.map l).map gl).sum := by rw [Multiset.map_map]; rfl
    _ = ((Finset.univ.val.map l').map gl).sum := by rw [hl]
    _ = ∑ j, gl (l' j) := by rw [Multiset.map_map]; rfl
    _ = ∑ j, val' j := Finset.sum_congr rfl fun j _ => (hg' j).symm

section Members
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The Weil part of an L-representation trivial on `SL₂` is its restriction to `W_E`. -/
theorem wdWeil_of_trivial (ν : WeilNorm (weilSubgroup F E)) {h : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (ht : ∀ y : SL₂, τ.val (1, y) = 1)
    (x : weilSubgroup F E) : wdWeil ν τ x = τ.val (x, 1) := by
  change τ.val (x, ν.diagonal x) = τ.val (x, 1)
  have e : ((x, ν.diagonal x) : weilSubgroup F E × SL₂) = (x, 1) * (1, ν.diagonal x) := by
    simp
  rw [e, map_mul, ht, mul_one]

/-- A member of a hatted family with the label `l`, as in `MixedMarkedSplit.Hatted`:
conjugate to `τ ⊠ S_a ⊠ S_b` for an L-representation `τ` trivial on `SL₂` whose only
Weil constituent is `β l.1`. -/
def Labelled {W : Type w} (ν : WeilNorm (weilSubgroup F E))
    (β : W → IrreducibleBasis.{u,0} (weilSubgroup F E)) {N : ℕ}
    (M : ARep nonarchimedean (weilSubgroup F E) N) (l : W × ℕ+ × ℕ+) : Prop :=
  ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup F E) h),
    (∀ y : SL₂, τ.val (1, y) = 1) ∧ matrixConstituents (wdWeil ν τ) = {β l.1} ∧
      SimConj (fun t => (M.val t).val) (arthurBlock τ l.2.1 l.2.2)

/-- Two members with the same label have the same character. -/
theorem Labelled.trace_eq {W : Type w} {ν : WeilNorm (weilSubgroup F E)}
    {β : W → IrreducibleBasis.{u,0} (weilSubgroup F E)} {N N' : ℕ}
    {M : ARep nonarchimedean (weilSubgroup F E) N} {M' : ARep nonarchimedean (weilSubgroup F E) N'}
    {l : W × ℕ+ × ℕ+} (hM : Labelled ν β M l) (hM' : Labelled ν β M' l)
    (x : weilSubgroup F E) (d e : SL₂) :
    Matrix.trace (M.val ((x, d), e)).val = Matrix.trace (M'.val ((x, d), e)).val := by
  obtain ⟨h, τ, ht, hc, hs⟩ := hM
  obtain ⟨h', τ', ht', hc', hs'⟩ := hM'
  have h1 := trace_eq_of_constituents (hc.trans hc'.symm)
    (by rw [hc]; exact Multiset.singleton_ne_zero _) x
  rw [wdWeil_of_trivial ν τ ht, wdWeil_of_trivial ν τ' ht'] at h1
  rw [show Matrix.trace (M.val ((x, d), e)).val = Matrix.trace (arthurBlock τ l.2.1 l.2.2 ((x, d), e))
      from hs.trace_eq ((x, d), e),
    show Matrix.trace (M'.val ((x, d), e)).val =
      Matrix.trace (arthurBlock τ' l.2.1 l.2.2 ((x, d), e)) from hs'.trace_eq ((x, d), e),
    trace_arthurBlock, trace_arthurBlock, h1]

end Members

end HattedTrace

open HattedTrace

theorem hattedTrace : HattedTraceStatement.{u,t,v,k,i,g,r,o,w} := by
  intro W _ X C V _ _ K B x p T R dual hρ hg n A Y Y' hY hY'
  obtain ⟨-, -, z, hz, hm⟩ := hY
  obtain ⟨-, -, z', hz', hm'⟩ := hY'
  intro x₀ d e
  exact sum_eq_of_labels _ _ z z' (hz.trans hz'.symm) fun j j' hjj =>
    Labelled.trace_eq (hm j) (by rw [hjj]; exact hm' j') x₀ d e

end Langlands.Endoscopy.CoTempered
