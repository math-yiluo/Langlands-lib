import Langlands.Endoscopy.Weighted.FaceHitTrace
import Langlands.Endoscopy.Weighted.InducedCellLabels

/-! # Removing the partition by invariant from a finite Fourier coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily
open scoped Classical
universe u v w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000

namespace HeightBlock.ChamberCells
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a} (A : B.ChamberCells R)
  {S : Type*} [AddCommGroup S] {χ : AddChar S ℂ} {d : ℝ}
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ)) [DiscreteTopology Γ]
  (b : ℂ) (q r : ℕ) (ξ : ↥(a ⊓ Lᗮ))

/-- All hits before sorting into fibres by their class. -/
abbrev AllHits := Σ i : B.C, Σ j : A.I i, A.Hits L Q Γ ξ i j

/-- The sum of the measured cell masses, one term for each lattice hit. -/
def hitTotal : ℂ :=
  ∑ p : A.AllHits L Q Γ ξ, b * (q : ℂ) ^ r * A.mass p.1 p.2.1

variable {A} (D : A.ClassLabels χ d)

/-- Each hit has a unique twist, the negative of its invariant. -/
def ClassLabels.hitsEquiv : (Σ l : S, A.Index L Q Γ D.inv ξ l) ≃ A.AllHits L Q Γ ξ where
  toFun p := ⟨p.2.1.val, p.2.2⟩
  invFun p := ⟨-D.inv p.1, ⟨p.1, (neg_neg _).symm⟩, p.2⟩
  left_inv := by
    rintro ⟨l, ⟨i, hi⟩, j⟩
    have h : l = -D.inv i := by rw [hi, neg_neg]
    subst l
    rfl
  right_inv _ := rfl

theorem ClassLabels.hitTrace_total [Fintype S] :
    D.hitTrace L Q Γ b q r ξ χ = A.hitTotal L Q Γ b q r ξ / Nat.card S := by
  unfold hitTrace hitMass hitTotal
  congr 1
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_equiv (D.hitsEquiv L Q Γ ξ) _ _ ?_
  rintro ⟨l, ⟨i, hi⟩, j, t⟩
  change χ (-l) * (b * (q : ℂ) ^ r * d * Nat.card (D.labels.X i j)) =
    b * (q : ℂ) ^ r * A.mass i j
  rw [D.labels.mass, D.factor, D.eval, hi]
  ring

end HeightBlock.ChamberCells

namespace InvariantCut
open MeasureTheory Nonstandard InvariantFrame
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {B : LeviBlock.{w,x,y} T} (A : B.Cells) (he : InvariantFrame σ e) (N : h.Interval)
  (Q : Finset (ambient e σ)) (c : ℂ) (q r : ℕ) (η : ambient e σ)

/-- The total at a projected ambient parameter with the face lattice covolume inserted. -/
def faceTotal : ℂ :=
  letI : DiscreteTopology (faceLattice e N).toAddSubgroup :=
    (faceVector_hasLatticeBasis he N.contains).discrete
  A.hitTotal ((h.fixedSpaces e).flat N) Q (faceLattice e N).toAddSubgroup
    (c * ZLattice.covolume (faceLattice e N) volume) q r
    (((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ).orthogonalProjectionOnto η)

variable {A} {S : Type*} [AddCommGroup S] [Finite S] {χ : AddChar S ℂ} {d : ℝ}

theorem faceHitTrace_total (Y : A.ClassLabels χ d) :
    faceHitTrace Y he N Q c q r η χ = faceTotal A he N Q c q r η / Nat.card S := by
  let := Fintype.ofFinite S
  let : DiscreteTopology (faceLattice e N).toAddSubgroup :=
    (faceVector_hasLatticeBasis he N.contains).discrete
  exact Y.hitTrace_total _ _ _ _ _ _ _

theorem unitFaceTrace_total (Y : A.UnitLabels d) (i : B.block.C → S) :
    faceHitTrace (Y.withInvariant i) he N Q c q r η 0 =
      faceTotal A he N Q c q r η / Nat.card S :=
  faceHitTrace_total he N Q c q r η (Y.withInvariant i)

theorem topTotal_count (Y : A.UnitLabels d) (hi : IntegralRow B) (hm : B.MeasurableDifferences)
    {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : ∀ η, InGeneralPosition e T ⊤ η → faceTotal A he ⊤ ∅ c q r η / n = z) :
    z = c * (q : ℂ) ^ r / n * B.value ⊤ := by
  have hQ : ∅ ∈ faces T.R ((h.fixedSpaces e).flat ⊥) :=
    mem_faces_iff.mpr ⟨0, Submodule.zero_mem _, by ext r; simp [posSet]⟩
  have hs : faceSpace T.R ((h.fixedSpaces e).flat ⊥) ∅ = (h.fixedSpaces e).flat ⊤ := by
    rw [faceSpace_eq_centralSpace T.root T.levi hQ, leviRoots_empty, T.center]
  let := NeZero.mk hn
  have hc : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← hc]
  apply faceHitTrace_count (Y.withInvariant (fun _ => (0 : ZMod n))) he ⊤ ∅ c q r hi hm hQ hs
  intro η hη
  rw [unitFaceTrace_total, hc]
  exact hz η hη

end InvariantCut
end Langlands.Endoscopy.Weighted
