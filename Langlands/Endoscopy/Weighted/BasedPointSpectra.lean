import Langlands.Endoscopy.Weighted.GeneralPointSpectra

/-! # Twisted counts with a prescribed lattice and based heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory Nonstandard
open scoped Classical
universe z s w x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 13000

namespace HeightBlock.ChamberCells
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,x,y} a}
  (A : B.ChamberCells R) (P : parabolics R a)

/-- The same partition, with heights measured from a chosen chamber. -/
def based : (B.based P).ChamberCells R where
  I := A.I
  region := A.region
  sample := A.sample
  mem := A.mem
  measurable := A.measurable
  disjoint := A.disjoint
  volume := A.volume
  cover := A.cover
  density := A.density
  differences c i t ht Q U := by
    simpa only [HeightBlock.based, Q.property, U.property, ite_true, sub_sub_sub_cancel_right]
      using A.differences c i t ht Q U

theorem based_mass (c : B.C) (j : A.I c) : (A.based P).mass c j = A.mass c j := rfl

theorem based_integralBase (L : Submodule ℝ E) (Λ : AddSubgroup ↥(a ⊓ Lᗮ)) :
    (B.based P).IntegralBase P L Λ := by
  intro c t
  simp only [HeightBlock.based, P.property, ite_true, sub_self, Submodule.coe_zero, map_zero,
    Λ.zero_mem]

end HeightBlock.ChamberCells

namespace InvariantCut
variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {h : InvariantCut σ M}
  {T : LeviRootRow (h.fixedSpaces e) ⊤} {B : LeviBlock.{w,x,y} T}

/-- Twisted point counts for based heights at general parameters. The coefficient
`b` here precedes division by the covolume of the specified lattice. -/
def BasedCounts (A : B.Cells) (N : h.Interval) (Λ : Submodule ℤ ((h.fixedSpaces e).relative N))
    (b : ℂ) (q r n : ℕ) (H : ℂ → Prop) : Prop :=
  ∃ (P : parabolics T.R ((h.fixedSpaces e).flat ⊥)) (Q : Finset (ambient e σ)),
    Q ∈ faces T.R ((h.fixedSpaces e).flat ⊥) ∧
    faceSpace T.R ((h.fixedSpaces e).flat ⊥) Q = (h.fixedSpaces e).flat N ∧
    ∃ (S : Type x) (_ : AddCommGroup S) (_ : Fintype S) (i : B.block.C → S)
      (χ : AddChar S ℂ), Nat.card S = n ∧ ∀ η, InGeneralPosition e T N η →
        ∃ D : HeightBlock.ChamberCells.TwistedPoints.{z,s} (A.based P)
          ((h.fixedSpaces e).flat N) Q Λ.toAddSubgroup i χ b q r
          (((h.fixedSpaces e).relative N).orthogonalProjectionOnto η), H (D.trace χ)

variable [MeasurableSpace V] [BorelSpace V] {A : B.Cells} {N : h.Interval}
  {Λ : Submodule ℤ ↥((h.fixedSpaces e).flat ⊥ ⊓ ((h.fixedSpaces e).flat N)ᗮ)}
  {b c : ℂ} {q r n : ℕ} {H : ℂ → Prop}

theorem BasedCounts.genericSpectrum (hc : BasedCounts A N Λ b q r n H)
    (hΛ : HasLatticeBasis Λ) (hb : b / (ZLattice.covolume Λ volume : ℂ) = c) :
    B.GenericSpectrum N c q r n H := by
  obtain ⟨P, Q, hQ, hspace, S, g, f, i, χ, hn, hs⟩ := hc
  let hcount : Countable Λ.toAddSubgroup := hΛ.countable
  obtain ⟨F, hF, hnz⟩ := hΛ.fundamentalDomain volume
  have hd : ZLattice.covolume Λ volume = volume.real F :=
    congrArg ENNReal.toReal (hF.covolume_eq_volume volume)
  let U : B.TruncationData N :=
    { P := P
      Q := Q
      face := hQ
      space := hspace
      Γ := Λ.toAddSubgroup
      countable := hcount
      D := F
      fundamental := hF
      covolume := hnz
      S := S
      i := i
      χ := χ }
  rw [hd] at hb
  refine ⟨U, b, hb, hn, ae_restrict_of_ae ?_⟩
  filter_upwards [ae_lift_inGeneralPosition e T N] with ξ hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  obtain ⟨D, hD⟩ := hs η hη
  let hdisc : DiscreteTopology Λ.toAddSubgroup := hΛ.discrete
  have hi := HeightBlock.ChamberCells.based_integralBase (B := B.block) P
    ((h.fixedSpaces e).flat N) Λ.toAddSubgroup
  exact ⟨D.trace χ, D.spectrum (Γ := Λ.toAddSubgroup) hi, hD⟩

end InvariantCut
end Langlands.Endoscopy.Weighted
