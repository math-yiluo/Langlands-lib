import Langlands.Endoscopy.Weighted.PairedMeasuredBranch
import Langlands.Endoscopy.Weighted.PairedBranchTables
import Langlands.Endoscopy.Weighted.PairedTraceComparison

/-! # Products of the retained positive row and the measured auxiliary rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection Nonstandard Ngo InvariantCoordinates LocalField RootInduction
open RootInduction.DiagonalModel
open scoped ValuativeRel

universe u v w i₁ x₁ y₁ i₂ x₂ y₂
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {p : ℕ} [Fact p.Prime] [CharP F p]

section Single
variable {D : BasedDatum.{i₁,x₁,y₁}} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {k : InvariantCut σ S}

/-- Measured products with prescribed ordinary tables on the two factors.
The equalities are simultaneous over every face of each admitted row. -/
structure InducedBlockFamily.Realizes (I : InducedBlockFamily.{u,u,u} k (trivial h) e)
    (J Y : Node S → ℂ) : Prop where
  measurable : ∀ N R hr, (I.row N R hr).WholeMeasurable
  keep : ∀ N R hr A, (I.row N R hr).keep.value A = J ((I.row N R hr).datum.nodeAt A)
  remove : ∀ N R hr A, (I.row N R hr).remove.value A = Y ((I.row N R hr).datum.nodeAt A)

omit [Finite Γ] [BorelSpace V] in
theorem InducedBlockFamily.Realizes.whole
    {I : InducedBlockFamily.{u,u,u} k (trivial h) e} {J Y : Node S → ℂ}
    (hi : I.Realizes J Y) (he : InvariantFrame σ e) {N R} (hr : (k.cuts (trivial h)).Admits N R) :
    (I.row N R hr).wholeBlock.value ⊤ = k.convolution (trivial h) e J Y R := by
  let B := I.row N R hr
  have hx := B.datum.product_nodeAt k (trivial h) he hr B.keep B.remove
    (hi.keep N R hr) (hi.remove N R hr) ⊤
  rw [InducedDatum.nodeAt_top] at hx
  exact hx

namespace StableLieFamily
variable (L : StableLieFamily h π e) (hi : ∀ i, (L.Ui i).Normalized)
  (hd : LeviDirections σ S) (he : InvariantFrame σ e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (b : RegularParameter π σ S) (Y : Node S → ℂ)

theorem realizes_positive (hf : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hy : ∀ {N R}, (hd.cut.cuts (trivial h)).Admits N R →
      ∀ (B : InducedDatum σ R) (d : LeviDirections B.η B.T), B.MeasuresTable.{u} d he Y) :
    ∃ I : InducedBlockFamily.{u,u,u} hd.cut (trivial h) e,
      I.Realizes (L.positiveTable hi hd hw hg b) Y := by
  let X := L.positiveModel hi hd hw hg
  have aux (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) :=
    hy hr (X N R hr).datum (X N R hr).C.leviDirections
  let row (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) : InducedBlocks.{u,u,u} σ R e :=
    let W := X N R hr
    let c := W.datum.restrict.map b
    ⟨W.datum, W.C.leviDirections, W.datum.invariant he,
      W.U.leviBlock W.normalized.integral.pinning W.C.leviDirections (W.datum.invariant he)
        c (W.U.positiveCoeff c), (aux N R hr).choose⟩
  refine ⟨⟨row⟩, fun N R hr => ?_, fun N R hr A => ?_, fun N R hr => ?_⟩
  · let W := X N R hr
    let c := W.datum.restrict.map b
    exact HeightBlock.MeasurableDifferences.product
      (W.U.measurableDifferences_localBlock c (W.U.positiveCoeff c)) (aux N R hr).choose_spec.1
  · exact (L.positiveTable_face hi hd he hw hg b hf hr A).symm
  · exact (aux N R hr).choose_spec.2

end StableLieFamily
end Single

namespace PairedCut
variable {A : BasedDatum.{i₁,x₁,y₁}} {B : BasedDatum.{i₂,x₂,y₂}} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
  (he : InvariantFrame ρ.first e) (hw₁ : ¬ p ∣ Nat.card A.datum.weylGroup)
  (hw₂ : ¬ p ∣ Nat.card B.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
  (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized)
  (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second)

/-- A family of products on each side with common prescribed paired tables. -/
structure ProductRows (e : V ≃ₗ[ℝ] RealCocharacters A) (X Y : Table M) where
  left : InducedBlockFamily.{u,u,u} hd.cut (trivial M.levi₁) e
  right : InducedBlockFamily.{u,u,u} (cut₂ M hd.cut) (trivial M.levi₂) (e.trans (realPush ψ))
  realizes₁ : left.Realizes X.left Y.left
  realizes₂ : right.Realizes X.right Y.right

include he in
theorem ProductRows.of_positive (hf₁ : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hf₂ : LocalFaceModelStatement.{u,v,i₂,x₂,y₂} π p) {Y : Table M}
    (hy : Y.Measured.{u} hd he) :
    Nonempty (ProductRows.{u} hd e (Table.positive hd hw₁ hw₂ hg L N hl hn b c) Y) := by
  obtain ⟨I, hi⟩ := L.realizes_positive hl hd he hw₁ hg b Y.left hf₁ hy.left
  obtain ⟨J, hj⟩ := N.realizes_positive hn (hd.paired M) ((invariantFrame_realPush_iff ρ e).mp he)
    hw₂ hg c Y.right hf₂ hy.right
  exact ⟨I, J, hi, hj⟩

namespace BranchTables
variable {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
  {Z : ToralPoint A (SeparableClosure F)} {a m : ℕ} {J : D.Jet Z a}
  {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} {hx : J.Sections m x}
  {R : TameResultant D.k A.datum (trivial M.levi₁).endoscopicDatum}
  {ht : Transverse.{u,v,u} D R x} {T : D.BranchList p hx} (U : BranchTables R ht T e)

include hw₁ hw₂ in
theorem measured : (Table.productList hd e U.tables).Measured.{u} hd he := by
  apply Table.measured_productList
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hy
  · apply U.at_split.measured hd he hw₁ hw₂
    simpa using (Fact.out : p.Prime).not_dvd_one
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact (U.at_exceptional q).measured hd he hw₁ hw₂ (T.branch q).tame

include he in
theorem products (hf₁ : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hf₂ : LocalFaceModelStatement.{u,v,i₂,x₂,y₂} π p) :
    Nonempty (ProductRows.{u} hd e (Table.positive hd hw₁ hw₂ hg L N hl hn b c)
      (Table.productList hd e U.tables)) :=
  ProductRows.of_positive hd he hw₁ hw₂ hg L N hl hn b c hf₁ hf₂ (U.measured hd he hw₁ hw₂)

end BranchTables

namespace ProductRows
open Langlands.Henniart.Laumon
attribute [local instance] CorootSystem.ellipticFintype
universe s
variable {hd he} {X Y : Table M} (P : ProductRows.{u} hd e X Y)
  (U : TracePair (M := M) hd he) (k : Type u) [Field k] [Fintype k]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ)

/-- The remaining spectral tests on the specified products. -/
def Comparison : Prop := ∀ L,
  (∀ R (hr : (U.left L).data.Eligible R),
    (U.left L).nodes.SpectraAt
      (P.left.row L R (((U.left L).eligible_iff R).mp hr)).wholeBlock ⊤ k ℓ φ d R hr) ∧
  (∀ R (hr : (U.right L).data.Eligible R),
    (U.right L).nodes.SpectraAt
      (P.right.row (iso M hd.cut L) R (((U.right L).eligible_iff R).mp hr)).wholeBlock
      ⊤ k ℓ φ d R hr) ∧
  WeilTrace.SupportedPair.{u,s} k ℓ φ (U.left L).value (U.right L).value

variable {P U k ℓ φ d}

theorem Comparison.matches (hc : P.Comparison U k ℓ φ d) (hu : U.Compatible) :
    (X.product Y hd e).Matches hd := by
  apply TracePair.OpenSpectra.matches_of_compatible (k := k) (ℓ := ℓ) (φ := φ) (d := d) _ hu
  intro L
  obtain ⟨h₁, h₂, hs⟩ := hc L
  refine ⟨fun R hr => ?_, fun R hr => ?_, hs⟩
  · have ha := ((U.left L).eligible_iff R).mp hr
    exact ⟨P.left.row L R ha, P.realizes₁.measurable L R ha, P.realizes₁.whole he ha, h₁ R hr⟩
  · have ha : ((cut₂ M hd.cut).cuts (trivial M.levi₂)).Admits (iso M hd.cut L) R :=
      ((U.right L).eligible_iff R).mp hr
    exact ⟨P.right.row _ R ha, P.realizes₂.measurable _ R ha,
      P.realizes₂.whole ((invariantFrame_realPush_iff ρ e).mp he) ha, h₂ R hr⟩

end ProductRows
end PairedCut
end Langlands.Endoscopy.Weighted
