import Langlands.Endoscopy.Weighted.PairedBranchCells
import Langlands.Endoscopy.Weighted.PositiveCellLabels

/-! # Compact multiplicities for paired products at transverse branches -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection Nonstandard Ngo InvariantCoordinates LocalField RootInduction InvariantCut InvariantFrame
open RootInduction.DiagonalModel
open scoped ValuativeRel

universe u v w t i₁ x₁ y₁ i₂ x₂ y₂
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum.{i₁,x₁,y₁}} {σ : Γ →* D.datum.Aut}
  {S : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient K Δ} {f : Δ →* Γ}
  {p : ℕ} [Fact p.Prime] [CharP K p]

namespace InducedDatum
variable {R : Node S} (B : InducedDatum σ R) (hd : LeviDirections B.η B.T) (he : InvariantFrame σ e)

/-- A measured cell model for an auxiliary evaluation together with its compact labels. -/
structure LabelledModel (J : Node S → ℂ) extends B.CellModel.{u} hd he J where
  labels : cells.UnitCoeffLabels

namespace LabelledModel

def point : B.LabelledModel.{u} hd he (baseTable S 1) :=
  ⟨CellModel.point B hd he 1, .point _ _⟩

variable {B hd he} {h : IsLevi D σ S} (k : InvariantCut σ S)

def product {N : k.Interval} (hr : (k.cuts (trivial h)).Admits N R)
    {J L : Node S → ℂ} (X : B.LabelledModel.{u} hd he J) (Y : B.LabelledModel.{u} hd he L) :
    B.LabelledModel.{u} hd he (k.convolution (trivial h) e J L) :=
  ⟨CellModel.product k hr X.toCellModel Y.toCellModel,
    X.labels.product Y.labels Y.block.admissible.sfinite⟩

local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)
local notation "shell" => ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ)

variable (B hd he)
include h in
omit [Finite Γ] in
theorem transverse (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    (d : ℕ) {b : RegularParameter δ (σ.comp f) S} {Z : ToralPoint D (SeparableClosure K)}
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) {i : D.I} (hi : PairedCut.SimpleRoot Z S i) :
    Nonempty (B.LabelledModel.{u} hd he (transverseTable e σ S i 1
      ((d : ℂ) * shell * ‖k.corootPoint e i‖))) := by
  obtain ⟨P⟩ := (B.along f).atPlace_nonempty δ e p hw hΔ (hd.along f)
  have hm : (P.U.localBlock ((B.restrict.along f).map b) (fun _ => 1)).mass = 1 := by
    refine P.U.mass_one_of_levi_units p (fun hp => hw (hp.trans B.quotientChart.weyl_card_dvd))
      P.normalized ((B.invariant he).along f) (B.along f).levi ((B.restrict.along f).map_rep hz)
      (((B.restrict.along f).integral_iff b).mpr hb) ?_
    intro j hj
    change ν (Z (B.restrict.e (B.H.datum.root j))) = 0
    rw [B.root]
    exact hi.levi _ ((B.roots j).mp hj)
  obtain ⟨x, hx, ho⟩ := hi.value
  have hv := B.moment_of_transverse (hw := hw) he hΔ hz hb P (trivial h)
    (transverseMoment δ p) hi.levi hi.transverse hx ho hm
  simp only [mul_one] at hv
  obtain ⟨A, ha, hs⟩ := B.globalBlock_of_transverse f d P.U P.normalized.integral.pinning
    hd he (trivial h) k b (fun _ => 1) hz hi.transverse hm hv
  obtain ⟨cells, labels⟩ : Σ cells : A.Cells, cells.UnitCoeffLabels := by
    unfold LeviBlock.Cells
    rw [ha]
    exact ⟨LocalLieFamily.globalCells _ _ _ _ _ _,
      ⟨LocalLieFamily.globalLabels _ _ _ _ _ _ P.normalized.standard, fun _ => rfl⟩⟩
  refine ⟨⟨A, cells, ?_, ?_, fun N => ?_⟩, labels⟩
  · unfold IntegralRow
    rw [ha]
    exact LocalLieFamily.integralHeights_globalBlock _ _ _ _ (B.invariant he) _ _
  · unfold LeviBlock.MeasurableDifferences
    rw [ha]
    exact P.U.measurableDifferences_globalBlock hd.cut f d _ _
  · exact (B.value_of_segmentBlock A k he (trivial h) hs N).trans (B.transverse_nodeAt e N _ _ _)
end LabelledModel
end InducedDatum

section Single
variable {π : UnramifiedQuotient K Γ} {h : IsLevi D σ S} {k : InvariantCut σ S}

/-- Every product in the family carries multiplicities with unit class weight. -/
structure InducedBlockFamily.LabelledPartition (I : InducedBlockFamily.{u,u,u} k (trivial h) e)
    extends I.Partition where
  labels : ∀ N R hr, (cells N R hr).UnitCoeffLabels

theorem StableLieFamily.positive_labelled (L : StableLieFamily h π e)
    (hi : ∀ i, (L.Ui i).Normalized) (hd : LeviDirections σ S) (he : InvariantFrame σ e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (b : RegularParameter π σ S) (Y : Node S → ℂ)
    (hf : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hy : ∀ {N R}, (hd.cut.cuts (trivial h)).Admits N R →
      ∀ (B : InducedDatum σ R) (d : LeviDirections B.η B.T), B.LabelledModel.{u} d he Y) :
    ∃ I : InducedBlockFamily.{u,u,u} hd.cut (trivial h) e,
      I.Realizes (L.positiveTable hi hd hw hg b) Y ∧ Nonempty I.LabelledPartition := by
  let X := L.positiveModel hi hd hw hg
  let aux (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) :=
    hy hr (X N R hr).datum (X N R hr).C.leviDirections
  let row (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) : InducedBlocks.{u,u,u} σ R e :=
    let W := X N R hr
    let c := W.datum.restrict.map b
    ⟨W.datum, W.C.leviDirections, W.datum.invariant he,
      W.U.leviBlock W.normalized.integral.pinning W.C.leviDirections (W.datum.invariant he)
        c (W.U.positiveCoeff c), (aux N R hr).block⟩
  let cells (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) : (row N R hr).WholeCells :=
    let W := X N R hr
    let c := W.datum.restrict.map b
    HeightBlock.ChamberCells.product (W.U.localCells c (W.U.positiveCoeff c))
      (aux N R hr).cells (aux N R hr).block.admissible.sfinite
  refine ⟨⟨row⟩, ⟨fun N R hr => ?_, fun N R hr A => ?_, fun N R hr => (aux N R hr).values⟩,
    ⟨⟨fun N R hr => ?_, cells⟩, fun N R hr => ?_⟩⟩
  · let W := X N R hr
    let c := W.datum.restrict.map b
    exact HeightBlock.MeasurableDifferences.product
      (W.U.measurableDifferences_localBlock c (W.U.positiveCoeff c)) (aux N R hr).measurable
  · exact (L.positiveTable_face hi hd he hw hg b hf hr A).symm
  · let W := X N R hr
    let c := W.datum.restrict.map b
    exact IntegralHeights.product
      (W.U.integralHeights_localBlock (W.datum.invariant he) c (W.U.positiveCoeff c))
      (aux N R hr).integral
  · let W := X N R hr
    let c := W.datum.restrict.map b
    have hW : IsUnit (Nat.card W.datum.H.datum.weylGroup : SeparableClosure K) := by
      have : CharP (SeparableClosure K) p :=
        charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
      rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff _ p]
      exact fun hp => hw (hp.trans W.datum.quotientChart.weyl_card_dvd)
    exact (W.U.positiveLabels c W.normalized.standard hW).product (aux N R hr).labels
      (aux N R hr).block.admissible.sfinite
end Single

namespace PairedCut
variable {A : BasedDatum.{i₁,x₁,y₁}} {B : BasedDatum.{i₂,x₂,y₂}} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {e : V ≃ₗ[ℝ] RealCocharacters A}
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

local notation "k₂" => cut₂ M hd.cut
local notation "he₂" => Iff.mp (invariantFrame_realPush_iff ρ e) he

namespace Table
/-- Chamber cells for both sides, indexed by admissible rows and choices of induced datum. -/
structure LabelledModels (T : Table M) where
  left : ∀ {N R}, (hd.cut.cuts (trivial M.levi₁)).Admits N R →
    ∀ (F : InducedDatum ρ.first R) (d : LeviDirections F.η F.T), F.LabelledModel.{u} d he T.left
  right : ∀ {N R}, ((cut₂ M hd.cut).cuts (trivial M.levi₂)).Admits N R →
    ∀ (F : InducedDatum ρ.second R) (d : LeviDirections F.η F.T),
      F.LabelledModel.{u} d ((invariantFrame_realPush_iff ρ e).mp he) T.right

namespace LabelledModels

def point : (base M 1).LabelledModels.{u} hd he :=
  ⟨fun _ F d => .point F d he, fun _ F d => .point F d he₂⟩

def product {X Y : Table M} (hx : X.LabelledModels.{u} hd he) (hy : Y.LabelledModels.{u} hd he) :
    (X.product Y hd e).LabelledModels.{u} hd he :=
  ⟨fun hr F d => .product hd.cut hr (hx.left hr F d) (hy.left hr F d),
    fun hr F d => .product k₂ hr (hx.right hr F d) (hy.right hr F d)⟩

def products (Xs : List (Table M)) (hs : ∀ X ∈ Xs, X.LabelledModels.{u} hd he) :
    (productList hd e Xs).LabelledModels.{u} hd he := by
  induction Xs with
  | nil => exact point hd he
  | cons X Xs ih =>
    have hx := hs X List.mem_cons_self
    have ht := ih fun Y hy => hs Y (List.mem_cons_of_mem _ hy)
    cases Xs with
    | nil => exact hx
    | cons Y Ys => exact product hd he hx ht
end LabelledModels

variable {k : Type*} [Field k] [Algebra k (SeparableClosure K)]
  {G : ToralGenerators k (trivial M.levi₁).endoscopicDatum}
  {R : TameResultant k A.datum (trivial M.levi₁).endoscopicDatum}

theorem AtEvaluation.labelledModels (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    (hw' : ¬ p ∣ Nat.card B.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    {n : ℕ} {a : (trivial M.levi₁).SimpleEvaluation δ f G R} {T : Table M}
    (h : T.AtEvaluation e n a) : Nonempty (T.LabelledModels.{u} hd he) := by
  obtain ⟨b, c, X, Y, _, hb, hc, hx, hy, _, ht⟩ := h
  rcases ht with ⟨_, _, rfl⟩ | ⟨j, hi, hj, rfl⟩
  · exact ⟨.point hd he⟩
  refine ⟨fun _ F d => Classical.choice ?_, fun _ F d => Classical.choice ?_⟩
  · exact InducedDatum.LabelledModel.transverse F d he hd.cut (h := M.levi₁) hw hΔ n (b := b) hx hb hi
  · exact InducedDatum.LabelledModel.transverse F d he₂ k₂ (h := M.levi₂) hw' hΔ n (b := c) hy hc hj
end Table

variable {π : UnramifiedQuotient K Γ} (hw₁ : ¬ p ∣ Nat.card A.datum.weylGroup)
  (hw₂ : ¬ p ∣ Nat.card B.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
  (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized)
  (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second)

/-- Unit labels on each whole product of a given partition. -/
structure ProductRows.Partition.Labels {X Y : Table M} {P : ProductRows.{u} hd e X Y}
    (F : P.Partition hd) where
  left : ∀ N R hr, (F.left.cells N R hr).UnitCoeffLabels
  right : ∀ N R hr, (F.right.cells N R hr).UnitCoeffLabels

namespace BranchTables
variable {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
  {Z : ToralPoint A (SeparableClosure K)} {a m : ℕ} {J : D.Jet Z a}
  {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} {hx : J.Sections m x}
  {R : TameResultant D.k A.datum (trivial M.levi₁).endoscopicDatum}
  {ht : Transverse.{u,v,u} D R x} {T : D.BranchList p hx} (U : BranchTables R ht T e)

include hw₁ hw₂ in
theorem labelledModels : Nonempty ((Table.productList hd e U.tables).LabelledModels.{u} hd he) := by
  refine ⟨Table.LabelledModels.products hd he _ (fun Y hY => Classical.choice ?_)⟩
  rcases List.mem_cons.mp hY with rfl | hy
  · apply U.at_split.labelledModels hd he hw₁ hw₂
    simpa using (Fact.out : p.Prime).not_dvd_one
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact (U.at_exceptional q).labelledModels hd he hw₁ hw₂ (T.branch q).tame

include he in
theorem labelledPartition (hf₁ : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hf₂ : LocalFaceModelStatement.{u,v,i₂,x₂,y₂} π p) :
    ∃ P : ProductRows.{u} hd e (Table.positive hd hw₁ hw₂ hg L N hl hn b c)
      (Table.productList hd e U.tables), ∃ F : P.Partition hd, Nonempty (F.Labels hd) := by
  obtain ⟨Y⟩ := U.labelledModels hd he hw₁ hw₂
  obtain ⟨I, hi, ⟨ci⟩⟩ := L.positive_labelled hl hd he hw₁ hg b _ hf₁ Y.left
  obtain ⟨J, hj, ⟨cj⟩⟩ := N.positive_labelled hn (hd.paired M) he₂ hw₂ hg c _ hf₂ Y.right
  exact ⟨⟨I, J, hi, hj⟩, ⟨ci.toPartition, cj.toPartition⟩, ⟨ci.labels, cj.labels⟩⟩

end BranchTables
end PairedCut
end Langlands.Endoscopy.Weighted
