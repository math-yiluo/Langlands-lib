import Langlands.Endoscopy.Weighted.PairedMeasuredProduct
import Langlands.Endoscopy.Weighted.PlaceChamberCells
import Langlands.Endoscopy.Weighted.IntegralPlaceProducts

/-! # Integral chamber cells in the paired products -/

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

/-- The auxiliary block, its partition, and the simultaneous face values. -/
structure CellModel (J : Node S → ℂ) where
  block : LeviBlock.{w,u,u} (hd.cut.fixedRow hd (B.invariant he) ⊤)
  cells : block.Cells
  integral : IntegralRow block
  measurable : block.MeasurableDifferences
  values : ∀ N, block.value N = J (B.nodeAt N)

namespace CellModel
omit [BorelSpace V] [Finite Γ] in
def point (m : ℂ) : B.CellModel.{u} hd he (baseTable S m) where
  block := LeviBlock.point _ m
  cells := LeviBlock.cellsPoint _ _
  integral := integralRow_point _ _
  measurable := LeviBlock.measurableDifferences_point _ _
  values N := by
    rw [LeviBlock.point_value, baseTable]
    by_cases hn : N = ⊥
    · rw [ite_eq_left hn, ite_eq_left ((B.nodeAt_eq_base N).mpr hn)]
    · rw [ite_eq_right hn, ite_eq_right (mt (B.nodeAt_eq_base N).mp hn)]

variable {B hd he} {h : IsLevi D σ S} (k : InvariantCut σ S)

def product {N : k.Interval} (hr : (k.cuts (trivial h)).Admits N R)
    {J L : Node S → ℂ} (X : B.CellModel.{u} hd he J) (Y : B.CellModel.{u} hd he L) :
    B.CellModel.{u} hd he (k.convolution (trivial h) e J L) where
  block := X.block.product Y.block (hd.cut.hasRows hd (B.invariant he))
  cells := LeviBlock.Cells.product X.cells Y.cells _
  integral := X.integral.product Y.integral _
  measurable := X.measurable.product Y.measurable _
  values := B.product_nodeAt k (trivial h) he hr X.block Y.block X.values Y.values

local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)
local notation "shell" => ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ)

variable (B hd he)
include h in
omit [Finite Γ] in
theorem transverse (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    (d : ℕ) {b : RegularParameter δ (σ.comp f) S} {Z : ToralPoint D (SeparableClosure K)}
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) {i : D.I} (hi : PairedCut.SimpleRoot Z S i) :
    Nonempty (B.CellModel.{u} hd he (transverseTable e σ S i 1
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
  refine ⟨A, ?_, ?_, ?_, fun N => ?_⟩
  · unfold LeviBlock.Cells
    rw [ha]
    exact LocalLieFamily.globalCells _ _ _ _ _ _
  · unfold IntegralRow
    rw [ha]
    exact LocalLieFamily.integralHeights_globalBlock _ _ _ _ (B.invariant he) _ _
  · unfold LeviBlock.MeasurableDifferences
    rw [ha]
    exact P.U.measurableDifferences_globalBlock hd.cut f d _ _
  · exact (B.value_of_segmentBlock A k he (trivial h) hs N).trans (B.transverse_nodeAt e N _ _ _)
end CellModel
end InducedDatum

section Single
variable {π : UnramifiedQuotient K Γ} {h : IsLevi D σ S} {k : InvariantCut σ S}

/-- Integral heights and a finite chamber partition of each whole product. -/
structure InducedBlockFamily.Partition (I : InducedBlockFamily.{u,u,u} k (trivial h) e) where
  integral : ∀ N R hr, (I.row N R hr).WholeIntegral
  cells : ∀ N R hr, (I.row N R hr).WholeCells

theorem StableLieFamily.positive_partition (L : StableLieFamily h π e)
    (hi : ∀ i, (L.Ui i).Normalized) (hd : LeviDirections σ S) (he : InvariantFrame σ e)
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (b : RegularParameter π σ S) (Y : Node S → ℂ)
    (hf : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hy : ∀ {N R}, (hd.cut.cuts (trivial h)).Admits N R →
      ∀ (B : InducedDatum σ R) (d : LeviDirections B.η B.T), B.CellModel.{u} d he Y) :
    ∃ I : InducedBlockFamily.{u,u,u} hd.cut (trivial h) e,
      I.Realizes (L.positiveTable hi hd hw hg b) Y ∧ Nonempty I.Partition := by
  let X := L.positiveModel hi hd hw hg
  let aux (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) :=
    hy hr (X N R hr).datum (X N R hr).C.leviDirections
  let row (N R) (hr : (hd.cut.cuts (trivial h)).Admits N R) : InducedBlocks.{u,u,u} σ R e :=
    let W := X N R hr
    let c := W.datum.restrict.map b
    ⟨W.datum, W.C.leviDirections, W.datum.invariant he,
      W.U.leviBlock W.normalized.integral.pinning W.C.leviDirections (W.datum.invariant he)
        c (W.U.positiveCoeff c), (aux N R hr).block⟩
  refine ⟨⟨row⟩, ⟨fun N R hr => ?_, fun N R hr A => ?_, fun N R hr => (aux N R hr).values⟩,
    ⟨fun N R hr => ?_, fun N R hr => ?_⟩⟩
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
    exact HeightBlock.ChamberCells.product (W.U.localCells c (W.U.positiveCoeff c))
      (aux N R hr).cells (aux N R hr).block.admissible.sfinite
end Single

namespace PairedCut
variable {A : BasedDatum.{i₁,x₁,y₁}} {B : BasedDatum.{i₂,x₂,y₂}} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {e : V ≃ₗ[ℝ] RealCocharacters A}
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

local notation "k₂" => cut₂ M hd.cut
local notation "he₂" => Iff.mp (invariantFrame_realPush_iff ρ e) he

namespace Table
/-- Chamber cells for both sides, indexed by admissible rows and choices of induced datum. -/
structure CellModels (T : Table M) where
  left : ∀ {N R}, (hd.cut.cuts (trivial M.levi₁)).Admits N R →
    ∀ (F : InducedDatum ρ.first R) (d : LeviDirections F.η F.T), F.CellModel.{u} d he T.left
  right : ∀ {N R}, ((cut₂ M hd.cut).cuts (trivial M.levi₂)).Admits N R →
    ∀ (F : InducedDatum ρ.second R) (d : LeviDirections F.η F.T),
      F.CellModel.{u} d ((invariantFrame_realPush_iff ρ e).mp he) T.right

namespace CellModels

def point (m : ℂ) : (base M m).CellModels.{u} hd he :=
  ⟨fun _ F d => .point F d he m, fun _ F d => .point F d he₂ m⟩

def product {X Y : Table M} (hx : X.CellModels.{u} hd he) (hy : Y.CellModels.{u} hd he) :
    (X.product Y hd e).CellModels.{u} hd he :=
  ⟨fun hr F d => .product hd.cut hr (hx.left hr F d) (hy.left hr F d),
    fun hr F d => .product k₂ hr (hx.right hr F d) (hy.right hr F d)⟩

def products (Xs : List (Table M)) (hs : ∀ X ∈ Xs, X.CellModels.{u} hd he) :
    (productList hd e Xs).CellModels.{u} hd he := by
  induction Xs with
  | nil => exact point hd he 1
  | cons X Xs ih =>
    have hx := hs X List.mem_cons_self
    have ht := ih fun Y hy => hs Y (List.mem_cons_of_mem _ hy)
    cases Xs with
    | nil => exact hx
    | cons Y Ys => exact product hd he hx ht
end CellModels

variable {k : Type*} [Field k] [Algebra k (SeparableClosure K)]
  {G : ToralGenerators k (trivial M.levi₁).endoscopicDatum}
  {R : TameResultant k A.datum (trivial M.levi₁).endoscopicDatum}

theorem AtEvaluation.cellModels (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    (hw' : ¬ p ∣ Nat.card B.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    {n : ℕ} {a : (trivial M.levi₁).SimpleEvaluation δ f G R} {T : Table M}
    (h : T.AtEvaluation e n a) : Nonempty (T.CellModels.{u} hd he) := by
  obtain ⟨b, c, X, Y, _, hb, hc, hx, hy, _, ht⟩ := h
  rcases ht with ⟨_, _, rfl⟩ | ⟨j, hi, hj, rfl⟩
  · exact ⟨.point hd he 1⟩
  refine ⟨fun _ F d => Classical.choice ?_, fun _ F d => Classical.choice ?_⟩
  · exact InducedDatum.CellModel.transverse F d he hd.cut (h := M.levi₁) hw hΔ n (b := b) hx hb hi
  · exact InducedDatum.CellModel.transverse F d he₂ k₂ (h := M.levi₂) hw' hΔ n (b := c) hy hc hj
end Table

variable {π : UnramifiedQuotient K Γ} (hw₁ : ¬ p ∣ Nat.card A.datum.weylGroup)
  (hw₂ : ¬ p ∣ Nat.card B.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
  (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
  (hl : ∀ i, (L.Ui i).Normalized) (hn : ∀ i, (N.Ui i).Normalized)
  (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second)

structure ProductRows.Partition {X Y : Table M} (P : ProductRows.{u} hd e X Y) where
  left : P.left.Partition
  right : P.right.Partition

namespace BranchTables
variable {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
  {Z : ToralPoint A (SeparableClosure K)} {a m : ℕ} {J : D.Jet Z a}
  {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} {hx : J.Sections m x}
  {R : TameResultant D.k A.datum (trivial M.levi₁).endoscopicDatum}
  {ht : Transverse.{u,v,u} D R x} {T : D.BranchList p hx} (U : BranchTables R ht T e)

include hw₁ hw₂ in
theorem cellModels : Nonempty ((Table.productList hd e U.tables).CellModels.{u} hd he) := by
  refine ⟨Table.CellModels.products hd he _ (fun Y hY => Classical.choice ?_)⟩
  rcases List.mem_cons.mp hY with rfl | hy
  · apply U.at_split.cellModels hd he hw₁ hw₂
    simpa using (Fact.out : p.Prime).not_dvd_one
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact (U.at_exceptional q).cellModels hd he hw₁ hw₂ (T.branch q).tame

include he in
theorem partition (hf₁ : LocalFaceModelStatement.{u,v,i₁,x₁,y₁} π p)
    (hf₂ : LocalFaceModelStatement.{u,v,i₂,x₂,y₂} π p) :
    ∃ P : ProductRows.{u} hd e (Table.positive hd hw₁ hw₂ hg L N hl hn b c)
      (Table.productList hd e U.tables), Nonempty (P.Partition hd) := by
  obtain ⟨Y⟩ := U.cellModels hd he hw₁ hw₂
  obtain ⟨I, hi, ⟨ci⟩⟩ := L.positive_partition hl hd he hw₁ hg b _ hf₁ Y.left
  obtain ⟨J, hj, ⟨cj⟩⟩ := N.positive_partition hn (hd.paired M) he₂ hw₂ hg c _ hf₂ Y.right
  exact ⟨⟨I, J, hi, hj⟩, ⟨ci, cj⟩⟩

end BranchTables
end PairedCut
end Langlands.Endoscopy.Weighted
