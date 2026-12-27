import Langlands.Endoscopy.Weighted.PairedSimpleEvaluation
import Langlands.Endoscopy.Weighted.DecomposedMeasurability
import Langlands.Endoscopy.Weighted.TransverseMomentProof
import Langlands.Endoscopy.Weighted.UnitBaseTransfer

/-! # Measured realizations of the paired auxiliary tables -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection Nonstandard Ngo InvariantCoordinates LocalField RootInduction InvariantCut InvariantFrame
open scoped ValuativeRel

universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut}
  {S : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Δ : Type t} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient K Δ} {f : Δ →* Γ}
  {p : ℕ} [Fact p.Prime] [CharP K p]

local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)
local notation "shell" => ((1 - (residueCardinality K : ℝ)⁻¹ : ℝ) : ℂ)

namespace LocalLieFamily
variable {τ : Δ →* D.datum.Aut} {C : LocalLevi δ τ S} (U : LocalLieFamily C e)

/-- Standard measures give mass one on the unit base locus. -/
theorem mass_one_of_levi_units (p : ℕ) [Fact p.Prime] [CharP K p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (h : U.Normalized) (he : InvariantFrame τ e)
    (hl : IsLevi D τ S) {b : RegularParameter δ τ S} {Z : ToralPoint D (SeparableClosure K)}
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) (hu : ∀ i ∈ S, ν (Z (D.datum.root i)) = 0) :
    (U.localBlock b (fun _ => 1)).mass = 1 := by
  have ho := Z.productOn_compl_unit (F := K) Sᶜ (fun j hj => hu j (by simpa using hj))
  rw [compl_compl] at ho
  have hm := U.mass_eq_baseCount_of_order h.integral.pinning h.standard b (fun _ => 1)
    he hz (n := 0) (by simpa using ho)
  rw [U.baseCount_of_mem_unitBaseLocus p hw h.integral (PairedChamber.levi_closed hl).reflect
    h.standard ((U.mem_unitBaseLocus_iff hz).mpr ⟨hb, hu⟩)] at hm
  simpa using hm

end LocalLieFamily

namespace InducedDatum
variable [MeasurableSpace V] {R : Node S} (B : InducedDatum σ R)
  (hd : LeviDirections B.η B.T) (he : InvariantFrame σ e)

/-- One measured block realizes a table simultaneously on the induced row
and every Levi face of that row. -/
def MeasuresTable (J : Node S → ℂ) : Prop :=
  ∃ A : LeviBlock.{w,u,u} (hd.cut.fixedRow hd (B.invariant he) ⊤),
    A.MeasurableDifferences ∧ ∀ N, A.value N = J (B.nodeAt N)

theorem measuresTable_base (m : ℂ) :
    B.MeasuresTable.{u} hd he (baseTable S m) := by
  refine ⟨LeviBlock.point _ m, LeviBlock.measurableDifferences_point _ _, fun N => ?_⟩
  rw [LeviBlock.point_value, baseTable]
  by_cases hn : N = ⊥
  · rw [ite_eq_left hn, ite_eq_left ((B.nodeAt_eq_base N).mpr hn)]
  · rw [ite_eq_right hn, ite_eq_right (mt (B.nodeAt_eq_base N).mp hn)]

variable [BorelSpace V] {h : IsLevi D σ S} (k : InvariantCut σ S)

include h in
theorem measuresTable_transverse (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    (d : ℕ) {b : RegularParameter δ (σ.comp f) S} {Z : ToralPoint D (SeparableClosure K)}
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) {i : D.I} (hi : PairedCut.SimpleRoot Z S i) :
    B.MeasuresTable.{u} hd he (transverseTable e σ S i 1
      ((d : ℂ) * shell * ‖k.corootPoint e i‖)) := by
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
  refine ⟨A, ?_, fun N => ?_⟩
  · unfold LeviBlock.MeasurableDifferences
    rw [ha]
    exact P.U.measurableDifferences_globalBlock hd.cut f d _ _
  · exact (B.value_of_segmentBlock A k he (trivial h) hs N).trans (B.transverse_nodeAt e N _ _ _)

theorem measuresTable_product {N : k.Interval} (hr : (k.cuts (trivial h)).Admits N R)
    {J L : Node S → ℂ} (hj : B.MeasuresTable.{u} hd he J) (hl : B.MeasuresTable.{u} hd he L) :
    B.MeasuresTable.{u} hd he (k.convolution (trivial h) e J L) := by
  obtain ⟨X, hx, hx'⟩ := hj
  obtain ⟨Y, hy, hy'⟩ := hl
  exact ⟨X.product Y (hd.cut.hasRows hd (B.invariant he)), hx.product hy _,
    B.product_nodeAt k (trivial h) he hr X Y hx' hy'⟩

end InducedDatum

namespace PairedCut.Table
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  {M : LeviPair ρ} {e : V ≃ₗ[ℝ] RealCocharacters A} [MeasurableSpace V]
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

local notation "k₂" => cut₂ M hd.cut
local notation "he₂" => Iff.mp (invariantFrame_realPush_iff ρ e) he

/-- Both sides have measurable realizations on every admitted row,
allowing independent choices of induced data and directions. -/
structure Measured (T : Table M) : Prop where
  left : ∀ {N R}, (hd.cut.cuts (trivial M.levi₁)).Admits N R →
    ∀ (F : InducedDatum ρ.first R) (d : LeviDirections F.η F.T), F.MeasuresTable.{u} d he T.left
  right : ∀ {N R}, ((cut₂ M hd.cut).cuts (trivial M.levi₂)).Admits N R →
    ∀ (F : InducedDatum ρ.second R) (d : LeviDirections F.η F.T),
      F.MeasuresTable.{u} d ((invariantFrame_realPush_iff ρ e).mp he) T.right

theorem measured_base (m : ℂ) : (base M m).Measured.{u} hd he :=
  ⟨fun _ F d => F.measuresTable_base d he m, fun _ F d => F.measuresTable_base d he₂ m⟩

variable [BorelSpace V]

theorem measured_product {X Y : Table M} (hx : X.Measured.{u} hd he) (hy : Y.Measured.{u} hd he) :
    (X.product Y hd e).Measured.{u} hd he :=
  ⟨fun hr F d => F.measuresTable_product d he hd.cut hr (hx.left hr F d) (hy.left hr F d),
    fun hr F d => F.measuresTable_product d he₂ k₂ hr (hx.right hr F d) (hy.right hr F d)⟩

theorem measured_productList (Xs : List (Table M)) (hs : ∀ X ∈ Xs, X.Measured.{u} hd he) :
    (productList hd e Xs).Measured.{u} hd he := by
  induction Xs with
  | nil => exact measured_base hd he 1
  | cons X Xs ih =>
    have hx := hs X List.mem_cons_self
    have ht := ih fun Y hy => hs Y (List.mem_cons_of_mem _ hy)
    cases Xs with
    | nil => exact hx
    | cons Y Ys => exact measured_product hd he hx ht

variable {k : Type*} [Field k] [Algebra k K] [Algebra k (SeparableClosure K)]
  [IsScalarTower k K (SeparableClosure K)] {G : ToralGenerators k (trivial M.levi₁).endoscopicDatum}
  {R : TameResultant k A.datum (trivial M.levi₁).endoscopicDatum}

omit [Algebra k K] [IsScalarTower k K (SeparableClosure K)] in
theorem AtEvaluation.measured (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    (hw' : ¬ p ∣ Nat.card B.datum.weylGroup) (hΔ : ¬ p ∣ Nat.card Δ)
    {n : ℕ} {a : (trivial M.levi₁).SimpleEvaluation δ f G R} {T : Table M}
    (h : T.AtEvaluation e n a) : T.Measured.{u} hd he := by
  obtain ⟨b, c, X, Y, _, hb, hc, hx, hy, _, ht⟩ := h
  rcases ht with ⟨_, _, rfl⟩ | ⟨j, hi, hj, rfl⟩
  · exact measured_base hd he 1
  constructor
  · intro _ _ _ F d
    exact F.measuresTable_transverse d he hd.cut (h := M.levi₁) hw hΔ n (b := b) hx hb hi
  · intro _ _ _ F d
    exact F.measuresTable_transverse d he₂ k₂ (h := M.levi₂) hw' hΔ n (b := c) hy hc hj

end PairedCut.Table
end Langlands.Endoscopy.Weighted
