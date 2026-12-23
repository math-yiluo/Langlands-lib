import Langlands.Endoscopy.Weighted.AdmittedLocalModel
import Langlands.Endoscopy.Weighted.InducedFaceModel
import Langlands.Ngo.PrincipalConstructionProof

/-! # Standard cancellation with only the auxiliary blocks to choose -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection
open scoped ValuativeRel

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi
variable (C : LocalLevi π σ M)

/-- Pull back the principal cocharacter of the pinned Levi to the common
character lattice. Its pairing is integral even in small residue characteristic. -/
def chamberDirection : D.X →ₗ[ℤ] ℤ :=
  ((latticePairing C.P.toSplitPinning.torus).flip
    (Ngo.principalCocharacter C.P.toSplitPinning)).comp C.L.weight.toLinearMap

include C in
theorem leviDirections : LeviDirections σ M := by
  refine ⟨C.invariantCut, C.chamberDirection, ?_, ?_⟩
  · intro g χ
    obtain ⟨τ, rfl⟩ := π.surj g
    simp only [chamberDirection, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearEquiv.coe_coe, ← C.levi.action]
    exact KostantGalois.principal_pairing τ C.P (C.levi.pinned τ) _
  · intro i hi
    obtain ⟨j, hj⟩ := C.L.index.surjective ⟨i, hi⟩
    have he : (C.L.index j).val = i := congrArg Subtype.val hj
    rw [← he]
    simp only [chamberDirection, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearEquiv.coe_coe, C.L.root, Ngo.pairing_principalCocharacter]
    exact mul_ne_zero (by decide) (C.P.base.height_ne_zero j)

end LocalLevi

namespace RootInduction.LocalData

variable (L : E.LocalData A π e) {p : ℕ} [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
    (hc : E.HasChamber) (he : InvariantFrame σ e)

/-- A choice for each additional row in the proper Levi comparisons. -/
def lowerModel (N : L.C.invariantCut.Interval) (R : Node S)
    (hr : (L.C.invariantCut.cuts E).Admits N R) : NodeModel π e ρ R :=
  (nodeModel_nonempty hr π e hc p hw hg).some

/-- Only the block of removed places varies. Its induced systems use
the given models at the top and the chosen normalized models below it. -/
structure Auxiliary where
  remove : LeviBlock.{w,x,y} (L.C.invariantCut.fixedRow L.C.leviDirections he ⊤)
  induced : ∀ i, LeviBlock.{w,x,y} ((L.Ci i).invariantCut.fixedRow
    (E.directions A L.C.leviDirections hc i) (he.induced E A i) ⊤)
  lower : ∀ N : L.C.invariantCut.Interval, N ≠ ⊤ → ∀ R,
    ∀ hr : (L.C.invariantCut.cuts E).Admits N R,
      let B := L.lowerModel hw hg hc N R hr
      LeviBlock.{w,x,y} (B.C.invariantCut.fixedRow
        (B.datum.directions L.C.invariantCut hc ((L.C.invariantCut.cuts E).inter hr))
        (B.datum.invariant (he.twist E)) ⊤)

namespace Auxiliary
variable {L hw hg hc he} (X : L.Auxiliary.{u,x,y} hw hg hc he)
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)

/-- Assemble actual local Lie families on the retained side of every row. -/
def blocks : L.PeelBlocks.{u,x,y} L.C.leviDirections hc he where
  pinning := h.integral.pinning
  inducedPinning i := (hi i).integral.pinning
  remove := X.remove
  inducedRemove := X.induced
  lower N hn R hr :=
    let B := L.lowerModel hw hg hc N R hr
    ⟨B.datum, B.C, B.U, B.normalized.integral.pinning, X.lower N hn R hr⟩

variable (b : RegularParameter π ρ S) {Place : Type*} (P : PlacePartition Place)

/-- The comparisons at all relevant Levis and the nonzero unweighted factor. -/
structure Compares : Prop where
  compatible : ((X.blocks h hi).family b).RemovedCompatible he
  whole : ∀ N, (X.blocks h hi).original b P P.whole N = (X.blocks h hi).expansion b P P.whole N
  removed : ∀ N, (X.blocks h hi).original b P P.remove N = (X.blocks h hi).expansion b P P.remove N
  nonzero : X.remove.value ⊥ ≠ 0

theorem equation (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (hx : X.Compares h hi b P) : L.Equation b :=
  (X.blocks h hi).equation_of_face_model b (fun i => (hi i).standard)
    (fun N _ R hr => (L.lowerModel hw hg hc N R hr).normalized.standard)
    P hf hx.compatible hx.whole hx.removed hx.nonzero

end Auxiliary

theorem standard_of_auxiliary (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    {Place : Type*} (P : PlacePartition Place)
    (ha : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e)
      (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
      (b : IntegralRegularParameter π ρ S),
      ∃ X : L.Auxiliary.{u,x,y} hw hg hc he, X.Compares h hi b.val P) :
    StandardLocalIdentity L p := by
  intro hw hg hc he h hi b
  obtain ⟨X, hx⟩ := ha hw hg hc he h hi b
  exact X.equation h hi b.val P hf hx

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
