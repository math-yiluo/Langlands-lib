import Langlands.Endoscopy.Weighted.PairedFineReconstruction

/-! # Fixed tori and the normalization of paired trace data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {ι X W : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup X] [AddCommGroup W]

namespace CenterPresentation

/-- Restrict the quotient map to the saturation to obtain exactly the torsion subgroup. -/
theorem saturation_index (A : AddSubgroup X) :
    A.relIndex (latticeSaturation A) = Nat.card (AddCommGroup.torsion (X ⧸ A)) := by
  let B := latticeSaturation A
  let f : B →+ X ⧸ A := (QuotientAddGroup.mk' A).comp B.subtype
  have hk : f.ker = A.addSubgroupOf B := by
    ext x
    exact QuotientAddGroup.eq_zero_iff _
  have hr : f.range = AddCommGroup.torsion (X ⧸ A) := by
    ext y
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn, hx⟩ := x.property
      refine ⟨n, hn, ?_⟩
      change n • (QuotientAddGroup.mk x.val : X ⧸ A) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hx
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      rintro ⟨n, hn, hx⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
      exact ⟨⟨x, n, hn, hx⟩, rfl⟩
  rw [← hr, ← AddSubgroup.index_ker, hk]
  rfl

/-- Equations for a fixed torus containing the bottom center with finite index.
In the monodromy application these are the coinvariant relations. -/
structure EllipticRelations (P : CenterPresentation ι X W) where
  equations : AddSubgroup X
  le : equations ≤ P.relations ⊥
  finiteIndex : equations.IsFiniteRelIndex (P.relations ⊥)

namespace EllipticRelations
variable {P : CenterPresentation ι X W} (A : P.EllipticRelations)

def order : ℕ := Nat.card (AddCommGroup.torsion (X ⧸ A.equations))

theorem saturation : latticeSaturation A.equations = latticeSaturation (P.relations ⊥) := by
  refine le_antisymm ?_ (latticeSaturation_le_of_isFiniteRelIndex A.finiteIndex)
  rintro x ⟨n, hn, hx⟩
  exact ⟨n, hn, A.le hx⟩

variable [Module.Free ℤ X] [Module.Finite ℤ X]

theorem component_index :
    (latticeAnnihilator (latticeSaturation (P.relations ⊥))).relIndex
      (latticeAnnihilator A.equations) = A.order := by
  obtain ⟨_, _, _, hi, hj⟩ := annihilatorQuotient X _ _ (le_latticeSaturation A.equations)
    (isFiniteRelIndex_latticeSaturation _)
  rw [← A.saturation, hi, hj, saturation_index]
  rfl

omit [Module.Free ℤ X] in
theorem order_ne_zero : A.order ≠ 0 := by
  rw [order, ← saturation_index]
  exact (isFiniteRelIndex_latticeSaturation _).relIndex_ne_zero

end EllipticRelations
end CenterPresentation

namespace RootInduction.Cuts.Centers
variable [OrderTop ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {G : LeviSpaces ι V} {Γ : Type*} [Group Γ]
  {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I} {h : IsLevi D σ M}
  {C : (trivial h).Cuts ι} (H : C.Centers G) (L : ι)
  (P : CenterPresentation ι D.Y W) (hz : ∀ i, P.center i = C.Z i) (A : P.EllipticRelations)

local notation "V₀" => latticeAnnihilator (latticeSaturation (P.relations ⊥))
local notation "V₁" => latticeAnnihilator (latticeSaturation (P.relations L))

include hz in
private theorem center_base : P.center ⊥ = (originalSystem D σ).center M := by
  rw [hz, Z, C.base]

/-- The component group at the upper face of the interval determines the
refinement used to sum the elliptic lifts. -/
def neutralRefinement : (H.coset.lifts L).Refinement where
  U := V₁
  le := by
    change V₁ ≤ C.Z L
    rw [← hz]
    exact fun _ ht x hx => ht x (le_latticeSaturation (P.relations L) hx)
  finiteIndex := by
    change (V₁).relIndex (C.Z L) ≠ 0
    rw [← hz]
    exact P.components_ne_zero L

/-- The two lower groups coincide for trivial induction. The larger fixed
torus is cut out by the elliptic equations. -/
def traceCenters : (H.coset.lifts L).TraceCenters where
  W := latticeAnnihilator A.equations
  U := V₀
  V := V₀
  original := by
    change V₀ ≤ (originalSystem D σ).center M
    rw [← center_base P hz]
    exact fun _ ht x hx => ht x (le_latticeSaturation (P.relations ⊥) hx)
  stable := by
    change V₀ ≤ (originalSystem D σ).center M
    rw [← center_base P hz]
    exact fun _ ht x hx => ht x (le_latticeSaturation (P.relations ⊥) hx)
  fixed := by
    change (originalSystem D σ).center M ≤ latticeAnnihilator A.equations
    rw [← center_base P hz]
    exact fun _ ht x hx => ht x (A.le hx)
  originalFinite := A.component_index.trans_ne A.order_ne_zero
  stableFinite := A.component_index.trans_ne A.order_ne_zero

omit [OrderTop ι] in
private theorem neutral_le : V₁ ≤ V₀ := by
  rintro _ ht x ⟨n, hn, hx⟩
  exact ht x ⟨n, hn, P.mono bot_le hx⟩

variable (K : AddSubgroup W) (hk : K.relIndex (P.saturatedImage L) ≠ 0)
  (c : ℂˣ) (q d : ℕ) (J fine : Node M → ℂ)

/-- Use the torsion order in the centralizer term and the index of the
common reference lattice in the projected saturated lattice. -/
def normalizedData : H.coset.TraceData L where
  R := H.neutralRefinement L P hz
  Z := H.traceCenters L P hz A
  refines := neutral_le L P
  c := c.val * A.order * K.relIndex (P.saturatedImage L)
  nonzero := mul_ne_zero (mul_ne_zero c.ne_zero (Nat.cast_ne_zero.mpr A.order_ne_zero))
    (Nat.cast_ne_zero.mpr hk)
  coarse _ := c.val * K.relIndex (P.saturatedImage L) * (q : ℂ) ^ (d * (C.face L).roots.val.ncard)
    * J (C.face L).roots
  fine s := fine (H.coset.node L s.1.val)

/-- Coarse coefficients from the ordinary table and fine coefficients from
one specified function on nodes. -/
def normalizedTraces : H.FaceTraces L where
  data := H.normalizedData L P hz A K hk c q d J fine
  nodes := {
    refines := neutral_le L P
    fine := fine
    initial := fun _ => rfl
    coarse := fun R _ => c.val * K.relIndex (P.saturatedImage L) * (q : ℂ) ^ (d * R.val.ncard) * J R }
  bottom := by
    rw [← hz, CenterPresentation.center, dualNeutral_latticeAnnihilator]
    rfl
  upper := by
    rw [← hz, CenterPresentation.center, dualNeutral_latticeAnnihilator]
    rfl

include hk hz in
theorem normalizedTraces_factor :
    (H.normalizedTraces L P hz A K hk c q d J fine).factor P K = c.val := by
  change c.val * (A.order : ℂ) * (K.relIndex (P.saturatedImage L) : ℂ) /
    ((V₀).relIndex (latticeAnnihilator A.equations) : ℂ) / _ = _
  rw [A.component_index, mul_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr A.order_ne_zero),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk)]

include hk hz in
theorem normalizedTraces_ordinary :
    (H.normalizedTraces L P hz A K hk c q d J fine).nodes.Ordinary q d J := by
  intro R _ z
  change c.val * (K.relIndex (P.saturatedImage L) : ℂ) * (q : ℂ) ^ (d * R.val.ncard) * J R =
    c.val * (A.order : ℂ) * (K.relIndex (P.saturatedImage L) : ℂ) * (q : ℂ) ^ (d * R.val.ncard) /
      ((V₀).relIndex (latticeAnnihilator A.equations) : ℂ) * J R
  rw [A.component_index, mul_right_comm c.val (A.order : ℂ),
    mul_right_comm (c.val * _) (A.order : ℂ), mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr A.order_ne_zero)]

end RootInduction.Cuts.Centers

namespace PairedCut.TracePair
open private first_index second_index from Langlands.Endoscopy.Weighted.PairedFineReconstruction
variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

local notation "I" => interval M hd
local notation "S" => splitting M hd he

variable (E : (interval M hd).first.EllipticRelations) (F : (interval M hd).second.EllipticRelations)
  (c : hd.cut.Interval → ℂˣ) (q d : ℕ) (J : Table M) (fine : hd.cut.Interval → Table M)

/-- The two monodromy lattices and the two functions of fine traces may
differ. Only the residual scalar and the reference lattice are shared. -/
def normalized : TracePair (M := M) hd he where
  left L := ((I).centers₁ (S).first (S).complements).normalizedTraces L (I).first
    (I).first_center E ((I).commonLattice L) (first_index L) (c L) q d J.left (fine L).left
  right L := ((I).centers₂ (S).second LinearIsometry.id (S).identity (S).complements).normalizedTraces L
    (I).second (I).second_center F ((I).commonLattice L) (second_index L) (c L) q d J.right (fine L).right

theorem normalized_compatible : (normalized hd he E F c q d J fine).Compatible := by
  intro L
  dsimp only [normalized]
  rw [Cuts.Centers.normalizedTraces_factor, Cuts.Centers.normalizedTraces_factor]

theorem normalized_ordinary : (normalized hd he E F c q d J fine).Ordinary q d J := by
  intro L
  constructor <;> apply Cuts.Centers.normalizedTraces_ordinary

end PairedCut.TracePair
end Langlands.Endoscopy.Weighted
