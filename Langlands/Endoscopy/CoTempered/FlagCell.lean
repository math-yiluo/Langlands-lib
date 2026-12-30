import Langlands.Endoscopy.CoTempered.FlagBlocks
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness

/-! # The rational open cell for the reordering of a marked diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining SelfDualBlocks BlockOrders
open private entry_zero entry_one from Langlands.Endoscopy.CoTempered.FlagBlocks
universe u v w
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]

variable (B : FlagTorus a j labels ρ) (e : Fin k → ℝ)

/-- The rational parabolic for the coarse order, with all equal
exponents grouped together. -/
def coarseParabolic : Subgroup (rationalPoints G) :=
  (Dynamic.parabolic (B.scale e 1 0)).rationalPoints

/-- The contracting group of the inverse coarse direction. -/
def coarseOpposite : Subgroup (rationalPoints G) :=
  (Dynamic.unipotent (B.scale e (-1) 0)).rationalPoints

local notation "R₀" => CommRingCat.of F
local notation "T₁" => Over.mk (𝟙 (Spec (R₀)))

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [Mono ρ.hom.hom] [IsAffine M.X.left]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coarse_test (hc : IsClosedSubgroup ρ) (x : rationalPoints G) :
    x ∈ B.coarseParabolic e ↔ IsUpper (coarse (exponent labels e)) (ρ.rationalMatrix x).val := by
  change x ∈ (Dynamic.parabolic (B.scale e 1 0)).carrier (T₁) ↔ _
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ ρ hc, SubgroupFunctor.mem_comap,
    B.diagonal_scale, GeneralLinear.parabolic_diagonalCocharacter, GeneralLinear.mem_blockParabolic]
  simp only [one_mul, zero_mul, add_zero, neg_lt_neg_iff]
  exact ⟨fun h i j hij => (entry_zero ρ x i j).mp (h i j hij),
    fun h i j hij => (entry_zero ρ x i j).mpr (h i j hij)⟩

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [Mono ρ.hom.hom] [IsAffine M.X.left]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem opposite_test (hc : IsClosedSubgroup ρ) (x : rationalPoints G) :
    x ∈ B.coarseOpposite e ↔ IsLower (coarse (exponent labels e)) (ρ.rationalMatrix x).val ∧
      IsUnitDiagonal (coarse (exponent labels e)) (ρ.rationalMatrix x).val := by
  change x ∈ (Dynamic.unipotent (B.scale e (-1) 0)).carrier (T₁) ↔ _
  rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ ρ hc, SubgroupFunctor.mem_comap,
    B.diagonal_scale, GeneralLinear.unipotent_diagonalCocharacter, GeneralLinear.mem_blockUnipotent]
  simp only [neg_one_mul, zero_mul, add_zero, neg_neg]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_,fun i j hij => (entry_one ρ x i j).mp (h i j hij.le)⟩
    have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    exact ((entry_one ρ x i j).mp (h i j hij.le)).trans (Matrix.one_apply_ne hn)
  · rintro ⟨lo,di⟩ i j hij
    apply (entry_one ρ x i j).mpr
    rcases hij.eq_or_lt with he|ht
    · exact di i j he
    have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ ht
    exact (lo i j ht).trans (Matrix.one_apply_ne hn).symm

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining SelfDualBlocks BlockOrders
universe u v w
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}
  {G : GroupScheme (Spec (CommRingCat.of K.Carrier))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of K.Carrier))}
  {M : GroupScheme (Spec (CommRingCat.of K.Carrier))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
local notation "x₀" => exponent labels e
local notation "q₀" => coarse (x₀)
local notation "a₀" => wings labels

/-- The fine and reordered radicals come from the actual source and target
of the first normalized integral. Only the coarse basis has to be ordered. -/
theorem reorderingFlags (hb : Antitone (x₀))
    (cell : CellCriteria.FactorClosed ρ.rationalMatrix.range ((shape (q₀)).parabolic K.Carrier)
      ((shape (q₀)).oppositeUnipotentSubgroup K.Carrier)) :
    ReorderingFlags.{u,u} H.diagram.reorder.change.w (B.coarseParabolic e) (B.coarseOpposite e) := by
  have := hG.connectedSpace
  have : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of K.Carrier)).X.hom :=
    GeneralLinear.smoothStatement (Fin N) _
  have hc : IsClosedSubgroup ρ := HomImage.isClosedSubgroup_of_mono ρ
  have h₂ := D.blocks hG π C (FlagRanks.Pair.sorted labels e pos inj).source
  have h₁ := D.blocks hG π C (FlagRanks.Pair.middle labels e pos inj).source
  refine ⟨p,inferInstance,K,N,ρ.rationalMatrix,q₀,BlockOrders.sorted x₀ a₀,
    BlockOrders.middle x₀ a₀,x₀,a₀,ρ.isClosedEmbedding_rationalMatrix hc,coarse_mono x₀ hb,
    fun i j => (coarse_le x₀ i j).mp,fun i j => (sorted_lt x₀ a₀ (fun i => (labels i).bounds) i j).mpr,
    fun i j hij => ((middle_lt x₀ a₀ i j).mp hij).imp_right And.right,cell,?_,?_,h₂.radical,?_⟩
  · intro x
    exact (B.coarse_test e hc x).trans (mem_parabolic_iff K.Carrier (coarse_mono x₀ hb) _).symm
  · intro x
    exact (B.opposite_test e hc x).trans
      (mem_oppositeUnipotentSubgroup_iff K.Carrier (coarse_mono x₀ hb) _).symm
  · intro x
    rw [show H.diagram.reorder.change.w.rep = (1 : rationalPoints G) from rfl,
      one_mul, inv_one, mul_one]
    exact h₁.radical x

/-- The split form case, allowing a determinant restriction containing
both coarse radicals. -/
theorem formFlags (hb : Antitone (x₀)) {J : GeneralLinear N K.Carrier}
    {L : Subgroup (GeneralLinear N K.Carrier)}
    (rev : IsReversing (q₀) J)
    (fixed : ∀ g, g ∈ ρ.rationalMatrix.range ↔ SelfDualBlocks.twist J g = g ∧ g ∈ L)
    (upper : (shape (q₀)).unipotentSubgroup K.Carrier ≤ L)
    (lower : (shape (q₀)).oppositeUnipotentSubgroup K.Carrier ≤ L) :
    ReorderingFlags.{u,u} H.diagram.reorder.change.w (B.coarseParabolic e) (B.coarseOpposite e) :=
  H.reorderingFlags hb (IsFormGroup.factorClosed_cell (J := J) (C := L)
    ⟨coarse_mono x₀ hb,rev,fixed,upper,lower⟩)

private theorem fixes_factor {L : Type*} [Group L] {U V : Subgroup L}
    (dis : U ⊓ V = ⊥) (θ : L →* L)
    (hu : ∀ x ∈ U, θ x ∈ U) (hv : ∀ y ∈ V, θ y ∈ V)
    {x y : L} (hx : x ∈ U) (hy : y ∈ V) (he : θ (x*y) = x*y) : θ x = x := by
  let A : Subgroup L :=
    { carrier := {g | θ g = g}
      one_mem' := map_one θ
      mul_mem' := fun {a b} ha hb => (map_mul θ a b).trans (congrArg₂ (· * ·) ha hb)
      inv_mem' := fun {a} ha => (map_inv θ a).trans (congrArg Inv.inv ha) }
  have h : CellCriteria.FactorClosed A U V :=
    CellCriteria.factorClosed_of_fixed θ ⊤ (fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩)
      hu hv dis le_top
  exact h x hx y hy he

/-- A ground-field form together with commuting scalar actions. The
scalars act within each coarse block, as in restriction of scalars. -/
theorem centralizerFlags (hb : Antitone (x₀)) {J : GeneralLinear N K.Carrier}
    (rev : IsReversing (q₀) J) (Z : Set (GeneralLinear N K.Carrier))
    (blocks : ∀ z ∈ Z, z ∈ (shape (q₀)).leviSubgroup K.Carrier)
    (range : ∀ g, g ∈ ρ.rationalMatrix.range ↔ SelfDualBlocks.twist J g = g ∧
      ∀ z ∈ Z, z * g = g * z) :
    ReorderingFlags.{u,u} H.diagram.reorder.change.w (B.coarseParabolic e) (B.coarseOpposite e) := by
  apply H.reorderingFlags hb
  intro x hx y hy hxy
  have mono := coarse_mono x₀ hb
  have dis := parabolic_inf_oppositeUnipotentSubgroup K.Carrier mono
  obtain ⟨hf, hc⟩ := (range _).mp hxy
  refine (range x).mpr ⟨fixes_factor dis (SelfDualBlocks.twist J)
    (fun _ h => twist_mem_parabolic mono rev h)
    (fun _ h => twist_mem_oppositeUnipotentSubgroup mono rev h) hx hy hf, ?_⟩
  intro z hz
  have hm := blocks z hz
  have hp := (shape (q₀)).generalSemidirectDecomposition.levi_le hm
  have hn := (shape (q₀)).leviSubgroup_le_normalizer_oppositeUnipotentSubgroup K.Carrier hm
  have he : MulAut.conj z (x * y) = x * y := by
    rw [MulAut.conj_apply, hc z hz, mul_inv_cancel_right]
  have h := fixes_factor dis (MulAut.conj z).toMonoidHom
    (fun a ha => mul_mem (mul_mem hp ha) (inv_mem hp))
    (fun b hb' => (Subgroup.mem_normalizer_iff.mp hn b).mp hb') hx hy he
  change z * x * z⁻¹ = x at h
  exact (mul_inv_eq_iff_eq_mul.mp h)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
