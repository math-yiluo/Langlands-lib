import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberSlices
import Langlands.Representation.RealReductive.SmoothInductionTopology
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Projections of smooth induction onto flag components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent

open Langlands.RealReductive _root_.Topology
open scoped Classical

universe u v b
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B P : ParabolicPair R}

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "γ" => R.coverOneParameter (MonoidHom.id G)

variable (k : G) (i : G ⧸ flagSubgroup P)

/-- Indicator of a flag class after left translation by the inverse cell representative. -/
def weight (x : G) : ℂ := if QuotientGroup.mk (k⁻¹ * x) = i then 1 else 0

theorem continuous_weight : Continuous (weight k i) := by
  let : DiscreteTopology (G ⧸ flagSubgroup P) := QuotientGroup.discreteTopology
    (Subgroup.isOpen_mono le_sup_left R.isOpen_connectedComponentOfOne)
  exact (continuous_of_discreteTopology (f := fun j => if j = i then (1 : ℂ) else 0)).comp
    (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))

theorem weight_right (x y : G) (hy : y ∈ flagSubgroup P) :
    weight k i (x * y) = weight k i x := by
  have he : (QuotientGroup.mk (k⁻¹ * x) : G ⧸ flagSubgroup P) = QuotientGroup.mk (k⁻¹ * (x * y)) := by
    apply QuotientGroup.eq.mpr
    rwa [← mul_assoc k⁻¹, inv_mul_cancel_left]
  unfold weight
  rw [← he]

theorem weight_left (x y : G) (hy : y ∈ H) : weight k i (y * x) = weight k i x := by
  have ha := (compactCartanIdentityComponent R).1.conj_mem' y hy x
  rw [show y * x = x * (x⁻¹ * y * x) by group]
  exact weight_right k i x _ (Subgroup.mem_sup_left ha)

private theorem weight_flow (x : G) (X : R.lieAlgebra) (t : ℝ) :
    weight k i (x * γ X (Multiplicative.ofAdd t)) = weight k i x := by
  apply weight_right
  rw [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
  exact Subgroup.mem_sup_left (R.exp_mem_connectedComponentOfOne _)

variable {V : Type b} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

private theorem smooth_weight {f : G → V} (hf : IsSmoothAlong γ f) :
    IsSmoothAlong γ (fun x => weight k i x • f x) := by
  obtain ⟨D,hD,hc,hd⟩ := hf
  refine ⟨fun w x => weight k i x • D w x, by simp only [hD],
    fun w => (continuous_weight k i).smul (hc w), ?_⟩
  intro X w g
  simp only [weight_flow]
  exact (hd X w g).const_smul _

private theorem word_weight (f : G → V) (w : List R.lieAlgebra) (g : G) :
    iteratedRightDerivative γ w (fun x => weight k i x • f x) g =
      weight k i g • iteratedRightDerivative γ w f g := by
  induction w generalizing g with
  | nil => rfl
  | cons X w ih =>
    simp only [iteratedRightDerivative, rightDerivative, ih, weight_flow]
    exact deriv_const_smul_field _ _

variable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
local notation "S" => P.normalizedInductionSmooth σ ν

/-- Keep the part of a smooth section on one translated flag class. -/
def projection : S →ₗ[ℂ] S where
  toFun F := ⟨fun g => weight k i g • F.val g, by
    refine ⟨smooth_weight k i F.property.1, ?_⟩
    intro g m X n
    have hm : (m : G) ∈ flagSubgroup P := Subgroup.mem_sup_right m.property
    have ha : P.coverA (MonoidHom.id G) X ∈ flagSubgroup P := by
      rw [P.coverA_id]
      exact Subgroup.mem_sup_left (R.exp_mem_connectedComponentOfOne _)
    have hn : (n : G) ∈ flagSubgroup P := Subgroup.mem_sup_left
      (P.nilradicalSubgroup_le_component ((le_of_eq P.coverN_id) n.property))
    dsimp only
    rw [weight_right _ _ _ _ hn, weight_right _ _ _ _ ha, weight_right _ _ _ _ hm,
      F.property.2 g m X n, map_smul]
    exact smul_comm _ _ _⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm _ _ _)

theorem projection_apply (F : S) (x : G) :
    (projection k i σ ν F).val x = weight k i x • F.val x := rfl

theorem continuous_projection (hσ : σ.IsUnitary) :
    Continuous[P.smoothInductionTopology σ ν, P.smoothInductionTopology σ ν]
      (projection k i σ ν) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  apply (P.continuous_smoothInduction_iff_joint σ ν hσ).mpr
  intro w
  have hc := (P.continuous_smoothInduction_iff_joint σ ν hσ (f := id)).mp continuous_id w
  change Continuous (fun p : S × G =>
    iteratedRightDerivative γ w (fun x => weight k i x • p.1.val x) p.2)
  simp only [word_weight]
  exact ((continuous_weight k i).comp continuous_snd).smul hc

theorem projection_translate {a : G} (ha : a ∈ H) (F : S) :
    projection k i σ ν (Ind P σ ν a F) = Ind P σ ν a (projection k i σ ν F) := by
  apply Subtype.ext
  funext g
  change weight k i g • F.val (a⁻¹ * g) = weight k i (a⁻¹ * g) • F.val (a⁻¹ * g)
  rw [weight_left _ _ _ _ ((H).inv_mem ha)]

theorem sum_projection [Fintype (G ⧸ flagSubgroup P)] (F : S) :
    ∑ j : G ⧸ flagSubgroup P, projection k j σ ν F = F := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [projection_apply, weight, ite_smul, one_smul, zero_smul]
  simp

variable {U : Subgroup G} {χ : U →* ℂˣ} {k}

theorem subgroup_le_component (h : GenericPosition B χ k) : U ≤ H := by
  intro n hn
  have ha := B.nilradicalSubgroup_le_component ((h.mem_iff n).mp hn)
  have he := (compactCartanIdentityComponent R).1.conj_mem _ ha k
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using he

section Pieces

variable (δ : HilbertRepresentation.{v,b} B.oppositePair.zeroLeviSubgroup)
  {z : G} {ν ν' : B.oppositePair.ComplexDual}
local notation "D" => B.oppositePair.normalizedInductionSmooth δ
local notation "proj" => projection (P := B.oppositePair)

theorem projection_slice (h : GenericPosition B χ k) (s : B.StandardFace P.oppositePair)
    (j : G ⧸ flagSubgroup B) (hk : z ∈ R.maximalCompact) (hp : z ∈ B.parabolicSubgroup)
    (hj : QuotientGroup.mk z = j) (F : D ν) (F' : D ν')
    (hm : ∀ (x : G) (y : P.zeroLeviSubgroup), y ∈ (innerPair h.minimal s).inducingSubgroup →
      F.val x = F'.val x → F.val (x * (y : G)) = F'.val (x * (y : G)))
    (hs : ∀ n : U, F.val ((n : G)⁻¹ * (k * z)) = F'.val ((n : G)⁻¹ * (k * z)))
    (n : U) (m : P.zeroLeviSubgroup) :
    (proj k j δ ν F).val ((n : G)⁻¹ * k * (m : G)) =
      (proj k j δ ν' F').val ((n : G)⁻¹ * k * (m : G)) := by
  have hc (x y : G) (hy : y ∈ B.zeroLeviSubgroup) (he : F.val x = F'.val x) :
      F.val (x * y) = F'.val (x * y) := by
    rw [ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property x y hy,
      ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F'.property x y hy, he]
  rw [projection_apply, projection_apply, mul_assoc, weight_left _ _ _ _
    ((H).inv_mem (subgroup_le_component h n.property))]
  by_cases e : (QuotientGroup.mk (m : G) : G ⧸ flagSubgroup B) = j
  · congr 1
    rw [← mul_assoc]
    exact agree_on_class h s hk hp
      (ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property)
      (ParabolicPair.continuous_of_mem_normalizedInductionSmooth F'.property)
      hc hm hs n m (hj.trans e.symm)
  · have hz : weight (P := B.oppositePair) k j (k * (m : G)) = 0 := by
      unfold weight
      rw [inv_mul_cancel_left]
      split
      · rename_i he
        exact (e he).elim
      · rfl
    rw [hz, zero_smul, zero_smul]

variable [MeasurableSpace G] [BorelSpace G]

/-- Split a family of intertwiners that acts pointwise on Levi restrictions
into finitely many continuous maps, each controlled by one generic slice. -/
theorem exists_pieces (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (c : JacquetCell U) (h : GenericPosition B χ c.long) (s : B.StandardFace P.oppositePair)
    (hδ : δ.IsUnitary) (q : P.ComplexDual → B.oppositePair.ComplexDual)
    (T : ∀ x : P.ComplexDual, D (q x) →ₗ[ℂ] P.normalizedInductionSmooth σ x)
    (hT : ∀ x (g : G) (F : D (q x)),
      T x (Ind B.oppositePair δ (q x) g F) = Ind P σ x g (T x F))
    (ht : ∀ x, Continuous[B.oppositePair.smoothInductionTopology δ (q x),
      P.smoothInductionTopology σ x] (T x))
    (hm : ∀ x x' (F : D (q x)) (F' : D (q x')) (g : G) (y : P.zeroLeviSubgroup),
      y ∈ (innerPair h.minimal s).inducingSubgroup → F.val g = F'.val g →
        F.val (g * (y : G)) = F'.val (g * (y : G)))
    (hl : ∀ x x' (F : D (q x)) (F' : D (q x')) (g : G),
      (∀ m : P.zeroLeviSubgroup, F.val (g * (m : G)) = F'.val (g * (m : G))) →
        (T x F).val g = (T x' F').val g) :
    ∃ (r : ℕ) (c₀ : Fin r → JacquetCell U)
      (L : Fin r → ∀ x : P.ComplexDual, D (q x) →ₗ[ℂ] P.normalizedInductionSmooth σ x),
      (∀ j, GenericCell B B.oppositePair (c₀ j) χ) ∧
      (∀ x F, T x F = ∑ j, L j x F) ∧
      (∀ j x (a : U) (F : D (q x)),
        L j x (Ind B.oppositePair δ (q x) a F) = Ind P σ x a (L j x F)) ∧
      (∀ j x, Continuous[B.oppositePair.smoothInductionTopology δ (q x),
        P.smoothInductionTopology σ x] (L j x)) ∧
      (∀ j x x' (F : D (q x)) (F' : D (q x')),
        (∀ n : (c₀ j).domain, F.val (n.val⁻¹ * (c₀ j).long) = F'.val (n.val⁻¹ * (c₀ j).long)) →
          ∀ n : c.domain, (L j x F).val (n.val⁻¹ * c.long) = (L j x' F').val (n.val⁻¹ * c.long)) := by
  let I := G ⧸ flagSubgroup B.oppositePair
  let : Finite I := finite_classes B.oppositePair
  let : Fintype I := Fintype.ofFinite _
  let r := Fintype.card I
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  choose z hk hp hz using class_representative h.minimal
  let c₀ := fun j => sliceCell (h.mul_chamber_stabilizer (hk (e j)) (hp (e j)))
  let L := fun j (x : P.ComplexDual) => (T x).comp (proj c.long (e j) δ (q x))
  refine ⟨r,c₀,L, fun _ => generic_sliceCell _,?_,?_,?_,?_⟩
  · intro x F
    change T x F = ∑ j, T x (proj c.long (e j) δ (q x) F)
    rw [← map_sum, e.sum_comp (fun j => proj c.long j δ (q x) F)]
    congr 1
    exact (sum_projection (P := B.oppositePair) c.long δ (q x) F).symm
  · intro j x a F
    simp only [L, LinearMap.comp_apply,
      projection_translate _ _ _ _ (subgroup_le_component h a.property), hT]
  · intro j x
    let : TopologicalSpace ↥(D (q x)) := B.oppositePair.smoothInductionTopology δ (q x)
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
    exact (ht x).comp (continuous_projection (P := B.oppositePair) c.long (e j) δ (q x) hδ)
  · intro j x x' F F' hs n
    exact hl x x' _ _ _ (projection_slice δ h s (e j) (hk _) (hp _) (hz _) F F' (hm _ _ F F')
      hs ⟨n.val,c.le n.property⟩)

end Pieces

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent
