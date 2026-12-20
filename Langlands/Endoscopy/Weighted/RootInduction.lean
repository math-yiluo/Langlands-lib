import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTowerProof
import Langlands.Endoscopy.Weighted.RegularParameterProof
import Langlands.Endoscopy.Nonstandard.LatticeCoefficient

/-! # Inducing an elliptic Levi parameter in common torus coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative

variable {D : BasedDatum} {Γ : Type*} [Group Γ]

/-- The two actions in an ordinary induction. `σ` acts on the original
datum and `ρ` is the Levi Weyl twist fixing the dual parameter. -/
structure RootInduction (ρ σ : Γ →* D.datum.Aut) (S M : Set D.I) where
  κ : DualTorus D
  levi : IsLevi D σ M
  twist (g : Γ) : ρ g * (σ g)⁻¹ ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' M)
  fixed : κ ∈ (originalSystem D ρ).fixed
  roots (i : D.I) : i ∈ S ↔ i ∈ M ∧ κ (ofAdd (D.datum.coroot i)) = 1
  elliptic : centerIndex ((originalSystem D σ).center M) ((originalSystem D ρ).center S) ≠ 0

namespace RootInduction

variable {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

/-- Trivial datum for the given Levi. -/
def trivial (h : IsLevi D σ M) : RootInduction σ σ M M where
  κ := 1
  levi := h
  twist _ := by rw [mul_inv_cancel]; exact Subgroup.one_mem _
  fixed := Subgroup.one_mem _
  roots _ := ⟨fun hi => ⟨hi, rfl⟩, And.left⟩
  elliptic := by rw [centerIndex, Subgroup.relIndex_self]; decide

variable (E : RootInduction ρ σ S M)

include E

theorem subset : S ⊆ M := fun i hi => ((E.roots i).mp hi).1

theorem weight_twist (g : Γ) :
    (ρ g).weightEquiv * (σ g).weightEquiv⁻¹ ∈ leviWeyl D M := by
  let f := RootPairing.Equiv.weightHom D.datum
  have h : Subgroup.closure (RootPairing.Equiv.reflection D.datum '' M) ≤
      (leviWeyl D M).comap f := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Subgroup.subset_closure ⟨i, hi, (RootPairing.Equiv.reflection_weightEquiv _ i).symm⟩
  have h' : f (ρ g * (σ g)⁻¹) ∈ leviWeyl D M := h (E.twist g)
  rw [map_mul, map_inv] at h'
  exact h'

/-- The endoscopic twist fixes every point of the original fixed Levi centre. -/
theorem center_le : (originalSystem D σ).center M ≤ (originalSystem D ρ).center S := by
  intro z hz
  refine ⟨fun g => ?_, fun i hi => hz.2 i (E.subset hi)⟩
  have aux (a : D.datum.Aut)
      (ha : a ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' M)) :
      dualAction D a z = z := by
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      apply MonoidHom.ext
      intro y
      change z (ofAdd (D.datum.coreflection i y.toAdd)) = z (ofAdd y.toAdd)
      have hc : z (ofAdd (D.datum.coroot i)) = 1 := hz.2 i hi
      rw [RootPairing.coreflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow,
        hc, one_zpow, div_one]
    | one => rfl
    | mul a b _ _ ha hb => rw [map_mul, MulAut.mul_apply, hb, ha]
    | inv a _ ha =>
      rw [map_inv]
      exact (MulEquiv.symm_apply_eq _).mpr ha.symm
  have hs : dualAction D (σ g) z = z := hz.1 g
  rw [← inv_mul_cancel_right (ρ g) (σ g), map_mul, MulAut.mul_apply, hs, aux _ (E.twist g)]

/-- Arthur's quotient of the full coset before the ellipticity test. -/
def parameters : LiftCoset (DualTorus D) where
  s := E.κ
  fixedG := (originalSystem D σ).center Set.univ
  fixedM := (originalSystem D σ).center M
  fixed_le := fun _ h => ⟨h.1, fun i _ => h.2 i (Set.mem_univ i)⟩

def rep (q : E.parameters.Lift) : DualTorus D := E.κ * q.property.choose.val

theorem rep_class (q : E.parameters.Lift) :
    QuotientGroup.mk (E.rep q) = q.val := q.property.choose_spec

theorem rep_mem (q : E.parameters.Lift) : E.rep q ∈ (originalSystem D ρ).center S :=
  Subgroup.mul_mem _ ⟨E.fixed, fun i hi => ((E.roots i).mp hi).2⟩
    (E.center_le q.property.choose.property)

/-- The roots of the induced group. They contain the endoscopic Levi. -/
def node (q : E.parameters.Lift) : Node S :=
  ⟨{i | E.rep q (ofAdd (D.datum.coroot i)) = 1}, fun i hi => (E.rep_mem q).2 i hi⟩

theorem node_inter (q : E.parameters.Lift) : (E.node q).val ∩ M = S := by
  ext i
  constructor
  · rintro ⟨h, hi⟩
    apply (E.roots i).mpr
    have hz : q.property.choose.val (ofAdd (D.datum.coroot i)) = 1 :=
      q.property.choose.property.2 i hi
    change (E.κ * q.property.choose.val) (ofAdd (D.datum.coroot i)) = 1 at h
    rw [MonoidHom.mul_apply, hz, mul_one] at h
    exact ⟨hi, h⟩
  · exact fun hi => ⟨(E.node q).property hi, E.subset hi⟩

theorem node_of_mk (q : E.parameters.Lift) (z : DualTorus D)
    (hz : QuotientGroup.mk z = q.val) :
    (E.node q).val = {i | z (ofAdd (D.datum.coroot i)) = 1} := by
  have h : (E.rep q)⁻¹ * z ∈ (originalSystem D σ).center Set.univ :=
    QuotientGroup.eq.mp ((E.rep_class q).trans hz.symm)
  ext i
  have he : ((E.rep q)⁻¹ * z) (ofAdd (D.datum.coroot i)) = 1 := h.2 i (Set.mem_univ i)
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_eq_one] at he
  exact congrArg (· = (1 : ℂˣ)) he |>.to_iff

/-- Ordinary lift indices with the endoscopic action on every induced centre. -/
def lifts : EndoscopicLifts (DualTorus D) where
  toLiftCoset := E.parameters
  G := E.parameters.fixedG
  M := E.parameters.fixedM
  G_le_M := E.parameters.fixed_le
  fixedG_le := le_rfl
  fixedM_le := le_rfl
  M' := (originalSystem D ρ).center S
  levi_elliptic := E.elliptic
  induced q := (originalSystem D ρ).center (E.node q).val

theorem ambient_le (q : E.parameters.Lift) : E.lifts.G ≤ E.lifts.induced q :=
  fun _ h => ⟨(E.center_le (E.parameters.fixed_le h)).1, fun i _ => h.2 i (Set.mem_univ i)⟩

omit E in
private theorem finite_images {T I : Type*} [CommGroup T] [Finite I]
    (G : Subgroup T) (Z : Set I → Subgroup T) :
    (⋃ R : {R : Set I // centerIndex G (Z R) ≠ 0},
      (↑((Z R.val).map (QuotientGroup.mk' G)) : Set (T ⧸ G))).Finite := by
  let p := QuotientGroup.mk' G
  let J := {R : Set I // centerIndex G (Z R) ≠ 0}
  let X (R : J) : Set (T ⧸ G) := ↑((Z R.val).map p)
  have hx (R : J) : (X R).Finite := by
    have h : Nat.card ((Z R.val).map p) ≠ 0 := by
      rw [← Subgroup.relIndex_ker, show p.ker = G from QuotientGroup.ker_mk' _]
      exact R.property
    exact Nat.finite_of_card_ne_zero h
  exact Set.finite_iUnion hx

/-- Each elliptic parameter belongs to a finite image of a fixed centre
in the quotient. There are only finitely many possible root subsets. -/
instance finite : Finite E.lifts.inducedElliptic := by
  obtain ⟨X, hX, h⟩ : ∃ X : Set (DualTorus D ⧸ E.parameters.fixedG), X.Finite ∧
      ∀ q : E.lifts.inducedElliptic, q.val.val ∈ X := by
    refine ⟨_, finite_images E.parameters.fixedG (originalSystem D ρ).center, fun q => ?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨(E.node q.val).val, q.property⟩, ?_⟩
    exact ⟨E.rep q.val, ⟨(E.rep_mem q.val).1, fun _ hi => hi⟩, E.rep_class q.val⟩
  let := hX.to_subtype
  exact Finite.of_injective (fun q => (⟨q.val.val, h q⟩ : X))
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun y : X => y.val) he)))

instance fintype : Fintype E.lifts.inducedElliptic := Fintype.ofFinite _

variable [Finite Γ] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}

/-- Pass to the original Levi orbit of the same toral point. -/
def image : RegularParameter π ρ S → RegularParameter π σ M :=
  RegularParameter.project E.subset E.levi.2 E.weight_twist

theorem projects : IsParameterProjection (E.image (π := π)) :=
  RegularParameter.isParameterProjection_project E.subset E.levi.2 E.weight_twist

end RootInduction
end Langlands.Endoscopy.Weighted
