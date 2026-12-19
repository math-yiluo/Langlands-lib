import Langlands.Endoscopy.Generic.Factorization
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Group

/-! # Construction of the endoscopic extension through the connected centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Parameter
universe u

namespace TemperedParameter
variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    (P : TemperedParameter k W) (x : P.centralizer)

private def comm : Subgroup (ComplexGL P.L.n) :=
  P.L.dual ⊓ Subgroup.centralizer {x.val}

private theorem comm_set : (P.comm x : Set (ComplexGL P.L.n)) =
    {g | g ∈ P.L.dual ∧ g * x.val = x.val * g} := by
  ext g
  simp [comm, Subgroup.mem_centralizer_iff, eq_comm]

private def H : Subgroup (ComplexGL P.L.n) :=
  (Subgroup.connectedComponentOfOne (P.comm x)).map (P.comm x).subtype

private theorem H_set : (P.H x : Set (ComplexGL P.L.n)) = P.endoscopicDual x := by
  unfold endoscopicDual
  rw [← P.comm_set x, connectedComponentIn_eq_image ((P.comm x).one_mem)]
  rfl

private theorem H_sub {g : ComplexGL P.L.n} (hg : g ∈ P.H x) :
    g ∈ P.L.dual ∧ g * x.val = x.val * g := by
  change g ∈ (P.H x : Set _) at hg
  rw [P.H_set] at hg
  exact connectedComponentIn_subset {z | z ∈ P.L.dual ∧ z * x.val = x.val * z} 1 hg

private theorem commute_x (a : LSource k W) : Commute (P.φ.val a) x.val :=
  (Subgroup.mem_centralizer_iff.mp x.property.2) _ ⟨a, rfl⟩

private theorem conj_mem (a : LSource k W) {y : ComplexGL P.L.n} (hy : y ∈ P.H x) :
    P.φ.val a * y * (P.φ.val a)⁻¹ ∈ P.H x := by
  let f := fun z : ComplexGL P.L.n => P.φ.val a * z * (P.φ.val a)⁻¹
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hi : IsPreconnected (f '' (P.H x : Set _)) := by
    refine IsPreconnected.image ?_ f hc.continuousOn
    rw [P.H_set]
    exact isPreconnected_connectedComponentIn
  have hone : 1 ∈ f '' (P.H x : Set _) := ⟨1, (P.H x).one_mem, by simp [f]⟩
  change f y ∈ (P.H x : Set _)
  rw [P.H_set]
  refine hi.subset_connectedComponentIn hone ?_ ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz₁,hz₂⟩ := P.H_sub x hz
  constructor
  · have h := P.L.group.mul_mem (P.L.group.mul_mem (P.overWeil a)
      (show (z, (1 : W)) ∈ P.L.group from hz₁)) (P.L.group.inv_mem (P.overWeil a))
    change (f z, (1 : W)) ∈ P.L.group
    simpa [f, Prod.mk_mul_mk] using h
  · have h := P.commute_x x a
    exact ((h.mul_left (show Commute z x.val from hz₂)).mul_left h.inv_left).eq

private theorem dcont (i j : Fin 2) (hij : i ≠ j) :
    Continuous fun z : ℂ => P.φ.val (deligneIn k W (Matrix.SpecialLinearGroup.transvection hij z)) := by
  have hv : Continuous fun z : ℂ =>
      (P.φ.val (deligneIn k W (Matrix.SpecialLinearGroup.transvection hij z))).val := by
    apply continuous_matrix
    intro a b
    obtain ⟨p,hp⟩ := P.φ.property.2.2 a b
    simp_rw [hp]
    apply (MvPolynomial.continuous_eval p).comp
    apply continuous_pi
    rintro ⟨r,s⟩
    simp [entries, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply]
    split_ifs <;> fun_prop
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  simp_rw [← map_inv, Matrix.SpecialLinearGroup.transvection_inv]
  exact hv.comp continuous_neg

private theorem deligne_mem (d : SL₂) : P.φ.val (deligneIn k W d) ∈ P.H x := by
  refine Matrix.SL2.transvection_induction
    (fun g => P.φ.val (deligneIn k W g) ∈ P.H x) ?_ ?_ d
  · intro i j hij c
    change P.φ.val _ ∈ (P.H x : Set _)
    rw [P.H_set]
    refine (isPreconnected_range (P.dcont i j hij)).subset_connectedComponentIn
      ⟨0, by simp⟩ ?_ ⟨c, rfl⟩
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, (P.commute_x x _).eq⟩
    have h := P.overWeil (deligneIn k W (Matrix.SpecialLinearGroup.transvection hij z))
    have hd (a : SL₂) : weilProj k W (deligneIn k W a) = 1 := by cases k <;> rfl
    rw [hd] at h
    exact h
  · intro g g' hg hg'
    rw [map_mul, map_mul]
    exact (P.H x).mul_mem hg hg'

private def extensionGroup : Subgroup (ComplexGL P.L.n × W) where
  carrier := {g | ∃ a : LSource k W, ∃ y ∈ P.H x, g = (y * P.φ.val a, weilProj k W a)}
  one_mem' := ⟨1, 1, (P.H x).one_mem, by simp; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, y, hy, rfl⟩ ⟨b, z, hz, rfl⟩
    refine ⟨a * b, y * (P.φ.val a * z * (P.φ.val a)⁻¹),
      (P.H x).mul_mem hy (P.conj_mem x a hz), ?_⟩
    rw [map_mul, map_mul, Prod.mk_mul_mk]
    congr 1
    group
  inv_mem' := by
    rintro _ ⟨a, y, hy, rfl⟩
    refine ⟨a⁻¹, _, P.conj_mem x a⁻¹ ((P.H x).inv_mem hy), ?_⟩
    rw [map_inv, map_inv]
    ext1
    · change (y * P.φ.val a)⁻¹ = _
      simp [mul_assoc]
    · rfl

private theorem extension_le : P.extensionGroup x ≤ P.L.group := by
  rintro _ ⟨a, y, hy, rfl⟩
  have h : (y, (1 : W)) ∈ P.L.group := (P.H_sub x hy).1
  simpa [Prod.mk_mul_mk] using P.L.group.mul_mem h (P.overWeil a)

private theorem fiber : (fun g => (g, (1 : W))) ⁻¹'
    (P.extensionGroup x : Set (ComplexGL P.L.n × W)) = P.endoscopicDual x := by
  rw [← P.H_set]
  ext g
  constructor
  · rintro ⟨a, y, hy, ha⟩
    obtain ⟨hg, hw⟩ := Prod.mk.inj ha
    have hd : ∃ d : SL₂, a = deligneIn k W d := by
      cases k with
      | archimedean => exact ⟨1, hw.symm⟩
      | nonarchimedean => exact ⟨a.2, Prod.ext hw.symm rfl⟩
    obtain ⟨d, rfl⟩ := hd
    rw [hg]
    exact (P.H x).mul_mem hy (P.deligne_mem x d)
  · intro hg
    exact ⟨1, g, hg, by simp⟩

private def lowerL : MatrixLGroup W where
  n := P.L.n
  group := P.extensionGroup x
  connected := by
    rw [P.fiber]
    exact isConnected_connectedComponentIn_iff.mpr ⟨P.L.dual.one_mem, by simp⟩

private def lowerP : TemperedParameter k W where
  L := P.lowerL x
  φ := P.φ
  tempered := P.tempered
  overWeil a := ⟨a, 1, (P.H x).one_mem, by rw [one_mul]; rfl⟩

private def makeFactor (hs : Module.End.IsSemisimple (Matrix.toLin' x.val.val)) :
    P.Factorization x where
  semisimple := hs
  lower := P.lowerP x
  ξ := Subgroup.inclusion (P.extension_le x)
  injective := Subgroup.inclusion_injective _
  continuous := continuous_subtype_val.subtype_mk _
  overWeil _ := rfl
  image := by
    rw [← P.fiber]
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · exact fun hg => ⟨⟨g, hg⟩, rfl⟩
  factors := rfl

end TemperedParameter

theorem factorization : FactorizationStatement.{u} := by
  intro k W _ _ P x hs
  refine ⟨P.makeFactor x hs, ?_⟩
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, y, hy, h⟩ := z.property
    refine ⟨a, ⟨y, (P.H_sub x hy).1⟩, (P.H_set x) ▸ hy, ?_⟩
    apply Subtype.ext
    change z.val = (y, (1 : W)) * (P.φ.val a, weilProj k W a)
    rw [Prod.mk_mul_mk, one_mul]
    exact h
  · rintro ⟨a, y, hy, rfl⟩
    rw [← P.H_set] at hy
    refine ⟨⟨_, a, y.val, hy, ?_⟩, rfl⟩
    change (y.val, (1 : W)) * (P.φ.val a, weilProj k W a) = _
    rw [Prod.mk_mul_mk, one_mul]

end Langlands.Endoscopy.Generic
