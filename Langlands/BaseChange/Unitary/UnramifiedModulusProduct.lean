import Langlands.BaseChange.Unitary.UnramifiedRadicalModulus
import Langlands.BaseChange.Unitary.UnramifiedBorelModelFacts
import Langlands.BaseChange.Unitary.UnramifiedRadicalDecomposition
import Langlands.BaseChange.Unitary.PrincipalSeriesCellModulus
import Langlands.HarmonicAnalysis.ClosedSubgroupProductModulus
import Langlands.Representation.Aubert.General.Conjugation

/-! # The simple retraction and the torus modulus -/

noncomputable section

open AlgebraicGeometry Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData Langlands.Group.RelativeWeyl

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

theorem RationalBorelModel.t2 (M : RationalBorelModel k B) : T2Space G := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let : T2Space k := BruhatTits.localField_t2Space k
  let : T2Space (rationalPoints M.group) := rationalPoint_t2Space k M.group
  exact M.topology.homeomorph.symm.isEmbedding.t2Space

namespace ModulusProduct

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] {s : B.WeylRepresentative}
  {i : Fin R.count}

/-- The factor left after removing the simple projection is in the cell radical. -/
theorem split (hd : UnramifiedRadicalDecomposition R M D) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) :
    ∃ e : B.cellRadical s.element × B.intertwiningRadical s ≃ₜ B.borel.U,
      ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹ := by
  obtain ⟨⟨ρ, hcont, hid, hker, _⟩, _⟩ := hd.2 i hi s hs
  let I : B.intertwiningRadical s → B.borel.U := fun c => ⟨c, c.property.1⟩
  let A : B.cellRadical s.element → B.borel.U := fun a => ⟨a, a.property.1⟩
  have hI (c) : ρ (I c) = c := Subtype.ext (hid c)
  have hA (a) : ρ (A a) = 1 := (hker _).mpr ((B.mem_cellRadical _ _).mp a.property).2
  have hmem (x : B.borel.U) : ((x * (I (ρ x))⁻¹ : B.borel.U) : G) ∈ B.cellRadical s.element := by
    rw [B.mem_cellRadical]
    refine ⟨(x * (I (ρ x))⁻¹).property, (hker _).mp ?_⟩
    rw [map_mul, map_inv, hI, mul_inv_cancel]
  let E (p : B.cellRadical s.element × B.intertwiningRadical s) := A p.1 * (I p.2)⁻¹
  let F (x : B.borel.U) : B.cellRadical s.element × B.intertwiningRadical s :=
    (⟨_, hmem x⟩, (ρ x)⁻¹)
  have hIE (p) : ρ (E p) = (p.2)⁻¹ := by unfold E; rw [map_mul, map_inv, hA, hI, one_mul]
  have hFE : Function.LeftInverse F E := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      change ((E p * (I (ρ (E p)))⁻¹ : B.borel.U) : G) = _
      rw [hIE]
      simp only [E, I, A, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, inv_mul_cancel_right]
    · exact (congrArg Inv.inv (hIE p)).trans (inv_inv _)
  have hEF : Function.RightInverse F E := by
    intro x
    apply Subtype.ext
    change ((x : G) * (ρ x : G)⁻¹) * ((ρ x)⁻¹ : B.intertwiningRadical s)⁻¹ = (x : G)
    rw [inv_inv, inv_mul_cancel_right]
  have cE : Continuous E := by unfold E A I; fun_prop
  have cF : Continuous F := by unfold F I; fun_prop
  exact ⟨⟨⟨E, F, hFE, hEF⟩, cE, cF⟩, fun _ => rfl⟩

theorem modulus (hd : UnramifiedRadicalDecomposition R M D) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (m : B.borel.M) :
    (B.borel.modulus m : ℝ≥0) = (B.cellModulus s.element m : ℝ≥0) *
      (B.radicalModulus D.normalizes_opposite s m : ℝ≥0) := by
  have := M.t2
  have := M.secondCountable
  obtain ⟨e, he⟩ := split hd hi hs
  exact HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition B.borel.closed_U
    (B.isClosed_cellRadical _) (B.isClosed_intertwiningRadical s) inf_le_left inf_le_left
    B.borel.normalizes (B.le_normalizer_cellRadical s.element)
    (le_normalizer_intertwiningRadical D.normalizes_opposite s)
    (D.radical_unimodular B.borel.closed_U le_rfl) e he m

/-- The simple reflection preserves the kernel factor in the modulus. -/
theorem cell_invariant (D : RationalRootModel M R) (hs : s.classOf * s.classOf = 1)
    (m : B.borel.M) : B.cellModulus s.element (B.leviConj s.element m) = B.cellModulus s.element m := by
  let n : B.WeylRepresentative := ⟨1, B.level.subgroup.one_mem⟩
  let t : B.WeylRepresentative := ⟨s.element * s.element, B.level.subgroup.mul_mem s.mem_level s.mem_level⟩
  have ht : n.classOf = t.classOf := by
    change (1 : B.W) = QuotientGroup.mk (s.element * s.element)
    rw [QuotientGroup.mk_mul]; exact hs.symm
  have hsq : (s.element : G) * s.element ∈ B.borel.M := by
    simpa only [n, t, Subgroup.coe_one, inv_one, one_mul, Subgroup.coe_mul] using D.ratio_mem ht
  have hMM : ∀ y : G, y ∈ B.borel.M ↔ (s.element : G)⁻¹ * y * s.element ∈ B.borel.M := by
    intro y
    simpa only [inv_inv] using Subgroup.mem_normalizer_iff.mp (inv_mem s.element.2) y
  have hII : ∀ y : G, y ∈ B.cellRadical s.element ↔
      (s.element : G)⁻¹ * y * s.element ∈ B.cellRadical s.element := by
    intro y
    rw [B.mem_cellRadical, B.mem_cellRadical, and_comm]
    refine and_congr_right fun _ => ?_
    have he := Subgroup.mem_normalizer_iff.mp (B.borel.normalizes (B.borel.M.inv_mem hsq)) y
    simpa only [inv_inv, mul_inv_rev, mul_assoc] using he
  have hI := B.isClosed_cellRadical s.element
  have hMI := B.le_normalizer_cellRadical s.element
  have he := Aubert.General.closedRestrictCharacter_conj (s.element : G) hII hMM hI hI hMI hMI m
  exact he.symm

end ModulusProduct

end Langlands.BaseChange.Unitary.PrincipalSeries
