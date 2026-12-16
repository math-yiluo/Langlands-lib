import Langlands.GroupScheme.Rational.IndivisibleIntersectionStatement
import Langlands.GroupScheme.Examples.SU5RootSubsets
import Langlands.GroupScheme.SpecialLinearRootCommutator
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion
import Langlands.GroupScheme.Rational.RootSubsetGroupExistenceProof
import Langlands.GroupScheme.Rational.UnipotentRootSubsetGroupIntersectionProof
import Langlands.GroupScheme.UnitSubgroup
import Langlands.ClassFieldTheory.Local.UnramifiedExtensionDegreeProof
import Mathlib.Algebra.Field.ULift

/-! # A nonreduced counterexample to intersection with a unipotent root subset -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
namespace SU5

open RelativeRoot

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

/-- A nontrivial commutator in the double root group on a test scheme over the splitting field
with nontrivial global sections. -/
theorem commutator_over (T : Over (Spec (CommRingCat.of L))) [Nontrivial Γ(T.left, ⊤)] :
    let U := (Over.map (algebraBaseMap k L)).obj T
      ∃ a b : U ⟶ (group k L).X,
        a ∈ (subgroup (inclusion k L) (minus k)).carrier U ∧
        b ∈ (subgroup (inclusion k L) (plus k)).carrier U ∧
        a * b * a⁻¹ * b⁻¹ ∈ (subgroup (inclusion k L) (short k + short k)).carrier U ∧
        a * b * a⁻¹ * b⁻¹ ≠ 1 := by
  dsimp only
  obtain ⟨a, b, ha, hb, hc, hn⟩ := SpecialLinear.exists_root_commutator middle L
    (by decide : pos 0 ≠ pos 1) (by decide : pos 1 ≠ neg 0) (by decide : pos 0 ≠ neg 0) T
  have ha' := unsplit_mem_subgroup k L ha
  have hb' := unsplit_mem_subgroup k L hb
  have hc' := unsplit_mem_subgroup k L hc
  have hn' := (unsplit k L T).injective.ne hn
  have he : weight k (pos 0) - weight k (neg 0) = short k + short k := sub_neg_eq_add _ _
  rw [he] at hc'
  simp only [map_one, map_mul, map_inv] at hc' hn'
  exact ⟨_, _, ha', hb', hc', hn'⟩

/-- A nontrivial commutator in the double root group, over the quadratic field. -/
theorem exists_commutator :
    ∃ T : Over (Spec (CommRingCat.of k)), IsReduced T.left ∧
      ∃ a b : T ⟶ (group k L).X,
        a ∈ (subgroup (inclusion k L) (minus k)).carrier T ∧
        b ∈ (subgroup (inclusion k L) (plus k)).carrier T ∧
        a * b * a⁻¹ * b⁻¹ ∈ (subgroup (inclusion k L) (short k + short k)).carrier T ∧
        a * b * a⁻¹ * b⁻¹ ≠ 1 := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of L)))
  let : Nontrivial Γ(T.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  refine ⟨(Over.map (algebraBaseMap k L)).obj T, ?_, commutator_over k L T⟩
  change IsReduced (Spec (CommRingCat.of L))
  infer_instance

/-- Every choice of groups with the specified minimality properties has an extra point
in the intersection over a reduced test scheme. -/
theorem exists_reduced_witness {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of k))}
    {h₁ : H₁ ⟶ group k L} {h₂ : H₂ ⟶ group k L} {h₃ : H₃ ⟶ group k L}
    (hS : IsRootSubsetGroup (inclusion k L) (S k) h₁)
    (hX : IsRootSubsetUnipotentGroup (inclusion k L) (X k) h₂)
    (hI : IsRootSubsetUnipotentGroup (inclusion k L) (S k ∩ X k) h₃) :
    ∃ T : Over (Spec (CommRingCat.of k)), IsReduced T.left ∧
      ∃ g : T ⟶ (group k L).X, g ≠ 1 ∧ g ∈ (SubgroupFunctor.range h₁).carrier T ∧
        g ∈ (SubgroupFunctor.range h₂).carrier T ∧ g ∉ (SubgroupFunctor.range h₃).carrier T := by
  have := (reductive k L).isAffineHom
  obtain ⟨T, hT, a, b, ha, hb, hc, hn⟩ := exists_commutator k L
  refine ⟨T, hT, _, hn, ?_, ?_, ?_⟩
  · have hd := subgroup_nsmul_le (inclusion k L) (short k) (n := 2) (by decide)
    rw [two_smul] at hd
    exact hS.2.2.1 (short k) (Set.mem_singleton _) T (hd T hc)
  · let H := (SubgroupFunctor.range h₂).carrier T
    have h₁' : a ∈ H := hX.2.1 (minus k) (by simp [X]) T ha
    have h₂' : b ∈ H := hX.2.1 (plus k) (by simp [X]) T hb
    exact H.mul_mem (H.mul_mem (H.mul_mem h₁' h₂') (H.inv_mem h₁')) (H.inv_mem h₂')
  · rw [inter_eq_empty] at hI
    have hbot := hI.2.2 _ (kernelUnit (group k L)) (kernelUnit_isClosedSubgroup _)
      (by simp)
    rw [range_kernelUnit] at hbot
    intro hg
    exact hn (Subgroup.mem_bot.mp (hbot T hg))

include k L in
/-- The literal indivisible-root assertion already fails for this group over `k`. -/
theorem refute (h : IndivisibleUnipotentRootSubsetGroupIntersectionStatement.{u}) : False := by
  have := (reductive k L).isAffineHom
  have := (maximal k L).isSplitSubtorus.mono
  have hex := (rootSubsetGroupExistence k (group k L) (reductive k L) (torus k)
    (inclusion k L) (maximal k L)).1
  have hs : S k ⊆ relativeRoots (inclusion k L) := fun _ ha => ((closed_S k L).1 ha).1
  have hx : X k ⊆ relativeRoots (inclusion k L) := fun _ ha => ((closed_X k L).1 ha).1
  obtain ⟨H₁, h₁, hS, _⟩ := (hex (S k) hs).1
  obtain ⟨H₂, h₂, hX, _⟩ := (hex (X k) hx).2
  obtain ⟨H₃, h₃, hI, _⟩ := (hex (S k ∩ X k) (fun _ ha => hs ha.1)).2
  have he := h k (group k L) (reductive k L) (torus k) (inclusion k L) (maximal k L)
    (chamber k) (generic k L) (S k) (X k) (closed_S k L) (unipotent_X k L)
    H₁ H₂ H₃ h₁ h₂ h₃ hS hX hI
  obtain ⟨T, hT, g, _, hg₁, hg₂, hg₃⟩ := exists_reduced_witness k L hS hX hI
  exact hg₃ ((he T hT g).mp ⟨hg₁, hg₂⟩)

end SU5

/-- The indivisible version fails, while closure among all relative roots gives the
reduced-point intersection theorem. -/
theorem indivisibleIntersectionCounterexample : IndivisibleIntersectionCounterexampleStatement.{u} := by
  refine ⟨?_, unipotentRootSubsetGroupIntersection⟩
  intro h
  let F : PadicField.{u} 3 := PadicField.ofField (ULift.{u} (Padic 3))
  obtain ⟨E, hgal, -, hdeg⟩ :=
    ClassFieldTheory.Local.unramifiedExtensionDegreeExistence.{u} 3 F 2 (by decide)
  let : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := hdeg }
  exact SU5.refute F.Carrier E.field h

end Langlands.GroupScheme
