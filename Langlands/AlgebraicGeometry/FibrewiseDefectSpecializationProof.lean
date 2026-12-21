import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization
import Langlands.AlgebraicGeometry.FibrewiseDefectSpecialization.Valuation
import Langlands.Topology.FrontierStratificationProof

/-! # Specialization of the equivariant normalization defect -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Langlands.Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry
open NormalizationModuli Scheme.IdealSheafData

namespace DefectSpecialization

private lemma geometric_point (B : Scheme.{u}) (x : B) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (a : Spec (.of K) ⟶ B),
      a (closedPoint K) = x := by
  let K := AlgebraicClosure (B.residueField x)
  refine ⟨K, inferInstance, inferInstance, Spec.algebraMap (B.residueField x) K ≫
    B.fromSpecResidueField x, ?_⟩
  exact B.fromSpecResidueField_apply x _

private lemma strata (B : Scheme.{u}) (S : FrontierStratification B) (d : S.Index → ℕ)
    (h : ∀ x y : B, x ⤳ y → d (S.label x) ≤ d (S.label y)) :
    Antitone d ∧ ∀ m : ℕ, IsClosed {b | m ≤ d (S.label b)} ∧
      IsLocallyClosed {b | d (S.label b) = m} := by
  have hd : Antitone d := by
    intro i j hij
    let z := (S.irreducible j).genericPoint
    have hz := (S.irreducible j).isGenericPoint_genericPoint_closure
    have hj : S.label z = j := by
      apply le_antisymm
      · have hm := hz.mem
        rw [S.frontier] at hm
        exact hm
      · obtain ⟨x, hx⟩ := (S.irreducible j).nonempty
        have hm : x ∈ closure {x | S.label x = S.label z} :=
          (hz.specializes (subset_closure hx)).mem_closed isClosed_closure (subset_closure rfl)
        rw [S.frontier] at hm
        exact (show S.label x = j from hx) ▸ (show S.label x ≤ S.label z from hm)
    obtain ⟨x, hx⟩ := (S.irreducible i).nonempty
    have hx' : S.label x = i := hx
    have hs : z ⤳ x := hz.specializes (by rw [S.frontier]; exact hx'.trans_le hij)
    simpa only [hj, hx'] using h z x hs
  have hm : Monotone (fun i => OrderDual.toDual (d i)) := fun _ _ h => hd h
  exact ⟨hd, fun m => S.monotone_loci hm (OrderDual.toDual m)⟩

end DefectSpecialization

/-- The invariant defect increases under specialization and gives closed upper
level sets on any frontier stratification carrying its geometric values. -/
theorem fibrewiseDefectSpecialization : FibrewiseDefectSpecializationStatement.{u,v,w} := by
  intro A X Y _ q x h G _ _ ρ L _ _ _ κ σ Δ
  have : Smooth x := h.2.1
  have := h.1.isProper
  have := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsFinite q := h.2.2.2.1
  have : Flat q := h.2.2.2.2.1
  obtain ⟨D, hD, -⟩ := existsUnique_discriminantDivisor h
  have hd : IsFiniteRelativeDivisor x D := by simpa using hD.power one_ne_zero
  have hσ (g : G) : (D.comap q).comap (σ g).asIso.hom.left = D.comap q := by
    change (D.comap q).comap (ρ g).asIso.hom.left = D.comap q
    have hw : (ρ g).asIso.hom.left ≫ q = q := Over.w (ρ g).asIso.hom
    rw [← comap_comp, hw]
  have hs (K F : Type u) [Field K] [Field F] [IsAlgClosed K] [IsAlgClosed F]
      (a : Spec (.of K) ⟶ A) (b : Spec (.of F) ⟶ A)
      (hab : a (closedPoint K) ⤳ b (closedPoint F)) : Δ K a ≤ Δ F b :=
    DefectSpecialization.specialization κ (hd.cover q) (hD.admitsBound h)
      (fun _ _ _ p => h.reducedCurveFamily p) hσ hab
  refine ⟨hs, ?_⟩
  intro B r S d he
  apply DefectSpecialization.strata B S d
  intro z t hzt
  obtain ⟨K, _, _, a, rfl⟩ := DefectSpecialization.geometric_point B z
  obtain ⟨F, _, _, b, rfl⟩ := DefectSpecialization.geometric_point B t
  rw [he K a, he F b]
  exact hs K F (a ≫ r) (b ≫ r) (hzt.map r.continuous)

end Langlands.AlgebraicGeometry
