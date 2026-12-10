import Langlands.AbelianVariety.FiniteField.TateIsotropicQuotient
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricRank
import Langlands.AlgebraicGeometry.Picard.MumfordRosatiMixedEulerTraceReduction

/-! # Degrees of finite étale prime Tate quotients -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel
  AbelianScheme.Rosati.MumfordTraceReduction

variable {k : Type u} [Field k]
  {A B : AbelianScheme (Spec (CommRingCat.of k))}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))

/-- For a finite étale isogeny over a field, its native degree is the
cardinality of its kernel at the geometric point. -/
theorem finrank_eq_natCard_geometricKernel_of_etale (f : A ⟶ B) (hf : IsIsogeny f)
    (he : Etale (hom f)) (y : B.X.left) :
    (hom f).finrank y = Nat.card (GroupScheme.pointsHom (groupHom f) Tₖ).ker := by
  let : IsFinite (hom f) := hf.1
  let t := sₖ ≫ unitSection B
  let x := IsLocalRing.closedPoint (AlgebraicClosure k)
  let e : (GroupScheme.pointsHom (groupHom f) Tₖ).ker ≃
      {z : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ A.X.left // z ≫ hom f = t} := by
    refine {
      toFun := fun z => ⟨z.val.left, ?_⟩
      invFun := fun z => ⟨Over.homMk z.val ?_, ?_⟩
      left_inv := fun _ => Subtype.ext (Over.OverMorphism.ext rfl)
      right_inv := fun _ => rfl }
    · exact congrArg Over.Hom.left z.property
    · rw [← (groupHom f).hom.hom.w, ← Category.assoc, z.property]
      rw [Category.assoc, unitSection_comp, Category.comp_id]
      rfl
    · apply Over.OverMorphism.ext
      exact z.property
  exact (finrank_eq_of_isIsogeny f hf y (t x)).trans
    ((Langlands.AlgebraicGeometry.FiniteEtale.natCard_lifts_eq_finrank (hom f) t x).symm.trans
      (Nat.card_congr e.symm))

/-- At an invertible positive integer `N`, multiplication has degree `N ^ (2*g)`. -/
theorem finrank_nsmul_id_of_isUnit {g : ℕ} (hg : A.HasRelativeDimension g) (N : ℕ)
    (hN : 0 < N) (hu : IsUnit (N : Γ(Sₖ, ⊤))) (y : A.X.left) :
    (hom (N • 𝟙 A)).finrank y = N ^ (2 * g) := by
  have hisog : IsIsogeny (N • 𝟙 A) := by
    change GroupScheme.IsIsogeny (groupHom (N • 𝟙 A))
    rw [Tate.groupHom_nsmul_id]
    exact multiplication_isIsogeny_of_isUnit A N hu
  have hetale : Etale (hom (N • 𝟙 A)) := by
    change Etale (groupHom (N • 𝟙 A)).hom.hom.left
    rw [Tate.groupHom_nsmul_id]
    exact multiplication_etale A N hu
  rw [finrank_eq_natCard_geometricKernel_of_etale _ hisog hetale]
  rw [Tate.groupHom_nsmul_id]
  exact (Tate.geometricTorsionRank Sₖ A g hg N hN hu (AlgebraicClosure k) sₖ).2

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
  {M : Submodule ℤ_[ℓ]
    (Tate.PrimeAdic.Level A (Over.mk (Spec.algebraMap k (AlgebraicClosure k))) ℓ n)}
  (Q : TatePrimeQuotient A ℓ n M)

private def subgroupEquivKernel {G H : Type u} [Group G] [Group H]
    (S : Subgroup G) (P : Set (Additive S)) (f : G →* H)
    (hS : f.ker ≤ S) (hP : ∀ t : Additive S, t ∈ P ↔ f t.toMul.val = 1) :
    P ≃ f.ker where
  toFun t := ⟨t.val.toMul.val, (hP t.val).mp t.property⟩
  invFun z :=
    let t : Additive S := Additive.ofMul ⟨z.val, hS z.property⟩
    ⟨t, (hP t).mpr z.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

set_option maxHeartbeats 800000 in
/-- The prescribed torsion subgroup is the full geometric point kernel
of the quotient. -/
def TatePrimeQuotient.geometricKernelEquiv :
    M ≃ (GroupScheme.pointsHom (groupHom Q.D.q) Tₖ).ker := by
  let N := ℓ ^ n
  let H := GroupScheme.pointsHom (groupHom Q.D.q) Tₖ
  have hmul :
      groupHom Q.D.q ≫ groupHom Q.reverse =
        GroupScheme.multiplication A.toGrp (N : ℤ) := by
    change groupHom (Q.D.q ≫ Q.reverse) = _
    have hcomp : Q.D.q ≫ Q.reverse = N • 𝟙 A := Q.q_reverse
    exact (congrArg (fun f : A ⟶ A => groupHom f) hcomp).trans (Tate.groupHom_nsmul_id A N)
  have hlevel (z : H.ker) : z.val ∈ GroupScheme.Tate.levelGroup A.toGrp Tₖ N := by
    change z.val ≫ (GroupScheme.multiplication A.toGrp (N : ℤ)).hom.hom = 1
    have hz : z.val ≫ (groupHom Q.D.q).hom.hom = 1 := z.property
    calc
      _ = (z.val ≫ (groupHom Q.D.q).hom.hom) ≫ (groupHom Q.reverse).hom.hom :=
        (congrArg (fun f : A.toGrp ⟶ A.toGrp => z.val ≫ f.hom.hom) hmul.symm).trans
          (Category.assoc _ _ _).symm
      _ = (1 : Tₖ ⟶ Q.D.B.X) ≫ (groupHom Q.reverse).hom.hom :=
        congrArg (fun t : Tₖ ⟶ Q.D.B.X => t ≫ (groupHom Q.reverse).hom.hom) hz
      _ = 1 := MonObj.one_comp _
  have hzero (z : Tate.PrimeAdic.Level A Tₖ ℓ n) :
      Tate.PrimeAdic.levelMapLinear Tₖ ℓ Q.D.q n z = 0 ↔
        z.toMul.val ≫ (groupHom Q.D.q).hom.hom = 1 :=
    ⟨fun h => congrArg (fun x : Tate.Level Q.D.B Tₖ N => x.toMul.val) h,
      fun h => GroupScheme.Tate.toSection_injective Q.D.B.toGrp Tₖ N h⟩
  refine subgroupEquivKernel (GroupScheme.Tate.levelGroup A.toGrp Tₖ N) (M : Set _) H ?_ ?_
  · intro z hz
    exact hlevel ⟨z, hz⟩
  · intro z
    exact (Q.level_map_eq_zero_iff z).symm.trans (hzero z)

/-- The degree of the quotient is the order of its prescribed subgroup. -/
theorem TatePrimeQuotient.finrank_q (y : Q.D.B.X.left) :
    (hom Q.D.q).finrank y = Nat.card M :=
  (finrank_eq_natCard_geometricKernel_of_etale Q.D.q Q.D.isIsogeny Q.D.etale y).trans
    (Nat.card_congr Q.geometricKernelEquiv.symm)

/-- If the prescribed subgroup has order `(ℓ ^ n) ^ g`, the reverse
isogeny has the same degree. -/
theorem TatePrimeQuotient.finrank_reverse_of_card {g : ℕ} (hg : A.HasRelativeDimension g)
    (hℓ : (ℓ : k) ≠ 0) (hM : Nat.card M = (ℓ ^ n) ^ g) (y : A.X.left) :
    (hom Q.reverse).finrank y = (ℓ ^ n) ^ g := by
  have hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hu : IsUnit ((ℓ ^ n : ℕ) : Γ(Sₖ, ⊤)) := by
    rw [Nat.cast_pow]
    exact hℓu.pow n
  have hp := pow_pos (Fact.out : ℓ.Prime).pos n
  have h := finrank_comp_of_isIsogeny Q.D.q Q.reverse Q.D.isIsogeny
    (Q.reverse_isogeny_etale ℓ hℓ n).1 ((ℓ ^ n) ^ g)
      (fun z => (Q.finrank_q z).trans hM) y y
  have hcomp : Q.D.q ≫ Q.reverse = (ℓ ^ n) • 𝟙 A := Q.q_reverse
  rw [hcomp, finrank_nsmul_id_of_isUnit hg _ hp hu, two_mul, pow_add] at h
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp _) h).symm

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.finrank_eq_natCard_geometricKernel_of_etale
#print axioms Langlands.AbelianVariety.finrank_nsmul_id_of_isUnit
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.geometricKernelEquiv
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.finrank_q
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.finrank_reverse_of_card
