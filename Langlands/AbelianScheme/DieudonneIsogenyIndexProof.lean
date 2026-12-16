import Langlands.AbelianScheme.DieudonneIsogenyIndexStatement
import Langlands.AbelianScheme.IsogenyTorsionKernelOrderProof
import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.Geometry.FormalGroup.DieudonneKernelOrderProof
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization

/-! # Integral pullback and isogeny degree -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.FiniteDieudonneRealization

open AbelianScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (D : FiniteDieudonneRealization p k) {A B : AbelianScheme (Spec (CommRingCat.of k))}

local notation "W" => WittVector p k
local notation "T" => pDivisibleGroupFunctor (CommRingCat.of k) p

private lemma scaled_inverse (f : A ⟶ B) (hf : IsIsogeny f) :
    ∃ (n : ℕ) (g : B ⟶ A), n ≠ 0 ∧ f ≫ g = n • 𝟙 A ∧ g ≫ f = n • 𝟙 B := by
  let K := GroupScheme.kernel (groupHom f)
  let x := IsLocalRing.closedPoint k
  let d := K.X.hom.finrank x
  have : IsFinite K.X.hom := MorphismProperty.of_isPullback
    (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.1
  have : Surjective K.X.hom := MorphismProperty.of_isPullback
    (GroupScheme.kernel_isPullback_scheme (groupHom f)) hf.2.2
  have hd : d ≠ 0 := Nat.ne_of_gt ((Scheme.Hom.one_le_finrank_iff_surjective _).mpr
    (inferInstance : Surjective K.X.hom) x)
  have hk := GroupScheme.multiplication_finrank_eq_one K x
  let g : B ⟶ A := Additive.ofMul (GroupScheme.descent hf hk)
  refine ⟨d, g, hd, ?_, ?_⟩
  · rw [← natCast_zsmul]
    change Additive.ofMul (groupHom f ≫ GroupScheme.descent hf hk) =
      (d : ℤ) • Additive.ofMul (𝟙 A.toGrp)
    rw [GroupScheme.comp_descent, ← ofMul_zpow]
    rfl
  · rw [← natCast_zsmul]
    change Additive.ofMul (GroupScheme.descent hf hk ≫ groupHom f) =
      (d : ℤ) • Additive.ofMul (𝟙 B.toGrp)
    rw [GroupScheme.descent_comp, ← ofMul_zpow]
    rfl

private lemma pull_comp_scaled (f : A ⟶ B) (g : B ⟶ A) (n : ℕ) (he : f ≫ g = n • 𝟙 A)
    (x : (D.system (A.pDivisibleGroup p)).limit.X) :
    (D.pull ((T).map f)).val ((D.pull ((T).map g)).val x) = (n : W) • x := by
  have h := D.homEquiv_comp ((T).map f) ((T).map g)
  rw [← Functor.map_comp, he, Functor.map_nsmul, (T).map_id, map_nsmul] at h
  rw [Nat.cast_smul_eq_nsmul]
  change ((D.homEquiv _ _ ((T).map f)).val.comp (D.homEquiv _ _ ((T).map g)).val) x = _
  rw [← h]
  change n • (D.homEquiv _ _ (𝟙 ((T).obj A))).val x = n • x
  rw [D.homEquiv_id, LinearMap.id_apply]

/-- The same sufficiently high level computes the full p-part of the
isogeny degree and the integral Dieudonné cokernel length. -/
theorem isogenyIndex : IsogenyIndexStatement.{u} := by
  intro p hp k _ _ _ _ D A B f hf y
  let F := pDivisibleGroupFunctor (CommRingCat.of k) p
  let t := F.map f
  let φ := (D.pull t).val
  obtain ⟨d, g, hd, hfg, hgf⟩ := scaled_inverse f hf
  have : CharZero (FractionRing (WittVector p k)) :=
    charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  have hd' : (d : WittVector p k) ≠ 0 := fun e => by
    have := congrArg (algebraMap (WittVector p k) (FractionRing (WittVector p k))) e
    rw [map_natCast, map_zero] at this
    exact hd (Nat.cast_eq_zero.mp this)
  refine ⟨?_, ?_⟩
  · intro x z h
    have e := congrArg (D.pull (F.map g)).val h
    change (D.pull (F.map g)).val ((D.pull (F.map f)).val x) =
      (D.pull (F.map g)).val ((D.pull (F.map f)).val z) at e
    rw [pull_comp_scaled D g f d hgf, pull_comp_scaled D g f d hgf] at e
    exact smul_right_injective _ hd' e
  · obtain ⟨r, b, hb⟩ := WittVector.exists_eq_pow_p_mul' _ hd'
    let s := padicValNat p ((hom f).finrank y)
    let n := s + r
    have hkill (x : (D.system (A.pDivisibleGroup p)).limit.X) :
        (p : WittVector p k) ^ n • x ∈ LinearMap.range φ := by
      rw [show n = s + r from rfl, pow_add, mul_smul]
      apply Submodule.smul_mem
      refine ⟨(D.pull (F.map g)).val ((↑b⁻¹ : WittVector p k) • x), ?_⟩
      change (D.pull (F.map f)).val _ = _
      rw [pull_comp_scaled D f g d hfg, hb, mul_smul, ← mul_smul (b : WittVector p k),
        Units.mul_inv, one_smul]
    let x := IsLocalRing.closedPoint k
    have he := D.kernelOrder t n hkill x
    have hval := isogenyTorsionKernelOrder (p := p)
      (fun m hm => mt (CharP.cast_eq_zero_iff k p m).mp hm) f hf x y n (Nat.le_add_right s r)
    change padicValNat p ((CommGroupScheme.kernel (t.app n)).X.hom.finrank x) = _ at hval
    rw [he, padicValNat.prime_pow] at hval
    exact hval

end Langlands.FiniteDieudonneRealization
