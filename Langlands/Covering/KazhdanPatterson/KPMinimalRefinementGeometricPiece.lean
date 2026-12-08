import Langlands.Covering.KazhdanPatterson.KPMinimalRefinementGrade
import Langlands.Covering.KazhdanPatterson.KPRefinementGeometricPiece
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords

/-! # The least-modulus geometric Jacquet piece -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General CuspidalSupport
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- All fine factors over the coarse block `i` have weak class `x`. -/
def HasKPRefinementBlockWeakClass {r : ℕ} {C : BlockShape r} (T : BlockRefinement C)
    (β : ∀ j : Fin (C.flatten T).length, KPFamilyRep K H c ε D ((C.flatten T).size j))
    (hβ : ∀ j, letI := (D ((C.flatten T).size j)).topology; (β j).obj.IsIrreducible)
    (i : Fin C.length) (x : KPWeakClass hn K H c D ε) : Prop :=
  ∀ j : Fin (T i).length,
    kpWeakClassOf hn K H c D ε (β (C.flattenBlockEquiv T ⟨i, j⟩)) (hβ _) = x

include hn hA in
private theorem coverScalarPower_action {s : ℕ}
    (V : KPFamilyRep K H c ε D s) (hV : letI := (D s).topology; V.obj.IsIrreducible)
    (a : Fˣ) : letI := (D s).topology
    ∀ v : V.obj, V.obj.representation (coverScalarPower (𝒢 s) n a) v =
      kpBlockScalarPowerValue K H c D ε V a • v := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  let t := coverScalarPower (𝒢 s) n a
  have ht : inl (𝒢 s) t.left * scalarPowerLift (𝒢 s) n a = t := by
    have h := inl_mul_sectionMap (𝒢 s) t
    change inl (𝒢 s) t.left * sectionMap (𝒢 s) (projection (𝒢 s) t) = t at h
    rw [projection_coverScalarPower] at h
    exact h
  have hact := (scalarPowerClassValue_acts (fun k => 𝒢 k) D n hA s a V.obj hV).2
  intro v
  change V.obj.representation t v = ((ε.val t.left : ℂ) * kpScalarPowerValue V a) • v
  calc
    V.obj.representation t v =
        V.obj.representation (inl (𝒢 s) t.left * scalarPowerLift (𝒢 s) n a) v := by rw [ht]
    _ = _ := by
      rw [map_mul, Module.End.mul_apply, hact, V.property, smul_smul]
      rfl

set_option maxHeartbeats 4000000 in
/-- A geometric Jacquet piece that collects one weak class of least scalar modulus in
all fine factors of the selected block is irreducible. Those fine factors retain the
specified weak class after transport to the target Levi. -/
theorem exists_genuineTensor_minimalRefinementGeometricPiece
    (hmd : ∀ (s : ℕ) (Q : BlockShape s), 0 < s →
      ∃ m : KPShapeComparison (K := K) (H := H) (c := c) Q, ∀ g, m.cochain g = 1)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) (B C : BlockShape r) (S : BlockRefinement B) (T : BlockRefinement C)
    (hlen : C.length = 2) (w : Equiv.Perm (Fin r)) (hw : IsMinimalRepresentative B C w)
    (hS : kpRootShape r (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w) = B.flatten S)
    (hT : kpRootShape r (conjugateRoots (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w) w) = C.flatten T)
    (hwconj : ConjugatesLevi (F := F) (B.flatten S) (C.flatten T) w)
    (m : KPShapeComparison (K := K) (H := H) (c := c) C)
    (mS : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (mT : KPShapeComparison (K := K) (H := H) (c := c) (C.flatten T))
    (hSpos : 0 < (B.flatten S).length) (hTpos : 0 < (C.flatten T).length)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    (eP : letI := (D r).topology; ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj ≅ P.obj)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    (x : KPWeakClass hn K H c D ε) {i : Fin C.length} {d : ℕ} (a : Fˣ)
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (C.size i) d a
      ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ least rest)
    (hcount : (T i).length = least.card)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S))
    (eX : letI := (D r).topology
      (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology; (α k).obj.IsIrreducible)
    (ωS : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hX : IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 r) hn (D r) ε
      (fun k => K ((B.flatten S).size k)) H c mS hA (fun k => D ((B.flatten S).size k))
      hSpos α ωS X)
    (hclasses : ∀ j : Fin (T i).length, ∃ k,
      blockMap (B.flatten S) (C.flatten T) w k = C.flattenBlockEquiv T ⟨i, j⟩ ∧
      kpWeakClassOf hn K H c D ε (α k) (hα k) = x) :
    ∃ (A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (C.flatten T))
      (β : ∀ j : Fin (C.flatten T).length, KPFamilyRep K H c ε D ((C.flatten T).size j))
      (hβ : ∀ j, letI := (D ((C.flatten T).size j)).topology; (β j).obj.IsIrreducible)
      (ωT : Subgroup.center (𝒢 r).Extension →* ℂˣ),
      IsGenuineMetaplecticTensorProduct (C.flatten T) n (𝒢 r) hn (D r) ε
        (fun j => K ((C.flatten T).size j)) H c mT hA (fun j => D ((C.flatten T).size j))
        hTpos β ωT A ∧
      HasKPRefinementBlockWeakClass hn K H c D ε T β hβ i x ∧
      (letI := (D r).topology;
        ((refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).obj A.obj).IsIrreducible) := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Countable (rootsOfUnity n F) := Finite.to_countable
  let I := BlockShape.leviRootSubsetEquiv r C
  have hC : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv r C
  obtain ⟨g, hgP, hg, hsq⟩ := exists_kpRefinementGeometricPiece_isSubquotient
    (𝒢 r) (D r) hn ε B C S T w hw hS hT τ
  let A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (C.flatten T) :=
    ⟨(conjugationFunctor g hg).obj X.obj,
      genuineSmoothProperty_conjugationFunctor (𝒢 r) (D r) ε g hg X.obj X.property⟩
  have hAirr : A.obj.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff g hg X.obj).mpr hX.1
  have hAadm := leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn (C.flatten T) A.obj hAirr
  obtain ⟨β, ωT, hβ, hβA⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    (C.flatten T) n (𝒢 r) hn (D r) ε (fun j => K ((C.flatten T).size j)) H c mT hA
    (fun j => D ((C.flatten T).size j)) hTpos A hAirr hAadm
  have hβclass (j : Fin (T i).length) :
      kpWeakClassOf hn K H c D ε (β (C.flattenBlockEquiv T ⟨i, j⟩)) (hβ _) = x := by
    obtain ⟨k, hk, hx⟩ := hclasses j
    have h := kpWeakClassOf_eq_of_conjugate hn K H c D ε hA (B.flatten S) (C.flatten T)
      mS mT hSpos hTpos hwconj g hgP hg α β hα hβ ωS ωT X A hX hβA (Iso.refl _) k
    rw [hk] at h
    exact h.symm.trans hx
  refine ⟨A, β, hβ, ωT, hβA, hβclass, ?_⟩
  let : Nontrivial A.obj := CuspidalSupportReduction.nontrivial_of_isIrreducible hAirr
  let z (j : Fin (T i).length) : ℂ :=
    kpBlockScalarPowerValue K H c D ε (β (C.flattenBlockEquiv T ⟨i, j⟩)) a
  have hmod (j : Fin (T i).length) : ‖z j‖ = ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ := by
    dsimp only [z]
    rw [norm_kpBlockScalarPowerValue hn K H c D ε hA, ← hβclass j, kpWeakClassScalarValue_of]
  have hz (j : Fin (T i).length) (v : A.obj) :
      A.obj.representation (coveredLeviBlockScalarPower (C.flatten T) (𝒢 r)
        (fun k => K ((C.flatten T).size k)) H c mT n (C.flattenBlockEquiv T ⟨i, j⟩) a) v =
        z j • v :=
    hβA.blockScalarPower_action (C.flatten T) n (𝒢 r) hn (D r) ε
      (fun k => K ((C.flatten T).size k)) H c mT hA (fun k => D ((C.flatten T).size k)) hTpos
      (C.flattenBlockEquiv T ⟨i, j⟩) a (z j)
      (coverScalarPower_action hn K H c D ε hA _ (hβ _) a) v
  let eL := kpShapeLeviEquiv (𝒢 r) (D r) I hC
  let eW := (SmoothRep.pullbackFunctor eL).mapIso
    ((refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).mapIso ((conjugationFunctor g hg).mapIso eX))
  let eJ := (kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).mapIso
    ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv (𝒢 r) (D r))).mapIso eP)
  exact isIrreducible_refinedCoveredInduction_of_minimalScalarJacquet hn K H c D ε hA
    hmd hcalc hr hC hlen T m mT P hP hU hcut hcount A ⟨z, hmod, hz⟩
    ((SmoothRep.IsSubquotient.of_iso_left eW hsq).of_iso_right eJ)

end Langlands.KazhdanPatterson
