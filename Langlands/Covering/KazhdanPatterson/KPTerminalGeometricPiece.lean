import Langlands.Covering.KazhdanPatterson.KPMinimalRefinementGeometricPiece
import Langlands.Covering.KazhdanPatterson.KPTerminalTargetRefinement

/-! # The Jacquet piece collecting the terminal blocks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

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

variable {r : ℕ} (B : BlockShape r) (d : ℕ) (hd : 0 < d) (hsize : ∀ i, d ≤ B.size i)

local notation "S" => terminalBlockRefinement B d hd hsize

/-- In the refinement that cuts off one terminal block of width `d` from each
source block, all terminal factors have the prescribed weak class. -/
def HasKPTerminalRefinementWeakClass
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology; (α k).obj.IsIrreducible)
    (x : KPWeakClass hn K H c D ε) : Prop :=
  ∀ i : Fin B.length,
    kpWeakClassOf hn K H c D ε (α (B.flattenBlockEquiv S ⟨i, terminalPieceIndex B d hd hsize i⟩))
      (hα _) = x

variable (hB : 0 < B.length) (hpre : 0 < ∑ i, (B.size i - d))

local notation "C" => terminalBlockCollection B d hd hsize hB hpre

set_option maxHeartbeats 3200000 in
/-- There is a genuine tensor on a target refinement whose right block has
one factor of the prescribed width and weak class per source block, and
whose relative induction to the two-block Levi is irreducible. -/
theorem exists_genuineTensor_terminalBlockGeometricPiece
    (hmd : ∀ (s : ℕ) (Q : BlockShape s), 0 < s →
      ∃ m : KPShapeComparison (K := K) (H := H) (c := c) Q, ∀ g, m.cochain g = 1)
    (hcalc : KPProductCalculus hn hA K H c D ε) (hr : 0 < r)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    (eP : letI := (D r).topology; ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj ≅ P.obj)
    (x : KPWeakClass hn K H c D ε) (a : Fˣ)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (B.length * d) d a
      ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ least rest)
    (hcount : least.card = B.length)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S))
    (eX : letI := (D r).topology
      (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)
    (mS : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (hSpos : 0 < (B.flatten S).length)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology; (α k).obj.IsIrreducible)
    (ωS : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hX : IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 r) hn (D r) ε
      (fun k => K ((B.flatten S).size k)) H c mS hA (fun k => D ((B.flatten S).size k))
      hSpos α ωS X)
    (hclasses : HasKPTerminalRefinementWeakClass hn K H c D ε B d hd hsize α hα x) :
    ∃ (T : BlockRefinement C)
      (mT : KPShapeComparison (K := K) (H := H) (c := c) ((C).flatten T))
      (hTpos : 0 < ((C).flatten T).length)
      (A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε ((C).flatten T))
      (β : ∀ j : Fin ((C).flatten T).length, KPFamilyRep K H c ε D (((C).flatten T).size j))
      (hβ : ∀ j, letI := (D (((C).flatten T).size j)).topology; (β j).obj.IsIrreducible)
      (ωT : Subgroup.center (𝒢 r).Extension →* ℂˣ),
      (∀ g, mT.cochain g = 1) ∧ (T (1 : Fin 2)).length = B.length ∧
      (∀ j : Fin (T (1 : Fin 2)).length, (T (1 : Fin 2)).size j = d) ∧
      IsGenuineMetaplecticTensorProduct ((C).flatten T) n (𝒢 r) hn (D r) ε
        (fun j => K (((C).flatten T).size j)) H c mT hA (fun j => D (((C).flatten T).size j))
        hTpos β ωT A ∧
      HasKPRefinementBlockWeakClass hn K H c D ε T β hβ (1 : Fin 2) x ∧
      (letI := (D r).topology;
        ((refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).obj A.obj).IsIrreducible) := by
  obtain ⟨w, hw, hlabel, hsource⟩ :=
    exists_minimalRepresentative_terminalBlockCollection B d hd hsize hB hpre
  obtain ⟨T, hT, hconj, hblocks⟩ :=
    exists_targetRefinement_terminalBlockCollection (F := F) B d hd hsize hB hpre w hw hlabel
      hsource
  have hS : kpRootShape r (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w) = B.flatten S :=
    (congrArg (kpRootShape r) hsource).trans (kpRootShape_leviRootSubsetEquiv _ _)
  have hTpos := CuspidalSupport.length_pos_of_pos ((C).flatten T) hr
  obtain ⟨m, _⟩ := hmd r C hr
  obtain ⟨mT, hmT⟩ := hmd r ((C).flatten T) hr
  have hright (j : Fin (T (1 : Fin 2)).length) : (T (1 : Fin 2)).size j = d := (hblocks j).1
  have hlen : (T (1 : Fin 2)).length = B.length := by
    apply Nat.eq_of_mul_eq_mul_right hd
    have hsum := (T (1 : Fin 2)).sum_eq
    simp only [hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hc := exists_genuineTensor_minimalRefinementGeometricPiece hn K H c D ε hA hmd hcalc
    hr B C S T rfl w hw hS hT.symm hconj m mS mT hSpos hTpos τ P hP eP hU x
    (i := (1 : Fin 2)) (d := d) a hcut
    (hlen.trans hcount.symm) X eX α hα ωS hX
  obtain ⟨A, β, hβ, ωT, hAmtp, hβclass, hirr⟩ := hc fun j => by
    obtain ⟨i, hi⟩ := (hblocks j).2
    exact ⟨_, hi, hclasses i⟩
  exact ⟨T, mT, hTpos, A, β, hβ, ωT, hmT, hlen, hright, hAmtp, hβclass, hirr⟩

end Langlands.KazhdanPatterson
