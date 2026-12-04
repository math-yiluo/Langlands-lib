import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist

/-! # Reducibility of shifted pairs on a covered cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (D : LocalSplitData (projection σ))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The ambient smooth real determinant-norm character. -/
def kpSmoothRealPowerCharacter (s : ℝ) :
    letI := D.topology
    Induction.SmoothCharacter ℂ σ.Extension :=
  letI := D.topology
  ⟨kpRealPowerCharacter (projection σ) s,
    isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s⟩

/-- A common determinant-norm twist of a Levi representation commutes with normalized
induction to the whole cover. -/
def kpNormalizedInductionUniformBlockTwistIso (s : ℝ)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    let χ := kpSmoothRealPowerCharacter σ D s
    (((kpNormalizedInduction σ D hn ε B).obj A).obj.twist χ.toMonoidHom χ.isOpen_ker) ≅
      ((kpNormalizedInduction σ D hn ε B).obj
        ((coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj A)).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  let χ := kpSmoothRealPowerCharacter σ D s
  have hχU (u : σ.Extension) (hu : u ∈ T.U) : χ.toMonoidHom u = 1 := by
    change kpRealPowerCharacter (projection σ) s u = 1
    apply Units.ext
    rw [coe_kpRealPowerCharacter, det_projection_eq_one_of_mem_kpRadical σ D hn B hu]
    simp
  let A' := (coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj A
  let Aχ := A.obj.twist (χ.toMonoidHom.comp T.M.subtype)
    (χ.isOpen_ker.preimage continuous_subtype_val)
  have heq : A'.obj.representation = Aχ.representation := by
    change twist (coveredLeviBlockRealPowerCharacter B σ (fun _ => s)) A.obj.representation =
      twist ((kpRealPowerCharacter (projection σ) s).comp (leviPreimage B σ).subtype) A.obj.representation
    rw [coveredLeviBlockRealPowerCharacter_const]
  let e : A'.obj ≅ Aχ := SmoothRep.mkIso (equivOfRepresentationEq heq)
  let θ := trivialRadicalCharacter T
  exact θ.normalizedInductionTwistIso χ hχU A.obj ≪≫ θ.normalizedInductionFunctor.mapIso e.symm

end Induction

section Pair

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ k, CentralTwoCocycle (GeneralLinear k F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ k, LocalSplitData (projection ((K k).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ρ : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)

local notation "G" => fun k => CentralTwoCocycle.pointwiseMul (K k) (determinantTwist H c)
local notation "B" => Shahidi.twoBlocks r r hr hr
local notation "κ" => fun i : Fin (BlockShape.length B) => K (BlockShape.size B i)
local notation "Dᵢ" => fun i : Fin (BlockShape.length B) => D (BlockShape.size B i)

/-- A real determinant twist of the fixed block representation. -/
def kpTwoBlockTwistMember (s : ℝ) : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε :=
  letI := (D r).topology
  (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε s).obj ρ

local notation "member" => kpTwoBlockTwistMember K H c D ε ρ

private def kpTwoBlockTwistMember_negCancel (t : ℝ) :
    letI := (D r).topology
    (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) ε (-t)).obj (member t) ≅ ρ := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  let ν := (JacquetLanglands.determinantNorm F r).comp (projection (G r))
  let e := equivOfRepresentationEq (realPowerTwist_neg_cancel ν t ρ.obj.representation)
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso e)

private def kpTwoBlockTwistMember_negAdd (t s : ℝ) :
    letI := (D r).topology
    (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
      (projection_inl (G r)) ε (-t)).obj (member (t + s)) ≅ member s := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  let ν := (JacquetLanglands.determinantNorm F r).comp (projection (G r))
  have he : realPowerTwist ν (-t) (realPowerTwist ν (t + s) ρ.obj.representation) =
      realPowerTwist ν s ρ.obj.representation := by
    rw [← realPowerTwist_add, ← add_assoc, neg_add_cancel, zero_add]
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq he))

set_option maxHeartbeats 3500000 in
/-- For a metaplectic tensor of the two cuspidal twists at `t` and `t + s`, the normalized
induction is reducible exactly when `s` is one of the two signed reducibility exponents. -/
theorem kpTwoBlockShiftedProduct_reducible_iff
    (s₀ : ℝ) (hred : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀)
    (t s : ℝ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (G (r + r))
      (MonoidHom.id (rootsOfUnity n F)) ((B).leviEmbedding F))
    (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} (G (r + r)) (D (r + r)).topology ε B)
    (h : IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε κ H c m hA
      Dᵢ Nat.zero_lt_two
      (twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr (member t) (member (t + s))) ω A) :
    letI := (D (r + r)).topology
    (¬ ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj A).obj.IsIrreducible) ↔
      s = s₀ ∨ s = -s₀ := by
  let : TopologicalSpace (G (r + r)).Extension := (D (r + r)).topology
  let : TopologicalSpace (G r).Extension := (D r).topology
  let σ := G (r + r)
  let a : Fin (B).length → ℝ := fun _ => -t
  let factors := twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
    hr hr (member t) (member (t + s))
  let normalizedFactors := twoBlocksFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
    hr hr ρ (member s)
  let A' := (coveredLeviBlockRealPowerTwist B σ (D (r + r)) ε a).obj A
  let ω' := (coveredLeviBlockRealPowerCharacter B σ a).comp
    (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω
  have hA' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ (D (r + r)) ε
    n hn κ H c m hA Dᵢ Nat.zero_lt_two factors a ω A h
  have e : (i : Fin 2) →
      (letI := (D ((B).size i)).topology
      kpBlockRealPowerTwist B ε κ H c Dᵢ factors a i ≅ normalizedFactors i) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i)
    · exact kpTwoBlockTwistMember_negCancel K H c D ε ρ t
    · exact kpTwoBlockTwistMember_negAdd K H c D ε ρ t s
  have hA'₀ : IsGenuineMetaplecticTensorProduct B n σ hn (D (r + r)) ε κ H c m hA Dᵢ
      Nat.zero_lt_two normalizedFactors ω' A' :=
    IsGenuineMetaplecticTensorProduct.of_block_isos B n σ hn (D (r + r)) ε κ H c m hA Dᵢ
      Nat.zero_lt_two e hA'
  have hcrit := hred.2 m s ω' A' hA'₀
  let X := ((kpNormalizedInduction σ (D (r + r)) hn ε B).obj A).obj
  let X' := ((kpNormalizedInduction σ (D (r + r)) hn ε B).obj A').obj
  let χ := kpSmoothRealPowerCharacter σ (D (r + r)) (-t)
  let eI := kpNormalizedInductionUniformBlockTwistIso B σ hn (D (r + r)) ε (-t) A
  have hirr : X.IsIrreducible ↔ X'.IsIrreducible :=
    ⟨fun hX => SmoothRep.isIrreducible_of_iso eI
        ((SmoothRep.isIrreducible_twist_iff χ.toMonoidHom χ.isOpen_ker X).mpr hX),
      fun hX' => (SmoothRep.isIrreducible_twist_iff χ.toMonoidHom χ.isOpen_ker X).mp
        (SmoothRep.isIrreducible_of_iso eI.symm hX')⟩
  exact (not_congr hirr).trans hcrit

end Pair

end Langlands.KazhdanPatterson
