import Langlands.Covering.KazhdanPatterson.KPInnerRay
import Langlands.Covering.KazhdanPatterson.KPRelativeDisc
import Langlands.Covering.KazhdanPatterson.KPRefinementGeometricPiece
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Representation.Geometric.RefinementSolomonCoefficients

/-! # The source refinement for a maximal Jacquet cut -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric ProductLeviMinimalIndex
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

universe u

private theorem cut_refinement_shape {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    (i : Fin (r-1)) (w : Equiv.Perm (Fin r)) (hw : IsMinimalRepresentative B (kpMaximalJacquetShape r i) w)
    (hS : ∀ j a b, blockIndex (S j) a = blockIndex (S j) b ↔
      ((w (B.index j a)).val < i.val + 1 ↔ (w (B.index j b)).val < i.val + 1)) :
    kpRootShape r (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r (kpMaximalJacquetShape r i)) w) = B.flatten S := by
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r (kpMaximalJacquetShape r i)
  have hw' : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w := by
    simpa only [I, J, kpRootShape_leviRootSubsetEquiv] using hw
  have he (a b : Fin r) : kpBlock (vanishingRoots I J w) a = kpBlock (vanishingRoots I J w) b ↔
      blockIndex (B.flatten S) a = blockIndex (B.flatten S) b := by
    rw [kpBlock_vanishingRoots_iff hw']
    have hroot (C : BlockShape r) (x y : Fin r) :
        kpBlock (BlockShape.leviRootSubsetEquiv r C) x = kpBlock (BlockShape.leviRootSubsetEquiv r C) y ↔
        blockIndex C x = blockIndex C y := by
      unfold kpBlock
      exact iff_of_eq (congrArg (fun T => blockIndex T x = blockIndex T y)
        (kpRootShape_leviRootSubsetEquiv r C))
    rw [hroot B, hroot (kpMaximalJacquetShape r i), kpMaximalJacquetShape, blockIndex_ofPair_eq_iff]
    by_cases h : blockIndex B a = blockIndex B b
    · let j := blockIndex B b
      obtain ⟨x, hx⟩ := exists_index_of_blockIndex_eq B h
      obtain ⟨y, hy⟩ := exists_index_of_blockIndex_eq B (rfl : blockIndex B b = j)
      rw [and_iff_right h, ← hy, ← hx, blockIndex_flatten_index_eq_iff, hS]
    · exact iff_of_false (fun h' => h h'.1) fun h' => h (by
        rw [blockIndex_eq_flatten B S, blockIndex_eq_flatten B S b, h'])
  apply blockWeyl_injective
  ext v
  exact forall_congr' (fun a => he (v a) a)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The spectral condition on source Jacquet modules for the geometric filtration.
The central element has the diagonal projection obtained by permuting the cut. -/
def HasDiscOnSourceCuts (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)
    (τ : letI := D.topology; SmoothRep.{0,u,u} ℂ (leviPreimage B σ)) : Prop :=
  letI := D.topology
  let I := BlockShape.leviRootSubsetEquiv r B
  let ρ := SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv r B)) τ
  ∀ (i : Fin (r-1)) (w : Equiv.Perm (Fin r)), IsMinimalRepresentative B (kpMaximalJacquetShape r i) w →
    let J := BlockShape.leviRootSubsetEquiv r (kpMaximalJacquetShape r i)
    let A := vanishingRoots I J w
    ∀ y : kpStandardLevi σ A, y ∈ Subgroup.center _ →
      projection σ y.val = diagonalUnits (fun a => if (w a).val < i.val + 1 then
        (LocalFieldData.ofInstances F).uniformizerUnit ^ n else 1) →
      HasUnitDiscSpectrum (((kpLeviJacquet σ D hn (vanishingRoots_subset (I := I) (J := J)
        (w := w))).obj ρ).representation y)

section Tensor

variable (B : BlockShape r)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)

local notation "Dᵢ" => fun i => D (B.size i)
set_option maxHeartbeats 1600000 in
/-- The factor bounds give the spectral condition on every source intersection. -/
theorem sourceCuts_of_tensor
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (hirr : ∀ j, letI := (D (B.size j)).topology; (π j).obj.IsIrreducible)
    (hunit : ∀ j, letI := (D (B.size j)).topology;
      Nonempty (UnitaryCentralCharacter (π j).obj.representation))
    (hbound : ∀ j, HasBoundedKPMaximalJacquetSpectra ((G) (B.size j)) (D (B.size j)) hn ε (π j)) :
    HasDiscOnSourceCuts σ (D r) hn B τ.obj := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let I := BlockShape.leviRootSubsetEquiv r B
  intro i w hw J A y hy hproj
  choose S z hz using fun j => exists_inner_ray ((G) (B.size j)) (D (B.size j)) hn ε (π j)
    (B.positive j) (hirr j) (hunit j) (hbound j) (fun a => (w (B.index j a)).val < i.val + 1)
    (fun a b hab hb => lt_of_le_of_lt (Fin.le_def.mp ((hw.1 j).monotone hab)) hb)
  have hS : kpRootShape r A = B.flatten S := cut_refinement_shape B S i w hw (fun j => (hz j).1)
  let e := kpShapeLeviEquiv σ (D r) A hS
  let hAI : A ⊆ I := vanishingRoots_subset
  let ej := refinedCoveredFineJacquetKPLeviIso σ (D r) hn B S hAI hS
    (kpRootShape_leviRootSubsetEquiv r B) τ.obj
  apply HasUnitDiscSpectrum.of_equiv (SmoothRep.equivOfIso ej).symm y
  have hy' : e y ∈ Subgroup.center (leviPreimage (B.flatten S) σ) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hy x]
  refine unitDisc_refinedCoveredFineJacquet B S K hn H c ε D m hB π τ ω hτ z
    (fun j => (hz j).2.2.1) (fun j => (hz j).2.2.2) (e y) hy' ?_
  let t (a : Fin r) : Fˣ := if (w a).val < i.val + 1 then
    (LocalFieldData.ofInstances F).uniformizerUnit ^ n else 1
  have hdiag : (fun j => projection ((G) (B.size j)) (z j).val) =
      (fun j => diagonalUnits (fun a => t (B.index j a))) := funext fun j => (hz j).2.1
  have he : (e y).val = y.val := kpShapeLeviEquiv_coe σ (D r) A hS y
  rw [he, hproj, hdiag, leviEmbedding_diagonalUnits]
  change diagonalUnits t = _
  congr 1
  funext a
  exact congrArg t (B.indexEquiv.apply_symm_apply a).symm

end Tensor

end Langlands.KazhdanPatterson
