import Langlands.Covering.KazhdanPatterson.KPRefinedJacquetQuotientLengths
import Langlands.Covering.KazhdanPatterson.KPSegmentProductUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor

/-! # Jacquet length bounds from embeddings in two-factor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

omit [NeZero n] in
/-- The length of a one-block Jacquet module is the length of the original
representation, by the whole-Levi identification. -/
theorem kpJacquetLength_oneBlock {r : ℕ} (hr : 0 < r) (V : 𝓡 r) :
    kpJacquetLength (𝒢 r) (D r) hn ε (CuspidalSupport.LeviAdmissibility.oneBlock r hr) V =
      (letI := (D r).topology; repLength V.obj.representation) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let e := kpShapeLeviEquiv (𝒢 r) (D r) Finset.univ (kpRootShape_univ_eq_oneBlockShape r hr)
  let f := kpWholeLeviEquiv (𝒢 r) (D r)
  exact (repLength_congr (SmoothRep.equivOfIso
      (oneBlockJacquetIso hr (K r) hn H c (D r) ε V))).trans
      ((repLength_comp_surjective _ e.symm.toMonoidHom e.symm.surjective).trans
        (repLength_comp_surjective _ f.toMonoidHom f.surjective))

include hA in
private theorem coverScalarPower_action_eq {r : ℕ} (X : 𝓡 r)
    (hX : letI := (D r).topology; X.obj.IsIrreducible) (a : Fˣ) :
    letI := (D r).topology
    ∀ x : X.obj, X.obj.representation (coverScalarPower (𝒢 r) n a) x =
      ((ε.val (coverScalarPower (𝒢 r) n a).left : ℂ) * kpScalarPowerValue X a) • x := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_genuine X hX
  let z : Subgroup.center (𝒢 r).Extension :=
    ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩
  let x₀ := coverScalarPower (𝒢 r) n a
  have hz : inl (𝒢 r) x₀.left * z.val = x₀ := by
    change inl (𝒢 r) x₀.left *
      NormalizedTwoCocycle.Extension.sectionMap (𝒢 r) (GeneralLinear.scalar (a ^ n)) = x₀
    rw [← projection_coverScalarPower (𝒢 r) n a]
    exact inl_mul_sectionMap (𝒢 r) x₀
  intro x
  change X.obj.representation x₀ x = _
  have hact : X.obj.representation z.val x = (ω z : ℂ) • x := hω z x
  rw [← hz, map_mul, Module.End.mul_apply, X.coefficient_action, hact, smul_smul]
  rw [kpScalarPowerValue_eq_character X hX ω hω hA a]

omit [NeZero n] in
private theorem inducingTensor_of_embedding {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P X : 𝓡 r}
    (m : KPShapeComparison (K := K) (H := H) (c := c) B)
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hsub : letI := (D r).topology; X.obj.IsSubrepresentation P.obj) :
    ∃ τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B,
      IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m
        hA (fun i => D (B.size i)) hB π ω τ ∧
      (letI := (D r).topology
       X.obj.IsSubrepresentation ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨m', τ, hτ, ⟨e⟩⟩ := hP
  exact ⟨τ, (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hB) (m := m') (m' := m) (π := π) (ω := ω) (τ := τ)).mp hτ,
    hsub.trans_iso ((ObjectProperty.ι _).mapIso e.symm)⟩

section Pair

variable {r d s : ℕ} {hd : 0 < d} {hs : 0 < s} {h : d + s = r}

set_option hygiene false in
local notation "B" => BlockShape.ofPair d s hd hs h

omit [NeZero n] in
/-- The product of the two Jacquet lengths within the blocks of the coarse Levi. -/
def kpPairFactorJacquetLength (Q : BlockRefinement B) (X : 𝓡 d) (Y : 𝓡 s) : ℕ∞ :=
  kpJacquetLength (𝒢 d) (D d) hn ε (Q (0 : Fin 2)) X *
    kpJacquetLength (𝒢 s) (D s) hn ε (Q (1 : Fin 2)) Y

omit [NeZero n] in
private theorem repLength_refined_of_pair_tensor
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    (Q : BlockRefinement B) {X : 𝓡 d} {Y : 𝓡 s}
    (hX : letI := (D d).topology; X.obj.IsIrreducible)
    (hY : letI := (D s).topology; Y.obj.IsIrreducible)
    {m : KPShapeComparison (K := K) (H := H) (c := c) B}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B}
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K ((B).size i)) H c m hA (fun i => D ((B).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun t => 𝓡 t) hd hs h X Y) ω τ) :
    letI := (D r).topology
    repLength ((refinedCoveredFineJacquetFunctor B Q (𝒢 r) (D r) hn).obj τ.obj).representation =
      kpPairFactorJacquetLength (hn := hn) Q X Y := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  rw [hLength B Nat.zero_lt_two Q m _ ω τ (blockPairFamily_isIrreducible hd hs h X Y hX hY) hτ]
  change (∏ i : Fin 2, kpJacquetLength (𝒢 ((B).size i)) (D ((B).size i)) hn ε (Q i)
    (blockPairFamily (T := fun t => 𝓡 t) hd hs h X Y i)) = _
  rw [Fin.prod_univ_two]
  rfl

omit [NeZero n] in
set_option maxHeartbeats 1300000 in
/-- An irreducible representation in a two-factor product has fine Jacquet length
at least the product of the two factor Jacquet lengths. -/
theorem IsSubrepresentationOfKPPairProduct.kpPairFactorJacquetLength_le
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    (Q : BlockRefinement B) {X : 𝓡 d} {Y : 𝓡 s} {V : 𝓡 r}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    (hX : letI := (D d).topology; X.obj.IsIrreducible)
    (hY : letI := (D s).topology; Y.obj.IsIrreducible)
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    (hsub : letI := (D r).topology
      ∃ P : 𝓡 r, IsKPPairProduct (hn := hn) (hA := hA) hd hs h X Y ω P ∧
        V.obj.IsSubrepresentation P.obj) :
    kpPairFactorJacquetLength (hn := hn) Q X Y ≤
      kpJacquetLength (𝒢 r) (D r) hn ε ((B).flatten Q) V := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨P, ⟨m, τ, hτ, ⟨e⟩⟩, hVP⟩ := hsub
  rw [← repLength_refined_of_pair_tensor hLength Q hX hY hτ]
  exact kpJacquetLength_ge_of_induction_embedding (𝒢 r) (D r) hn ε B Q V hV τ hτ.1
    (hVP.trans_iso ((ObjectProperty.ι _).mapIso e.symm))

set_option maxHeartbeats 1600000 in
/-- When the first factors have distinct scalar power values, the two products
give a sum bound for the fine Jacquet length of their common irreducible
subrepresentation. -/
theorem IsSubrepresentationOfKPPairProduct.add_kpPairFactorJacquetLength_le
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    (Q : BlockRefinement B) {X₁ X₂ : 𝓡 d} {Y₁ Y₂ : 𝓡 s} {V : 𝓡 r}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    (hX₁ : letI := (D d).topology; X₁.obj.IsIrreducible)
    (hX₂ : letI := (D d).topology; X₂.obj.IsIrreducible)
    (hY₁ : letI := (D s).topology; Y₁.obj.IsIrreducible)
    (hY₂ : letI := (D s).topology; Y₂.obj.IsIrreducible)
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    (hsub₁ : letI := (D r).topology
      ∃ P : 𝓡 r, IsKPPairProduct (hn := hn) (hA := hA) hd hs h X₁ Y₁ ω P ∧
        V.obj.IsSubrepresentation P.obj)
    (hsub₂ : letI := (D r).topology
      ∃ P : 𝓡 r, IsKPPairProduct (hn := hn) (hA := hA) hd hs h X₂ Y₂ ω P ∧
        V.obj.IsSubrepresentation P.obj)
    (a : Fˣ) (ha : kpScalarPowerValue X₁ a ≠ kpScalarPowerValue X₂ a) :
    kpPairFactorJacquetLength (hn := hn) Q X₁ Y₁ + kpPairFactorJacquetLength (hn := hn) Q X₂ Y₂ ≤
      kpJacquetLength (𝒢 r) (D r) hn ε ((B).flatten Q) V := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨P, ⟨m, τ₁, hτ₁, ⟨e⟩⟩, hVP⟩ := hsub₁
  obtain ⟨P', hP', hVP'⟩ := hsub₂
  obtain ⟨τ₂, hτ₂, hVτ₂⟩ := inducingTensor_of_embedding m hP' hVP'
  let z := coveredLeviBlockScalarPower B (𝒢 r) (fun i => K ((B).size i)) H c m n (0 : Fin 2) a
  let k := (ε.val (coverScalarPower (𝒢 d) n a).left : ℂ)
  have hk : k ≠ 0 := Units.ne_zero _
  have hscalar : k * kpScalarPowerValue X₁ a ≠ k * kpScalarPowerValue X₂ a :=
    fun heq => ha (mul_left_cancel₀ hk heq)
  have act₁ := IsGenuineMetaplecticTensorProduct.blockScalarPower_action B n (𝒢 r) hn (D r) ε
    (fun i => K ((B).size i)) H c m hA (fun i => D ((B).size i)) Nat.zero_lt_two
    hτ₁ (0 : Fin 2) a (k * kpScalarPowerValue X₁ a)
    (coverScalarPower_action_eq (hA := hA) X₁ hX₁ a)
  have act₂ := IsGenuineMetaplecticTensorProduct.blockScalarPower_action B n (𝒢 r) hn (D r) ε
    (fun i => K ((B).size i)) H c m hA (fun i => D ((B).size i)) Nat.zero_lt_two
    hτ₂ (0 : Fin 2) a (k * kpScalarPowerValue X₂ a)
    (coverScalarPower_action_eq (hA := hA) X₂ hX₂ a)
  rw [← repLength_refined_of_pair_tensor hLength Q hX₁ hY₁ hτ₁,
    ← repLength_refined_of_pair_tensor hLength Q hX₂ hY₂ hτ₂]
  exact kpJacquetLength_ge_of_two_induction_embeddings (𝒢 r) (D r) hn ε B Q V hV
    τ₁ τ₂ hτ₁.1 hτ₂.1 (hVP.trans_iso ((ObjectProperty.ι _).mapIso e.symm)) hVτ₂ z
    hscalar act₁ act₂

end Pair

end Langlands.KazhdanPatterson
