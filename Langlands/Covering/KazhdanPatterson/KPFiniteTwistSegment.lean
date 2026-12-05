import Langlands.Covering.KazhdanPatterson.KPFiniteTwistTensor
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso

/-! # Finite determinant twists of cuspidal segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

private abbrev finiteTwistAtRank (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) (r : ℕ) :
    letI := (D r).topology
    GenuineSmoothRep.{u, u, u} (inl (σ r)) ε ⥤ GenuineSmoothRep.{u, u, u} (inl (σ r)) ε :=
  letI := (D r).topology
  kpDeterminantTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
    (projection_inl (σ r)) n hn ε χ hχ

private abbrev realTwistAtRank (r : ℕ) (s : ℝ) :
    letI := (D r).topology
    GenuineSmoothRep.{u, u, u} (inl (σ r)) ε ⥤ GenuineSmoothRep.{u, u, u} (inl (σ r)) ε :=
  letI := (D r).topology
  kpRealPowerTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
    (projection_inl (σ r)) ε s

/-- The two determinant twists commute as actual genuine representation isomorphisms. -/
def kpRealFiniteTwistCommIso (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) {r : ℕ} (s : ℝ)
    (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (σ r)) ε) :
    letI := (D r).topology
    (realTwistAtRank K H c D ε r s).obj ((finiteTwistAtRank hn K H c D ε χ hχ r).obj ρ) ≅
      (finiteTwistAtRank hn K H c D ε χ hχ r).obj ((realTwistAtRank K H c D ε r s).obj ρ) := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  apply ObjectProperty.isoMk
  apply SmoothRep.mkIso
  apply equivOfRepresentationEq
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  exact smul_comm (kpRealPowerCharacter (projection (σ r)) s g : ℂ)
    (kpDeterminantCharacter (projection (σ r)) χ g : ℂ) (ρ.obj.representation g v)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite determinant twist preserves the positive reducibility exponent.
It preserves the inducing tensor tests because the block-power restrictions agree. -/
theorem IsKPReducibilityExponent.determinantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) {r : ℕ} (hr : 0 < r)
    (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (σ r)) ε) {s₀ : ℝ}
    (h : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) :
    IsKPReducibilityExponent hn hA K H c D ε hr
      ((finiteTwistAtRank hn K H c D ε χ hχ r).obj ρ) s₀ := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : TopologicalSpace (σ (r + r)).Extension := (D (r + r)).topology
  let B := Shahidi.twoBlocks r r hr hr
  let κ (i : Fin B.length) := K (B.size i)
  let Dᵢ (i : Fin B.length) := D (B.size i)
  let ρ' := (finiteTwistAtRank hn K H c D ε χ hχ r).obj ρ
  refine ⟨h.1, ?_⟩
  intro m s ω τ hτ
  let T (b : ℕ) := letI := (D b).topology; GenuineSmoothRep.{u, u, u} (inl (σ b)) ε
  let π := twoBlocksFamily (T := T) hr hr ρ ((realTwistAtRank K H c D ε r s).obj ρ)
  let π' := twoBlocksFamily (T := T) hr hr ρ' ((realTwistAtRank K H c D ε r s).obj ρ')
  let πχ := kpBlockDeterminantTwist B n hn ε κ H c Dᵢ π χ hχ
  change IsGenuineMetaplecticTensorProduct B n (σ (r + r)) hn (D (r + r)) ε
    κ H c m hA Dᵢ Nat.zero_lt_two π' ω τ at hτ
  have e (i : Fin B.length) : letI := (Dᵢ i).topology; π' i ≅ πχ i := by
    refine Fin.cases (n := 1) ?_ (fun j => ?_) i
    · exact Iso.refl _
    · have hzero : j = 0 := Subsingleton.elim _ _
      subst j
      exact kpRealFiniteTwistCommIso hn K H c D ε χ hχ s ρ
  have hτ' := IsGenuineMetaplecticTensorProduct.of_block_isos B n (σ (r + r)) hn
    (D (r + r)) ε κ H c m hA Dᵢ Nat.zero_lt_two e hτ
  exact h.2 m s ω τ ((IsGenuineMetaplecticTensorProduct.blockDeterminantTwist_iff
    B n (σ (r + r)) hn (D (r + r)) ε κ H c m hA Dᵢ Nat.zero_lt_two π χ hχ ω τ).mp hτ')

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic bases have the same reducibility tests. -/
theorem IsKPReducibilityExponent.of_baseIso (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) {r : ℕ} (hr : 0 < r)
    {ρ ρ' : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (σ r)) ε} {s₀ : ℝ}
    (e : letI := (D r).topology; ρ ≅ ρ')
    (h : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) :
    IsKPReducibilityExponent hn hA K H c D ε hr ρ' s₀ := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : TopologicalSpace (σ (r + r)).Extension := (D (r + r)).topology
  let B := Shahidi.twoBlocks r r hr hr
  let κ (i : Fin B.length) := K (B.size i)
  let Dᵢ (i : Fin B.length) := D (B.size i)
  refine ⟨h.1, ?_⟩
  intro m s ω τ hτ
  let T (b : ℕ) := letI := (D b).topology; GenuineSmoothRep.{u, u, u} (inl (σ b)) ε
  let R := realTwistAtRank K H c D ε r s
  let π := twoBlocksFamily (T := T) hr hr ρ (R.obj ρ)
  let π' := twoBlocksFamily (T := T) hr hr ρ' (R.obj ρ')
  change IsGenuineMetaplecticTensorProduct B n (σ (r + r)) hn (D (r + r)) ε
    κ H c m hA Dᵢ Nat.zero_lt_two π' ω τ at hτ
  have j (i : Fin B.length) : letI := (Dᵢ i).topology; π' i ≅ π i := by
    refine Fin.cases (n := 1) ?_ (fun j => ?_) i
    · exact e.symm
    · have hzero : j = 0 := Subsingleton.elim _ _
      subst j
      exact R.mapIso e.symm
  exact h.2 m s ω τ (IsGenuineMetaplecticTensorProduct.of_block_isos B n (σ (r + r)) hn
    (D (r + r)) ε κ H c m hA Dᵢ Nat.zero_lt_two j hτ)

/-- Twists through the determinant preserve vanishing of the covered proper Jacquet quotients. -/
theorem IsKPQuasicuspidal.determinantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) {r : ℕ}
    (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (σ r)) ε)
    (h : letI := (D r).topology; IsKPQuasicuspidal (σ r) (D r) hn ρ.obj.representation) :
    letI := (D r).topology
    IsKPQuasicuspidal (σ r) (D r) hn ((finiteTwistAtRank hn K H c D ε χ hχ r).obj ρ).obj.representation := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  intro B hB
  let T := kpParabolicTriple (σ r) (D r) hn B
  let ρ' := ((finiteTwistAtRank hn K H c D ε χ hχ r).obj ρ).obj.representation
  have e : ρ'.comp T.U.subtype = ρ.obj.representation.comp T.U.subtype := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro w
    change (χ (GeneralLinear.determinant (projection (σ r) x.val)) : ℂ) •
      ρ.obj.representation x.val w = ρ.obj.representation x.val w
    rw [det_projection_eq_one_of_mem_kpRadical (σ r) (D r) hn B x.property, map_one, Units.val_one, one_smul]
  change Subsingleton (Representation.Coinvariants (ρ'.comp T.U.subtype))
  rw [e]
  exact h B hB

/-- Apply the finite determinant twist to the base of a genuine segment. -/
def KPSegment.determinantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (Δ : KPSegment.{u, u, u} σ D ε) : KPSegment.{u, u, u} σ D ε :=
  { Δ with base := (finiteTwistAtRank hn K H c D ε χ hχ Δ.rank).obj Δ.base }

/-- A finite determinant twist of a cuspidal segment is a cuspidal segment. -/
def KPCuspidalSegment.determinantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    KPCuspidalSegment.{u, u} hn hA K H c D ε := by
  let r := Δ.val.rank
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  refine ⟨Δ.val.determinantTwist hn K H c D ε χ hχ, ⟨?_, ?_⟩, ?_⟩
  · exact (SmoothRep.isIrreducible_twist_iff (kpDeterminantCharacter (projection (σ r)) χ)
      (isOpen_ker_kpDeterminantCharacter (projection (σ r)) (D r).continuous_projection n hn χ hχ)
      Δ.val.base.obj).mpr Δ.property.1.1
  · exact IsKPQuasicuspidal.determinantTwist hn K H c D ε χ hχ
      Δ.val.base Δ.property.1.2
  · exact IsKPReducibilityExponent.determinantTwist hn K H c D ε χ hχ hA
      Δ.val.rank_pos Δ.val.base Δ.property.2

@[simp]
theorem KPCuspidalSegment.determinantTwist_val (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    (Δ.determinantTwist hn K H c D ε χ hχ hA).val = Δ.val.determinantTwist hn K H c D ε χ hχ := rfl

/-- Apply a finite determinant twist to a ranked smooth isomorphism class. -/
def KPSegment.supportClassDeterminantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) :
    (Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (σ r).Extension) →
    (Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (σ r).Extension) :=
  fun ⟨r, V⟩ =>
    letI := (D r).topology
    ⟨r, V.twist (kpDeterminantCharacter (projection (σ r)) χ)
      (isOpen_ker_kpDeterminantCharacter (projection (σ r)) (D r).continuous_projection n hn χ hχ)⟩

/-- Finite twisting of a segment takes its support to the image of its ranked support. -/
theorem KPSegment.support_determinantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (Δ : KPSegment.{u, u, u} σ D ε) :
    (Δ.determinantTwist hn K H c D ε χ hχ).support =
      supportClassDeterminantTwist hn K H c D χ hχ '' Δ.support := by
  let _ : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
  let _ : TopologicalSpace (σ (Δ.determinantTwist hn K H c D ε χ hχ).rank).Extension :=
    (D (Δ.determinantTwist hn K H c D ε χ hχ).rank).topology
  rw [KPSegment.support, KPSegment.support, ← Set.range_comp']
  congr 1
  funext j
  apply congrArg (Sigma.mk Δ.rank)
  exact (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(ObjectProperty.ι _).mapIso
    (kpRealFiniteTwistCommIso hn K H c D ε χ hχ (Δ.exponent * ((Δ.start : ℝ) + j.val)) Δ.base)⟩

/-- Inverse finite twisting cancels on ranked isomorphism classes. -/
theorem KPSegment.supportClassDeterminantTwist_leftInverse (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (hχ' : ∀ x, χ⁻¹ x ^ n = 1) : Function.LeftInverse
    (supportClassDeterminantTwist hn K H c D χ⁻¹ hχ')
    (supportClassDeterminantTwist hn K H c D χ hχ) := by
  rintro ⟨r, V⟩
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  induction V using Quotient.inductionOn with
  | h A =>
    apply congrArg (Sigma.mk r)
    apply (SmoothRep.isoClass_eq_iff _ _).mpr
    refine ⟨SmoothRep.mkIso (equivOfRepresentationEq ?_)⟩
    ext g v
    simp [Langlands.twist, smul_smul]

end Langlands.KazhdanPatterson
