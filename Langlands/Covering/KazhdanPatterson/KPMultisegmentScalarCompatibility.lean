import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.BlockTensorScalarPowers
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder

/-! # Compatible multisegment characters on scalar powers

For a nonempty enumeration of a genuine multisegment, compatibility of a character of the
centre of the ambient cover is read off from the cuspidal refinement. The character must be
genuine, and its value at the canonical lift of `a ^ n I` must be the product, over all
segments and all their members, of the scalar by which the lift of `a ^ n I` acts on the
member. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open KPCuspidalSegment (memberClass)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

omit [NeZero n] in
/-- For a nonempty enumeration, compatibility with `ω` is compatibility with the restricted
block tensor of the cuspidal refinement for any one fixed comparison cochain. -/
theorem KPMultisegmentOrdering.isCompatible_iff_of_comparison
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ) :
    letI : TopologicalSpace (G r).Extension := (D r).topology
    d.IsCompatible ω ↔
      CentralCharacterCompatible (coveredLeviAmbientCenter d.cuspidalShape (G r))
        (coveredLeviPowerSubgroup d.cuspidalShape n (G r))
        (coveredLeviCenterCharacter d.cuspidalShape (G r) ω)
        (coveredLeviBlockPowerTensor d.cuspidalShape n (G r) hn (D r) ε
          (fun i => K (d.cuspidalShape.size i)) H c m₀ hA (fun i => D (d.cuspidalShape.size i))
          (d.cuspidalShape_length_pos hd) d.cuspidalFactors).obj.representation := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  let C := d.cuspidalShape
  let κ' (i : Fin C.length) := K (C.size i)
  let D' (i : Fin C.length) := D (C.size i)
  let : ∀ i, TopologicalSpace (powerFactorPreimage C n κ' H c i) := fun i =>
    powerFactorPreimageTopology C n κ' H c i (D' i)
  let V := fun i => (blockPowerRestriction C n ε κ' H c D' i).obj (d.cuspidalFactors i)
  have hC := d.cuspidalShape_length_pos hd
  constructor
  · rintro (⟨hp, m', h⟩ | ⟨h0, _⟩)
    · have heq := coveredLeviPowerTensor_eq C (G r) κ' H c m' m₀ n hn hA (D r) ε D' hC V
      change CentralCharacterCompatible (coveredLeviAmbientCenter C (G r))
        (coveredLeviPowerSubgroup C n (G r)) (coveredLeviCenterCharacter C (G r) ω)
        (coveredLeviPowerTensor C n (G r) hn (D r) ε κ' H c m' hA D' hC V).obj.representation at h
      rw [heq] at h
      exact h
    · omega
  · intro h
    exact Or.inl ⟨hd, m₀, h⟩

/-- The value of `scalarPowerClassValue` at `a` on the isomorphism class of the `i`-th factor
of a family of genuine representations of the block covers. For a nonzero factor on which the
lift of `a ^ n I` acts by a scalar, this value is that scalar; otherwise it is zero. For
irreducible factors, see `kpBlockScalar_acts`. -/
def kpBlockScalar (B : BlockShape r)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (a : Fˣ) (i : Fin B.length) : ℂ :=
  letI : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
  scalarPowerClassValue G D n a ⟨B.size i, (π i).obj.isoClass⟩

include hA in
/-- On an irreducible factor the lift of `a ^ n I` acts by `kpBlockScalar`. -/
theorem kpBlockScalar_acts (B : BlockShape r)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (a : Fˣ) (i : Fin B.length) :
    letI : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
    ∀ v : (π i).obj,
      (π i).obj.representation (scalarPowerLift (G (B.size i)) n a) v = kpBlockScalar B π a i • v := by
  let : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
  obtain ⟨_, hact⟩ := scalarPowerClassValue_acts G D n hA (B.size i) a (π i).obj (hirr i)
  exact hact

/-- For a block shape of the Kazhdan–Patterson covers with an identity comparison cochain and
irreducible genuine block factors, the compatible characters of the ambient centre are the
genuine characters whose value at the lift of `a ^ n I` is the product of the block scalars. -/
theorem kpBlockTensor_compatible_iff_blockScalar (B : BlockShape r)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hB : 0 < B.length) (hr : 0 < r)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (hσ : ∀ t u : Fin r → Fˣ, G r (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (ω : Subgroup.center (G r).Extension →* ℂˣ) :
    letI : TopologicalSpace (G r).Extension := (D r).topology
    CentralCharacterCompatible (coveredLeviAmbientCenter B (G r)) (coveredLeviPowerSubgroup B n (G r))
        (coveredLeviCenterCharacter B (G r) ω)
        (coveredLeviBlockPowerTensor B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
          (fun i => D (B.size i)) hB π).obj.representation ↔
      (∀ a, ω ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a) ∧
        ∀ a : Fˣ, (ω ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ) =
          ∏ i, kpBlockScalar B π a i :=
  coveredLeviBlockPowerTensor_compatible_iff_scalarPowerLift B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π hr hskew hrad hσ hirr hm
    (kpBlockScalar B π) (kpBlockScalar_acts (hA := hA) B π hirr) ω

omit [NeZero n] in
/-- The `j`-th block of the cuspidal refinement has the rank of the segment containing the
`j`-th cuspidal member. -/
theorem KPMultisegmentOrdering.cuspidalShape_size_eq
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (j : Fin d.cuspidalShape.length) :
    d.cuspidalShape.size j = (d.segments (d.cuspidalIndex j).1).val.rank := rfl

omit [NeZero n] in
/-- On the cuspidal refinement, the block scalar of the `j`-th factor is the scalar value of the
corresponding member of its segment. -/
theorem KPMultisegmentOrdering.kpBlockScalar_cuspidalFactors
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (a : Fˣ)
    (j : Fin d.cuspidalShape.length) :
    kpBlockScalar d.cuspidalShape d.cuspidalFactors a j = scalarPowerClassValue G D n a
      (memberClass (d.segments (d.cuspidalIndex j).1) (d.cuspidalIndex j).2) := rfl

omit [NeZero n] in
/-- The product of the block scalars of the cuspidal refinement is the multisegment scalar
product. -/
theorem KPMultisegmentOrdering.prod_kpBlockScalar
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (a : Fˣ) :
    ∏ j, kpBlockScalar d.cuspidalShape d.cuspidalFactors a j = d.multisegment.scalarProduct a := by
  let f (x : (i : Fin d.length) × Fin (d.segments i).val.length) : ℂ :=
    scalarPowerClassValue G D n a (memberClass (d.segments x.1) x.2)
  calc
    _ = ∏ j, f (d.cuspidalIndex j) :=
      Finset.prod_congr rfl fun j _ => d.kpBlockScalar_cuspidalFactors a j
    _ = ∏ x : (i : Fin d.length) × Fin (d.segments i).val.length, f x :=
      Equiv.prod_comp d.cuspidalIndex f
    _ = ∏ i, segmentScalarProduct a (d.segments i) := Fintype.prod_sigma _
    _ = _ := by
      simp only [KPMultisegment.scalarProduct, KPMultisegmentOrdering.multisegment,
        Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- On a nonempty enumeration whose cuspidal refinement has a comparison with identity
cochain, the compatible characters of the ambient centre are the genuine characters whose
value at the lift of each `a ^ n I` is the multisegment scalar product. -/
theorem KPMultisegmentOrdering.isCompatible_iff_scalarProduct
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (htorus : ∀ s (t u : Fin s → Fˣ), G s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (ω : Subgroup.center (G r).Extension →* ℂˣ) :
    d.IsCompatible ω ↔
      (∀ a, ω ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a) ∧
        ∀ a : Fˣ, (ω ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ) =
          d.multisegment.scalarProduct a := by
  have hC := d.cuspidalShape_length_pos hd
  have hr : 0 < r := by
    let i : Fin d.cuspidalShape.length := ⟨0, hC⟩
    have hle : d.cuspidalShape.size i ≤ ∑ j, d.cuspidalShape.size j :=
      Finset.single_le_sum (f := d.cuspidalShape.size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [d.cuspidalShape.sum_eq] at hle
    exact lt_of_lt_of_le (d.cuspidalShape.positive i) hle
  refine (d.isCompatible_iff_of_comparison hd m₀ ω).trans ?_
  refine (kpBlockTensor_compatible_iff_blockScalar d.cuspidalShape m₀ hm₀ hC hr d.cuspidalFactors
    d.cuspidalFactor_isIrreducible hskew hrad (htorus r) ω).trans ?_
  exact and_congr_right fun _ => forall_congr' fun a =>
    ⟨fun h => h.trans (d.prod_kpBlockScalar a), fun h => h.trans (d.prod_kpBlockScalar a).symm⟩

end Langlands.KazhdanPatterson
