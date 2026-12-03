import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCentralCharacter
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Central characters of the cuspidal factors of a genuine multisegment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe uF uA uV uG

private theorem exists_character_of_scalar_action {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (h : ∀ g, ∃ a : ℂ, ∀ v, ρ g v = a • v) :
    ∃ χ : G →* ℂˣ, ∀ g v, ρ g v = (χ g : ℂ) • v := by
  choose a ha using h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hone : a 1 = 1 := by
    apply smul_left_injective ℂ hv
    change a 1 • v = (1 : ℂ) • v
    rw [← ha, map_one]
    simp
  have hmul (g h : G) : a (g * h) = a g * a h := by
    apply smul_left_injective ℂ hv
    change a (g * h) • v = (a g * a h) • v
    rw [← ha, map_mul, Module.End.mul_apply, ha g, ha h, smul_smul]
  have hne (g : G) : a g ≠ 0 := by
    intro hg
    simpa [hg, hone] using hmul g g⁻¹
  exact ⟨{ toFun := fun g => Units.mk0 _ (hne g)
           map_one' := Units.ext hone
           map_mul' := fun g h => Units.ext (hmul g h) }, ha⟩

section BlockTensor

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] [Countable A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)
  (hirr : ∀ i,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    (π i).obj.IsIrreducible)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ e = a)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hκ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

local notation "Tensor" => coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
local notation "PowerCenter" => (Subgroup.subgroupOf (powerLeviPreimage B e σ)
  (Subgroup.center (NormalizedTwoCocycle.Extension σ)))

private def powerCenterToCoveredLeviPower : PowerCenter →* coveredLeviPowerSubgroup B e σ :=
  (coveredLeviPowerEquiv B e σ).toMonoidHom.comp
    (((Subgroup.center σ.Extension).subtype.comp (PowerCenter).subtype).codRestrict
      (powerLeviPreimage B e σ) (fun z => z.property))

omit [Countable A] in
include hirr in
/-- The restricted block tensor of irreducible factors has nonzero carrier. -/
theorem coveredLeviBlockPowerTensor_nontrivial :
    letI : TopologicalSpace σ.Extension := D.topology
    Nontrivial (Tensor).obj := by
  let V : Fin B.length → Type uV := fun i =>
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    (π i).obj
  have hV (i : Fin B.length) : Nontrivial (V i) := by
    let : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    let := hirr i
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (twistedBlockCocycle B κ H c i).Extension)
      (π i).obj.representation.asModule
  change Nontrivial (PiTensorProduct ℂ V)
  exact FiniteTensor.nontrivial_piTensorProduct hV

include hirr hr hskew hrad hσ hκ in
private theorem exists_coveredLeviBlockPowerCentralCharacter :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ χ : PowerCenter →* ℂˣ, ∀ z v,
      (Tensor).obj.representation (powerCenterToCoveredLeviPower B e σ z) v = (χ z : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let := coveredLeviBlockPowerTensor_nontrivial B e σ he D ε κ H c m hexp Dᵢ hB π hirr
  apply exists_character_of_scalar_action
    ((Tensor).obj.representation.comp (powerCenterToCoveredLeviPower B e σ))
  intro z
  exact exists_scalar_coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ z.val z.property

/-- The scalar character of the restricted block tensor on the part of the ambient centre
in the determinant-power Levi. -/
def coveredLeviBlockPowerCentralCharacter : PowerCenter →* ℂˣ :=
  Classical.choose (exists_coveredLeviBlockPowerCentralCharacter B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ)

include hirr hr hskew hrad hσ hκ in
/-- The compatible characters are the extensions of the tensor's scalar character. -/
theorem coveredLeviBlockPowerCentralCharacter_compatible_iff
    (ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI : TopologicalSpace σ.Extension := D.topology
    CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
      (coveredLeviCenterCharacter B σ ω) (Tensor).obj.representation ↔
    ∀ z : PowerCenter, ω z.val =
      coveredLeviBlockPowerCentralCharacter B e σ he D ε κ H c m hexp Dᵢ hB π hirr hr hskew hrad hσ hκ z := by
  let : TopologicalSpace σ.Extension := D.topology
  let χ := coveredLeviBlockPowerCentralCharacter B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ
  have hχ (z : PowerCenter) (v : (Tensor).obj) :
      (Tensor).obj.representation (powerCenterToCoveredLeviPower B e σ z) v = (χ z : ℂ) • v :=
    Classical.choose_spec (exists_coveredLeviBlockPowerCentralCharacter B e σ he D ε κ H c m hexp Dᵢ hB π
      hirr hr hskew hrad hσ hκ) z v
  constructor
  · intro hω z
    let := coveredLeviBlockPowerTensor_nontrivial B e σ he D ε κ H c m hexp Dᵢ hB π hirr
    obtain ⟨v, hv⟩ := exists_ne (0 : (Tensor).obj)
    let z' := (coveredLeviAmbientCenterEquiv B σ).symm z.val
    have hz' : z'.val ∈ coveredLeviPowerSubgroup B e σ :=
      (mem_coveredLeviPowerSubgroup_iff B e σ z'.val).mpr z.property
    have heq : coveredLeviCenterCharacter B σ ω z' = ω z.val :=
      congrArg ω ((coveredLeviAmbientCenterEquiv B σ).apply_symm_apply z.val)
    have he : (⟨z'.val, hz'⟩ : coveredLeviPowerSubgroup B e σ) =
        powerCenterToCoveredLeviPower B e σ z := rfl
    have hact := hω z' hz' v
    rw [he, heq] at hact
    apply Units.ext
    exact smul_left_injective ℂ hv (hact.symm.trans (hχ z v))
  · intro hω z hz v
    let z' : PowerCenter := ⟨coveredLeviAmbientCenterEquiv B σ z,
      (mem_coveredLeviPowerSubgroup_iff B e σ z.val).mp hz⟩
    change (Tensor).obj.representation (powerCenterToCoveredLeviPower B e σ z') v = (ω z'.val : ℂ) • v
    rw [hχ z' v, hω z']

include hirr hr hskew hrad hσ hκ in
/-- The restricted tensor of irreducible blocks admits an ambient compatible character. -/
theorem exists_compatible_coveredLeviBlockPowerTensor :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ ω : Subgroup.center σ.Extension →* ℂˣ,
      CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
        (coveredLeviCenterCharacter B σ ω) (Tensor).obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let χ := coveredLeviBlockPowerCentralCharacter B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ
  have hcomm (a b : Subgroup.center σ.Extension) : a * b = b * a :=
    Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val)
  have hcommutator (a b : Subgroup.center σ.Extension) :
      a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup (Subgroup.center σ.Extension)) := by
    rw [hcomm a b, mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨ω, hω, _⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ)
    ⊥ PowerCenter hcommutator
    χ (fun z hz => by simpa using congrArg χ (Subtype.ext (Subgroup.mem_bot.mp hz) : z = 1))
  exact ⟨ω, (coveredLeviBlockPowerCentralCharacter_compatible_iff B e σ he D ε κ H c m hexp Dᵢ hB π
    hirr hr hskew hrad hσ hκ ω).mpr hω⟩

end BlockTensor

section CuspidalFactors

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- Every cuspidal factor of a multisegment enumeration is irreducible. -/
theorem KPMultisegmentOrdering.cuspidalFactor_isIrreducible
    (d : KPMultisegmentOrdering.{uF, uF} hn hA K H c D ε r) (i : Fin d.cuspidalShape.length) :
    letI : TopologicalSpace (G (d.cuspidalShape.size i)).Extension := (D (d.cuspidalShape.size i)).topology
    (d.cuspidalFactors i).obj.IsIrreducible := by
  let Δ := d.segments (d.cuspidalIndex i).1
  let j := (d.cuspidalIndex i).2
  let : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
  change (Δ.val.member j).obj.IsIrreducible
  change (Langlands.twist _ Δ.val.base.obj.representation).IsIrreducible
  exact (isIrreducible_twist_iff _ _).mpr Δ.property.1.1

/-- A nonempty multisegment admits a compatible character once its cuspidal
refinement is identified with the corresponding covered standard Levi. -/
theorem KPMultisegmentOrdering.exists_isCompatible_of_comparison [NeZero n]
    (d : KPMultisegmentOrdering.{uF, uF} hn hA K H c D ε r) (hd : 0 < d.length)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (htorus : ∀ s (t u : Fin s → Fˣ), G s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) :
    ∃ ω : Subgroup.center (G r).Extension →* ℂˣ, d.IsCompatible ω := by
  let B := d.cuspidalShape
  have hB := d.cuspidalShape_length_pos hd
  let i : Fin B.length := ⟨0, hB⟩
  have hle : B.size i ≤ ∑ j, B.size j :=
    Finset.single_le_sum (f := B.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [B.sum_eq] at hle
  let : TopologicalSpace (G r).Extension := (D r).topology
  obtain ⟨ω, hω⟩ := exists_compatible_coveredLeviBlockPowerTensor B n (G r) hn (D r) ε
    (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB d.cuspidalFactors
    d.cuspidalFactor_isIrreducible (lt_of_lt_of_le (B.positive i) hle) hskew hrad
    (htorus r) (fun j => htorus (B.size j))
  exact ⟨ω, Or.inl ⟨hd, m, hω⟩⟩

/-- The central-character clause for genuine irreducibles, in every rank. -/
theorem exists_centralCharacter_of_irreducible_genuine
    [NeZero n]
    (V : KPGenuineSmoothRep.{uV, uF} (G r) (D r).topology ε) :
    letI : TopologicalSpace (G r).Extension := (D r).topology
    V.obj.IsIrreducible → ∃ ω : Subgroup.center (G r).Extension →* ℂˣ,
      HasScalarCharacter V.obj.representation (Subgroup.center (G r).Extension).subtype ω := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  exact exists_centralCharacter_of_irreducible_localCover (G r) (D r) V.obj

end CuspidalFactors

end Langlands.KazhdanPatterson
