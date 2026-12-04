import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.Covering.KazhdanPatterson.MetaplecticProductIrreducibilityInvariance
import Langlands.Representation.CommutatorTwistModel

/-! # Existence and related twists of realizations of one covered block tensor -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

private theorem exists_character_of_scalarAction {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (ρ : Representation ℂ G V)
    (h : ∀ g, ∃ c : ℂ, ∀ v, ρ g v = c • v) :
    ∃ χ : G →* ℂˣ, ∀ g v, ρ g v = (χ g : ℂ) • v := by
  choose c hc using h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hOne : c 1 = 1 := smul_left_injective ℂ hv (by
    show c 1 • v = (1 : ℂ) • v
    rw [← hc, map_one, Module.End.one_apply, one_smul])
  have hMul (g k : G) : c (g * k) = c g * c k := by
    apply smul_left_injective ℂ hv
    show c (g * k) • v = (c g * c k) • v
    rw [← hc, map_mul, Module.End.mul_apply, hc k, map_smul, hc g, smul_smul, mul_comm]
  have hNe (g : G) : c g ≠ 0 := by
    intro hg
    have h := hMul g g⁻¹
    rw [mul_inv_cancel, hOne, hg, zero_mul] at h
    exact one_ne_zero h
  exact ⟨{ toFun := fun g => Units.mk0 (c g) (hNe g)
           map_one' := Units.ext hOne
           map_mul' := fun g k => Units.ext (hMul g k) }, hc⟩

/-- Scalar action on the intersection with an abelian subgroup gives a
compatible character of that subgroup. -/
theorem exists_centralCharacterCompatible_of_scalars {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (Z N : Subgroup G)
    (hZ : ∀ a b : Z, a * b = b * a) (T : Representation ℂ N V)
    (h : ∀ (z : Z) (hz : z.val ∈ N), ∃ c : ℂ, ∀ v, T ⟨z.val, hz⟩ v = c • v) :
    ∃ ω : Z →* ℂˣ, CentralCharacterCompatible Z N ω T := by
  let L := N.subgroupOf Z
  let p := Z.subtype.subgroupComap N
  obtain ⟨χ, hχ⟩ := exists_character_of_scalarAction (T.comp p) (fun (l : L) =>
    h l.val l.property)
  have hcommutator (a b : Z) : a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup Z) := by
    rw [Subgroup.mem_bot, hZ a b, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨ω, hω, -⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ)
    (⊥ : Subgroup Z) L hcommutator χ (fun z hz => by
      have he : z = 1 := Subtype.ext (Subgroup.mem_bot.mp hz)
      rw [he]
      exact map_one χ)
  refine ⟨ω, fun z hz v => ?_⟩
  have h1 := hχ ⟨z, hz⟩ v
  rw [hω (⟨z, hz⟩ : L)]
  exact h1

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A] [Countable A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))
  (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)
  (hirr : ∀ i, letI := (Dᵢ i).topology; (π i).obj.IsIrreducible)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ e = a)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hκ : ∀ i (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

set_option quotPrecheck false

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π

set_option maxHeartbeats 800000 in
include hirr hr hskew hrad hσ hκ in
/-- Irreducible block data admit a metaplectic tensor realization for some
ambient central character. -/
theorem exists_isGenuineMetaplecticTensorProduct_some_centralCharacter :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (ω : Subgroup.center σ.Extension →* ℂˣ)
      (τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε), IsProduct ω τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let Z := coveredLeviAmbientCenter B σ
  let N := coveredLeviPowerSubgroup B e σ
  let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _
    (isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hirr)
  let : Nontrivial T := nontrivial_of_ne v 0 hv
  have hZ (a b : Z) : a * b = b * a :=
    Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp
      (Subgroup.mem_subgroupOf.mp a.property) (b.val : σ.Extension)).symm)
  have hact (z : Z) (hz : z.val ∈ N) : ∃ a : ℂ, ∀ v : T, T.representation ⟨z.val, hz⟩ v = a • v := by
    let z' := coveredLeviAmbientCenterEquiv B σ z
    have hz' : z'.val ∈ powerLeviPreimage B e σ :=
      (mem_coveredLeviPowerSubgroup_iff B e σ z.val).mp hz
    exact exists_scalar_coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π
      hirr hr hskew hrad hσ hκ z' hz'
  obtain ⟨ωZ, hωZ⟩ := exists_centralCharacterCompatible_of_scalars Z N hZ T.representation hact
  let ω := ωZ.comp (coveredLeviAmbientCenterEquiv B σ).symm.toMonoidHom
  have hω : CentralCharacterCompatible Z N (coveredLeviCenterCharacter B σ ω) T.representation := by
    intro z hz v
    change T.representation ⟨z.val, hz⟩ v =
      (ωZ ((coveredLeviAmbientCenterEquiv B σ).symm (coveredLeviAmbientCenterEquiv B σ z)) : ℂ) • v
    rw [MulEquiv.symm_apply_apply]
    exact hωZ z hz v
  exact ⟨ω, exists_isGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π hirr ω hω⟩

set_option maxHeartbeats 800000 in
include hirr hr hskew hrad hσ hκ in
/-- Two realizations of one block tensor differ by the restriction of an
ambient character trivial on the determinant-power subgroup. -/
theorem exists_twistIso_of_tensor_realizations
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id A) (B.leviEmbedding F))
    (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
    (τ τ' : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsProduct ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m' hexp Dᵢ hB π ω' τ') :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (χ : Induction.SmoothCharacter ℂ σ.Extension)
      (hχ : ∀ x ∈ determinantPowerPreimage σ e, χ.toMonoidHom x = 1),
      Nonempty (((coveredLeviDeterminantPowerTwist B e σ D ε χ hχ).obj τ) ≅ τ') := by
  let : TopologicalSpace σ.Extension := D.topology
  have hτ'₀ := (isGenuineMetaplecticTensorProduct_iff_of_comparison B e σ he D ε κ H c m m'
    hexp Dᵢ hB π ω' τ').mpr hτ'
  obtain ⟨χ, hω, hχ⟩ := exists_smoothCharacter_of_tensor_products B e σ he D ε κ H c m
    hexp Dᵢ hB π hirr hr hskew hrad hσ hκ ω ω' τ τ' hτ hτ'₀
  let X := (coveredLeviDeterminantPowerTwist B e σ D ε χ hχ).obj τ
  have hX : IsProduct ω' X := IsGenuineMetaplecticTensorProduct.determinantPowerTwist B e σ D ε
    he κ H c m hexp Dᵢ hB π ω ω' τ χ hχ hω hτ
  exact ⟨χ, hχ, nonempty_iso_of_isGenuineMetaplecticTensorProduct B e σ he D ε κ H c m
    hexp Dᵢ hB π hr hσ hκ hskew hrad hirr ω' X τ' hX hτ'₀⟩

end Langlands.KazhdanPatterson
