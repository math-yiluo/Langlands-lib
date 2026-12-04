import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof

/-! # Determinant twists of genuine multisegment realizations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "σ" => (CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))

/-- The ambient central character after a determinant twist. -/
def kpDeterminantTwistedCentralCharacter
    (ω : Subgroup.center (NormalizedTwoCocycle.Extension σ) →* ℂˣ) (χ : Fˣ →* ℂˣ) :
    Subgroup.center (NormalizedTwoCocycle.Extension σ) →* ℂˣ :=
  (kpDeterminantCharacter (projection σ) χ).comp (Subgroup.center (NormalizedTwoCocycle.Extension σ)).subtype * ω

private abbrev Rep := KPGenuineSmoothRep.{u, u} σ (D r).topology ε

variable (χ : Fˣ →* ℂˣ) (hχ : ∀ a, χ a ^ n = 1)

private def ambientTwistCharacter :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    Induction.SmoothCharacter ℂ (NormalizedTwoCocycle.Extension σ) :=
  letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  ⟨kpDeterminantCharacter (projection σ) χ,
    isOpen_ker_kpDeterminantCharacter (projection σ) (D r).continuous_projection n hn χ hχ⟩

local notation "T" => (kpDeterminantTwist (inl σ) (projection σ)
  (LocalSplitData.continuous_projection (D r)) (projection_inl σ) n hn ε χ hχ)
local notation "RepG" => (Rep (K := K) (H := H) (c := c) (D := D) (ε := ε) (r := r))
local notation "CenterChar" => (Subgroup.center (NormalizedTwoCocycle.Extension σ) →* ℂˣ)
local notation "ωTwist" => (kpDeterminantTwistedCentralCharacter (K := K) (H := H) (c := c) (r := r))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hχ in
private theorem ambientTwistCharacter_on_power (x : (NormalizedTwoCocycle.Extension σ)) (hx : x ∈ determinantPowerPreimage σ n) :
    kpDeterminantCharacter (projection σ) χ x = 1 :=
  MonoidHom.mem_ker.mp (comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter
    (projection σ) n χ hχ hx)

/-- A finite-order ambient determinant twist can be realized by twisting the
inducing tensor at the corresponding ambient central character. -/
theorem kpDeterminantTwist_induced_product {B : BlockShape r} (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      σ (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : CenterChar) (P : RepG)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (ht : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε (fun i => K (B.size i)) H c
      m hA (fun i => D (B.size i)) hB π ω τ)
    (hP : letI := (D r).topology; Nonempty (P ≅ (kpNormalizedInduction σ (D r) hn ε B).obj τ)) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    ∃ τ' : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B,
      IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε (fun i => K (B.size i)) H c
        m hA (fun i => D (B.size i)) hB π (ωTwist ω χ) τ' ∧
      Nonempty ((T).obj P ≅ (kpNormalizedInduction σ (D r) hn ε B).obj τ') := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  let : IsTopologicalGroup (NormalizedTwoCocycle.Extension σ) := (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace (NormalizedTwoCocycle.Extension σ) := (D r).locallyCompactSpace
  let χG := ambientTwistCharacter (hn := hn) (K := K) (H := H) (c := c) (D := D) (r := r) χ hχ
  have hχG (x) (hx : x ∈ determinantPowerPreimage σ n) : χG.toMonoidHom x = 1 :=
    ambientTwistCharacter_on_power χ hχ x hx
  let τ' := (coveredLeviDeterminantPowerTwist B n σ (D r) ε χG hχG).obj τ
  have hτ' : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε (fun i => K (B.size i)) H c
      m hA (fun i => D (B.size i)) hB π (ωTwist ω χ) τ' :=
    IsGenuineMetaplecticTensorProduct.determinantPowerTwist B n σ (D r) ε hn _ H c m hA
      (fun i => D (B.size i)) hB π ω (ωTwist ω χ) τ χG hχG (fun _ => rfl) ht
  let θ := ClosedSemidirect.trivialRadicalCharacter (kpParabolicTriple σ (D r) hn B)
  have hU (x : (NormalizedTwoCocycle.Extension σ)) (hx : x ∈ (kpParabolicTriple σ (D r) hn B).U) : χG.toMonoidHom x = 1 := by
    change χ (determinant (projection σ x)) = 1
    rw [det_projection_eq_one_of_mem_kpRadical σ (D r) hn B hx, map_one]
  obtain ⟨i⟩ := hP
  let j := θ.normalizedInductionTwistIso χG hU τ.obj
  exact ⟨τ', hτ', ⟨(T).mapIso i ≪≫ ObjectProperty.isoMk _ j⟩⟩

private theorem determinantTwist_empty_product (ω : CenterChar) (P : RepG) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    Module.rank ℂ P.obj = 1 ∧ HasScalarCharacter P.obj.representation (Subgroup.center (NormalizedTwoCocycle.Extension σ)).subtype ω →
      Module.rank ℂ ((T).obj P).obj = 1 ∧ HasScalarCharacter ((T).obj P).obj.representation
        (Subgroup.center (NormalizedTwoCocycle.Extension σ)).subtype (ωTwist ω χ) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  rintro ⟨hr, hω⟩
  refine ⟨hr, fun z v => ?_⟩
  let w : P.obj.obj := v
  have h1 : P.obj.representation z.val w = (ω z : ℂ) • w := hω z w
  change (kpDeterminantCharacter (projection σ) χ z.val : ℂ) • P.obj.representation z.val w =
    ((ωTwist ω χ) z : ℂ) • w
  rw [h1, smul_smul]
  rfl

variable (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)

/-- A finite-order ambient determinant twist changes the character of a socle
product by its restriction to the centre. -/
theorem KPMultisegmentOrdering.IsSocleProduct.detTwist {ω : CenterChar} {P : RepG}
    (hP : d.IsSocleProduct ω P) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    d.IsSocleProduct (ωTwist ω χ) ((T).obj P) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  rcases hP with ⟨hp, π, hπ, m, τ, ht, hi⟩ | ⟨h0, hP⟩
  · obtain ⟨τ', ht', hi'⟩ := kpDeterminantTwist_induced_product (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε) (r := r) (B := d.shape) χ hχ hp π m ω P τ ht hi
    exact Or.inl ⟨hp, π, hπ, m, τ', ht', hi'⟩
  · exact Or.inr ⟨h0, determinantTwist_empty_product (hn := hn) (K := K) (H := H) (c := c)
      (D := D) (ε := ε) (r := r) χ hχ ω P hP⟩

/-- A finite-order ambient determinant twist changes the character of a cosocle
product by its restriction to the centre. -/
theorem KPMultisegmentOrdering.IsCosocleProduct.detTwist {ω : CenterChar} {P : RepG}
    (hP : d.IsCosocleProduct ω P) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    d.IsCosocleProduct (ωTwist ω χ) ((T).obj P) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  rcases hP with ⟨hp, π, hπ, m, τ, ht, hi⟩ | ⟨h0, hP⟩
  · obtain ⟨τ', ht', hi'⟩ := kpDeterminantTwist_induced_product (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε) (r := r) (B := d.shape) χ hχ hp π m ω P τ ht hi
    exact Or.inl ⟨hp, π, hπ, m, τ', ht', hi'⟩
  · exact Or.inr ⟨h0, determinantTwist_empty_product (hn := hn) (K := K) (H := H) (c := c)
      (D := D) (ε := ε) (r := r) χ hχ ω P hP⟩

/-- The determinant twist transports a Zelevinsky realization to the twisted character. -/
theorem KPMultisegmentOrdering.IsZelevinskySocle.detTwist {ω : CenterChar} {Z : RepG}
    (hZ : d.IsZelevinskySocle ω Z) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    d.IsZelevinskySocle (ωTwist ω χ) ((T).obj Z) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  obtain ⟨hd, P, hP, hZ⟩ := hZ
  exact ⟨hd, (T).obj P, KPMultisegmentOrdering.IsSocleProduct.detTwist χ hχ d hP,
    (Classification.isIrreducibleSocle_twist_iff _ _ _).mpr hZ⟩

/-- The determinant twist transports a Langlands realization to the twisted character. -/
theorem KPMultisegmentOrdering.IsLanglandsHead.detTwist {ω : CenterChar} {L : RepG}
    (hL : d.IsLanglandsHead ω L) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    d.IsLanglandsHead (ωTwist ω χ) ((T).obj L) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  obtain ⟨hd, P, hP, hL⟩ := hL
  exact ⟨hd, (T).obj P, KPMultisegmentOrdering.IsCosocleProduct.detTwist χ hχ d hP,
    (Classification.isIrreducibleHead_twist_iff _ _ _).mpr hL⟩

include hn hA D in
/-- Central characters agreeing on the determinant-power Levi differ by a determinant
twist of order dividing `n`. -/
theorem exists_kpDeterminantTwist_of_smallCenter_agreement (B : BlockShape r) (hr : 0 < r)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (ω ω' : CenterChar)
    (hω : ∀ z : Subgroup.center (NormalizedTwoCocycle.Extension σ),
      z.val ∈ powerLeviPreimage B n σ → ω z = ω' z) :
    ∃ η : Fˣ →* ℂˣ, (∀ a, η a ^ n = 1) ∧ ωTwist ω η = ω' := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  obtain ⟨χG, hχG, hpow⟩ := exists_smoothCharacter_extend_center_of_powerLevi B n σ H c
    hσ hr hskew hn hA hrad (D r) (ω' / ω) (fun z hz => by
      rw [MonoidHom.div_apply, div_eq_one, hω z hz])
  let p := determinant.comp (projection σ)
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : Function.Surjective p := Matrix.GeneralLinearGroup.det_surjective.comp (projection_surjective σ)
  have hker : p.ker ≤ χG.toMonoidHom.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply hpow
    change p x ∈ (powMonoidHom (α := Fˣ) n).range
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  let η := p.liftOfSurjective hp ⟨χG.toMonoidHom, hker⟩
  have hη (x) : η (p x) = χG.toMonoidHom x := by
    simp only [η, MonoidHom.liftOfRightInverse_comp_apply]
  refine ⟨η, ?_, ?_⟩
  · intro a
    obtain ⟨x, hx⟩ := hp (a ^ n)
    rw [← map_pow, ← hx, hη]
    apply hpow
    exact ⟨a, hx.symm⟩
  · apply MonoidHom.ext
    intro z
    change η (p z.val) * ω z = ω' z
    rw [hη, hχG z, MonoidHom.div_apply, div_mul_cancel]

private abbrev Order := KPMultisegmentOrdering.{u, u} hn hA K H c D ε r

local notation "Datum" => (Order (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε) (r := r))
local notation "Tw" => (kpDeterminantTwist (inl σ) (projection σ)
  (LocalSplitData.continuous_projection (D r)) (projection_inl σ) n hn ε)
local notation "Weak" => (IsKPWeaklyEquivalent (inl σ) (projection σ)
  (LocalSplitData.continuous_projection (D r)) (projection_inl σ) n hn ε)

/-- The weak class criterion follows from the isomorphism criterion, transport of
realizations under determinant twists, and alignment of central characters. -/
theorem kpMultisegment_weakClassification_of_isomorphism
    (R : Datum → CenterChar → RepG → Prop) :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    (∀ d d' ω ω' X X', R d ω X → R d' ω' X' →
      (Nonempty (X ≅ X') ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment ∧ ω = ω')) →
    (∀ η hη d ω X, R d ω X → R d (ωTwist ω η) ((Tw η hη).obj X)) →
    (∀ d d' ω ω' X X', R d ω X → R d' ω' X' → d.multisegment.IsWeaklyEquivalent d'.multisegment →
      ∃ η : Fˣ →* ℂˣ, (∀ a, η a ^ n = 1) ∧ ωTwist ω η = ω') →
    ∀ d d' ω ω' X X', R d ω X → R d' ω' X' →
      (Weak X X' ↔ d.multisegment.IsWeaklyEquivalent d'.multisegment) := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  intro hIso hTwist hAlign d d' ω ω' X X' hX hX'
  constructor
  · rintro ⟨η, hη, iso⟩
    exact ((hIso d d' (ωTwist ω η) ω' _ X' (hTwist η hη d ω X hX) hX').mp iso).1
  · intro hm
    obtain ⟨η, hη, hω⟩ := hAlign d d' ω ω' X X' hX hX' hm
    exact ⟨η, hη, (hIso d d' (ωTwist ω η) ω' _ X' (hTwist η hη d ω X hX) hX').mpr ⟨hm, hω⟩⟩

end Langlands.KazhdanPatterson
