import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open GeneralLinear (scalar)

attribute [local instance] trivialCoefficientAction

/-- For the untwisted cover of rank two a central factor can be absorbed into
the power in the good regular support criterion. -/
theorem rankTwo_good_regular_power (support : KPGoodRegularSupportStatement) :
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ g : G.Extension, IsRegularSemisimple (projection G g) → IsGoodCoverElement (projection G) g →
      ∃ x : GeneralLinear 2 F, projection G g = x ^ n := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G g hg hgood
  obtain ⟨z, x, hz, -⟩ := support F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ g hg hgood
  have hd := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  obtain ⟨a, ha, b, hb⟩ := (cover_mem_center_iff_scalar_power G H 0 hd (by decide)
    (hilbertNormResiduePairing_skew hζ hH) n hn hA (hilbertNormResiduePairing_radical hζ hH)
    z.val).mp z.property
  norm_num at hb
  have hcomm : Commute (scalar b) x := Matrix.GeneralLinearGroup.scalar_commute b x
  refine ⟨scalar b * x, ?_⟩
  rw [hz, hcomm.mul_pow, ← map_pow, hb]
  exact congrArg (· * x ^ n) ha

set_option maxHeartbeats 1500000 in
/-- On the twist-zero rank-two cover the character lift condition alone suffices
for local injectivity given support and the local character theorem. -/
theorem rankTwo_equiv_of_characterLifts (support : KPGoodRegularSupportStatement)
    (localChar : KPCharacterLocalIntegrabilityStatement) :
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
      {ρ : Representation ℂ G.Extension V} {ρ' : Representation ℂ G.Extension V'}
      {π : Representation ℂ (GeneralLinear 2 F) W} {π' : Representation ℂ (GeneralLinear 2 F) W'},
      IsKPCharacterLift hn K H 0 D ε ρ π → IsKPCharacterLift hn K H 0 D ε ρ' π' →
        Nonempty (π.Equiv π') → Nonempty (ρ.Equiv ρ') := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε V V' W W' _ _ _ _ _ _ _ _ ρ ρ' π π' h h'
  rintro ⟨e⟩
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  obtain ⟨hρ, hπ, hrel⟩ := h.2.2.2
  obtain ⟨hρ', hπ', -⟩ := h'.2.2.2
  have hchar := localChar F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D
  obtain ⟨Θ, hΘ, val, -⟩ := hchar V ρ hρ h.1
  obtain ⟨Θ', hΘ', val', -⟩ := hchar V' ρ' hρ' h'.1
  let μ : Measure G.Extension := Measure.haar
  have heq : Θ =ᵐ[μ] Θ' := by
    filter_upwards [ae_regularSemisimple_projection G D hn μ] with g hg
    by_cases hgood : IsGoodCoverElement (projection G) g
    · obtain ⟨x, hx⟩ := rankTwo_good_regular_power support F n hζ hn hA H hH hc ψ hψ g hg hgood
      have hxreg : IsRegularSemisimple (x ^ n) := hx ▸ hg
      obtain ⟨_, b, _, hb, -⟩ := hrel x hxreg
      have hb' (t) (ht : t ^ n = x ^ n) : HasCharacterValue π' hπ' t (b t) :=
        (JacquetLanglands.hasCharacterValue_iff_of_equivariant π hπ π' hπ' e.toLinearEquiv
          (fun y w => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' y) w) t (b t)).mp
          (hb t ht)
      have hk : g * (kpTwistedStarMap hn K H 0 x)⁻¹ ∈ (projection G).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
      rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
      obtain ⟨a, ha⟩ := hk
      have hs : inl G a * kpTwistedStarMap hn K H 0 x = g := by rw [ha, inv_mul_cancel_right]
      have hv := BaseChange.hasCharacterValue_mul_left_of_scalar
        (h.hasCharacterValue_star hρ hπ x hxreg b hb) (h.2.1 a)
      have hv' := BaseChange.hasCharacterValue_mul_left_of_scalar
        (h'.hasCharacterValue_star hρ' hπ' x hxreg b hb') (h'.2.1 a)
      rw [hs] at hv hv'
      exact ((val g hg).unique hv).trans (hv'.unique (val' g hg))
    · exact (hasCharacterValue_eq_zero_of_not_good ε h.2.1 (val g hg) hgood).trans
        (hasCharacterValue_eq_zero_of_not_good ε h'.2.1 (val' g hg) hgood).symm
  apply CharacterSeparation.nonempty_equiv_of_distribution_eq μ hρ hρ' h.1 h'.1
  ext f
  rw [(hΘ μ).2 f, (hΘ' μ).2 f]
  exact integral_congr_ae (heq.mono fun g hval => congrArg (fun t => f g * t) hval)

end Langlands.KazhdanPatterson
