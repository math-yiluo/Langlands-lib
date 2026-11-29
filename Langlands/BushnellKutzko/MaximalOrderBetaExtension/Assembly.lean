import Langlands.BushnellKutzko.MaximalOrderBetaExtension.ContractingIntertwining
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.Extension
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.PrimePower
import Langlands.BushnellKutzko.MaximalOrderBetaExtensionStatement
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.BetaExtensionTwist.Multiplicity
import Langlands.BushnellKutzko.BetaExtensionTwist.Intertwining

/-! # A `β`-extension from line data for a simple stratum -/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ
local notation "p" => (ringChar (IsLocalRing.ResidueField 𝒪[F]))

section Groups

variable (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)

/-- `J(β, 𝔄)` normalizes `J¹(β, 𝔄)` for a simple stratum `[𝔄, n, 0, β]`. -/
theorem simpleJ_conj_mem_simpleJGroup_one (hr : S.r = 0) (hs : S.IsSimple) {g h : G}
    (hg : g ∈ simpleJ S.chain S.n S.b q.tail) (hh : h ∈ simpleJGroup S.chain S.n S.b q.tail 1) :
    g * h * g⁻¹ ∈ simpleJGroup S.chain S.n S.b q.tail 1 := by
  have hcar := (simpleStratumGroupProperties F V S hr hs q).1
  have hmem (x : G) : x ∈ simpleJGroup S.chain S.n S.b q.tail 1 ↔
      x ∈ simpleJ S.chain S.n S.b q.tail ∧ x ∈ S.chain.unitFiltration 1 := by
    change x ∈ (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) ↔
      x ∈ (simpleJGroup S.chain S.n S.b q.tail 0 : Set G) ∧ x ∈ S.chain.unitFiltration 1
    rw [(hcar 1).2, (hcar 0).2]
    change (_ ∧ _) ↔ (_ ∧ _) ∧ _
    exact ⟨fun h => ⟨⟨S.chain.unitFiltration_antitone (Nat.zero_le 1) h.1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  rw [hmem] at hh ⊢
  refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), ?_⟩
  have hnorm := normalizer F V S.chain
  have hstab : g ∈ S.chain.stabilizer :=
    (hnorm.1 0).1 (simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 0 hg)
  have hunit : g ∈ Subgroup.normalizer (S.chain.unitFiltration 1 : Set G) :=
    (hnorm.2.2.1 1).symm ▸ hstab
  exact (Subgroup.mem_normalizer_iff.mp hunit h).mp hh.2

open scoped Classical in
/-- Every element of `J(β, 𝔄)` is a product `u j` with `u ∈ U(𝔅)` and `j ∈ J¹(β, 𝔄)`. -/
theorem simpleJ_factors (hr : S.r = 0) (hs : S.IsSimple) :
    ∀ x ∈ simpleJ S.chain S.n S.b q.tail, ∃ u ∈ relativeUnitFiltration S.chain S.b 0,
      ∃ j ∈ simpleJGroup S.chain S.n S.b q.tail 1, u * j = x := by
  by_cases hβ : elementAlgebra S.b = ⊥
  · intro x hx
    have hUnit : x ∈ S.chain.unitFiltration 0 :=
      simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 0 hx
    have hmem : S.b ∈ (⊥ : Subalgebra F (Module.End F V)) := by
      rw [← hβ]
      exact Algebra.self_mem_adjoin_singleton F S.b
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hmem
    have hc : x ∈ centralizerUnitGroup S.b := by
      change Commute S.b (x : Module.End F V)
      rw [← ha]
      exact Algebra.commutes a _
    exact ⟨x, ⟨hc, hUnit⟩, 1, one_mem _, mul_one x⟩
  · let k := sSup (criticalIndexSet S.chain S.b)
    have hzero : k < 0 := by
      have h := hs.2
      rw [hr, neg_zero, criticalExponent, ite_eq_right hβ] at h
      exact WithBot.coe_lt_coe.mp h
    have hdepth : finiteCriticalDepth S.chain S.n S.b = -k := by
      simp only [finiteCriticalDepth, simpleCriticalDepth, criticalExponent, ite_eq_right hβ,
        k, WithTop.untopD_coe]
    let cutoff := simpleJCutoff (finiteCriticalDepth S.chain S.n S.b)
    have hcut : 1 ≤ cutoff := by
      dsimp [cutoff, simpleJCutoff]
      omega
    have hprod := ((simpleStratumGroupProperties F V S hr hs q).2.1 hβ).2 0
      (show ((0 : ℕ) : ℤ) ≤ cutoff from by omega)
    intro x hx
    change x ∈ (simpleJ S.chain S.n S.b q.tail : Set G) at hx
    rw [hprod] at hx
    obtain ⟨u, hu, j, hj, heq⟩ := Set.mem_mul.mp hx
    exact ⟨u, hu, j, simpleJGroup_antitone S.chain S.n S.b q.tail
      (show 1 ≤ cutoff.toNat from by omega) hj, heq⟩

end Groups

section LineData

variable (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
  (θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ)

/-- **Line data** for a simple stratum: subgroups `L`, `M`, `U` of `G` (in the application the
lower unipotent, Levi and upper unipotent subgroups of a decomposition of `V` into lines over
`F[β]`) with the group-theoretic properties used to construct a `β`-extension. Write
`J = J(β, 𝔄)`, `J¹ = J¹(β, 𝔄)`, `H¹ = H¹(β, 𝔄)`, `P = (J ∩ U) ⊔ J¹` and let `p` be the residue
characteristic.
- `iwahori`: `J¹ = (J¹ ∩ L)(J¹ ∩ M)(J¹ ∩ U)`, with `m⁻¹ L m ⊆ L` and `m⁻¹ U m ⊆ U` for `m ∈ M`;
- `trivial_lower`, `trivial_upper`: `θ` is trivial on `H¹ ∩ L` and on `H¹ ∩ U`;
- `cartan`: every `y ∈ B^×` is `k₁ d k₂` with `k₁, k₂ ∈ J` and `d ∈ B^×` contracting the
  factorization (`IsContracting J¹ L M U d`), such that `J ∩ d⁻¹Jd` lies in the subgroup
  generated by `contractingGenerators J¹ J L M U d p`;
- `coprime`: the index `[J : P]` is prime to `p`;
- `longest`: some `w₀ ∈ J` satisfies `w₀ U w₀⁻¹ ⊆ L` and `w₀⁻¹ L w₀ ⊆ U`;
- `doubling`: doubling data for the upper part (`IsUpperDoubling J¹ J H¹ U θ`), or
  `[P : J¹] = 2` and `p = 2`. -/
structure LineData (L M U : Subgroup G) : Prop where
  iwahori : IsIwahoriFactorization (simpleJGroup S.chain S.n S.b q.tail 1) L M U
  trivial_lower : ∀ h : simpleHGroup S.chain S.n S.b q.tail 1, (h : G) ∈ L → θ h = 1
  trivial_upper : ∀ h : simpleHGroup S.chain S.n S.b q.tail 1, (h : G) ∈ U → θ h = 1
  cartan : ∀ y ∈ centralizerUnitGroup S.b, ∃ k₁ ∈ simpleJ S.chain S.n S.b q.tail,
    ∃ k₂ ∈ simpleJ S.chain S.n S.b q.tail, ∃ d ∈ centralizerUnitGroup S.b, y = k₁ * d * k₂ ∧
      IsContracting (simpleJGroup S.chain S.n S.b q.tail 1) L M U d ∧
      intertwiningDomain (simpleJ S.chain S.n S.b q.tail) (simpleJ S.chain S.n S.b q.tail) d ≤
        Subgroup.closure (contractingGenerators (simpleJGroup S.chain S.n S.b q.tail 1)
          (simpleJ S.chain S.n S.b q.tail) L M U d p)
  coprime : (((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔ simpleJGroup S.chain S.n S.b q.tail 1).relIndex
    (simpleJ S.chain S.n S.b q.tail)).Coprime p
  longest : ∃ w₀ ∈ simpleJ S.chain S.n S.b q.tail,
    (∀ u ∈ U, w₀ * u * w₀⁻¹ ∈ L) ∧ ∀ l ∈ L, w₀⁻¹ * l * w₀ ∈ U
  doubling : IsUpperDoubling (simpleJGroup S.chain S.n S.b q.tail 1)
      (simpleJ S.chain S.n S.b q.tail) (simpleHGroup S.chain S.n S.b q.tail 1) U θ ∨
    ((simpleJGroup S.chain S.n S.b q.tail 1).relIndex
      ((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔ simpleJGroup S.chain S.n S.b q.tail 1) = 2 ∧
      p = 2)

end LineData

section Main

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- **A `β`-extension from line data.** Let `[𝔄, n, 0, β]` be a simple stratum, `ψ` a
Bushnell–Kutzko additive character, `θ ∈ C(𝔄, 0, β)` a simple character for `ψ` and `η` a
Heisenberg representation of `J¹(β, 𝔄)` over `θ` (`IsHeisenbergRepresentation`). If line data
exist for `θ`, then `η` has a `β`-extension to `J(β, 𝔄)` on a coordinate space. -/
theorem exists_betaExtension_of_lineData {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {θ : simpleHGroup S.chain S.n S.b q.tail 1 →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψ S.chain S.n S.b q.tail 0)
    (η : Representation ℂ (simpleJGroup S.chain S.n S.b q.tail 1) W)
    (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    {L M U : Subgroup G} (hD : LineData S q θ L M U) :
    ∃ (d : ℕ) (κ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin d → ℂ)),
      IsBetaExtension S.chain S.n S.b q.tail η κ := by
  classical
  have hfd : FiniteDimensional ℂ W := hη.1
  have hV₁ := heisenbergRepresentation_of.{uF, uV, uW, uW, uW} simpleCharacterPairing
    simpleCharacterIntertwining simpleStratumGroupProperties
  obtain ⟨hscalar, hdim, hsupport⟩ := (hV₁ F V ψ hψ S hr hs q θ hθ).2.2 W η hη
  have hle : simpleJGroup S.chain S.n S.b q.tail 1 ≤ simpleJ S.chain S.n S.b q.tail :=
    simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail
  have hHJ : simpleHGroup S.chain S.n S.b q.tail 1 ≤ simpleJGroup S.chain S.n S.b q.tail 1 :=
    simpleHGroup_le_simpleJGroup S.chain S.n S.b q.tail 1
  have hnorm : ∀ g ∈ simpleJ S.chain S.n S.b q.tail, ∀ h ∈ simpleJGroup S.chain S.n S.b q.tail 1,
      g * h * g⁻¹ ∈ simpleJGroup S.chain S.n S.b q.tail 1 :=
    fun g hg h hh => simpleJ_conj_mem_simpleJGroup_one S q hr hs hg hh
  have hJH : simpleJ S.chain S.n S.b q.tail ≤
      Subgroup.normalizer (simpleHGroup S.chain S.n S.b q.tail 1 : Set G) :=
    ((simpleStratumGroupProperties F V S hr hs q).2.2.2.1 0).2.2
  have hpair : IsHeisenbergPair (simpleHGroup S.chain S.n S.b q.tail 1)
      (simpleJGroup S.chain S.n S.b q.tail 1) η θ :=
    ⟨hHJ, (Subgroup.normal_subgroupOf_iff_le_normalizer hHJ).mpr (hle.trans hJH), hη.2.2.1,
      hscalar, hdim⟩
  -- every element of `J` intertwines `η`
  have hJI : ∀ g ∈ simpleJ S.chain S.n S.b q.tail, g ∈ representationSelfIntertwining η := by
    intro g hg
    obtain ⟨u, hu, j, hj, rfl⟩ := simpleJ_factors S q hr hs g hg
    rw [hsupport]
    have h1 := Set.mul_mem_mul (Set.mul_mem_mul
      (show (1 : G) ∈ (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) from one_mem _) hu.1) hj
    rwa [one_mul] at h1
  have hstable : ∀ g ∈ simpleJ S.chain S.n S.b q.tail, ∃ T : W →ₗ[ℂ] W, T ≠ 0 ∧
      IsNormalizingOperator η g T := by
    intro g hg
    obtain ⟨f, hf⟩ := hJI g⁻¹ (inv_mem hg)
    refine ⟨f.toLinearMap, fun h => hf (Representation.IntertwiningMap.ext h), ?_⟩
    intro j j' hj w
    exact (isConjIntertwiner_toLinearMap f).apply (h := j') (h' := j) (by rw [hj]; group) w
  have hS : HeisenbergIwahoriSetting (simpleJGroup S.chain S.n S.b q.tail 1)
      (simpleJ S.chain S.n S.b q.tail) (simpleHGroup S.chain S.n S.b q.tail 1) L M U η θ :=
    { le := hle
      normal := hnorm
      heisenberg := hpair
      iwahori := hD.iwahori
      trivial_lower := hD.trivial_lower
      trivial_upper := hD.trivial_upper
      stable := hstable }
  -- the arithmetic input of the extension
  obtain ⟨⟨d₀, hd₀⟩, e, hdet⟩ :=
    heisenberg_finrank_det_eq_pow S.chain S.n S.b q.tail hψ hθ η hscalar hdim
  have hp1 : p ≠ 1 := (CharP.prime_ringChar 𝓀[F]).ne_one
  have hfin : ((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔
      simpleJGroup S.chain S.n S.b q.tail 1).relIndex (simpleJ S.chain S.n S.b q.tail) ≠ 0 := by
    intro h0
    have hc := hD.coprime
    rw [h0, Nat.coprime_zero_left] at hc
    exact hp1 hc
  have hcop : (((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔
      simpleJGroup S.chain S.n S.b q.tail 1).relIndex (simpleJ S.chain S.n S.b q.tail)).Coprime
        (Module.finrank ℂ W * p ^ e) := by
    rw [hd₀, ← pow_add]
    exact Nat.Coprime.pow_right _ hD.coprime
  obtain ⟨w₀, hw₀, hw₀U, hw₀L⟩ := hD.longest
  have hF : IsUpperDoubling (simpleJGroup S.chain S.n S.b q.tail 1)
      (simpleJ S.chain S.n S.b q.tail) (simpleHGroup S.chain S.n S.b q.tail 1) U θ ∨
      ((simpleJGroup S.chain S.n S.b q.tail 1).relIndex
        ((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔ simpleJGroup S.chain S.n S.b q.tail 1) = 2 ∧
        (((simpleJ S.chain S.n S.b q.tail ⊓ U) ⊔ simpleJGroup S.chain S.n S.b q.tail 1).relIndex
          (simpleJ S.chain S.n S.b q.tail)).Coprime 2) := by
    rcases hD.doubling with h | ⟨h2, hp2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h2, ?_⟩
      rw [← hp2]
      exact hD.coprime
  obtain ⟨κ, hκη, hκU, hκL⟩ := hS.exists_extension (p ^ e) hdet hfin hcop hw₀ hw₀U hw₀L hF
  have hκη' : κ.comp (Subgroup.inclusion hle) = η := hκη
  -- smoothness
  obtain ⟨k, -, hθk⟩ := simpleCharacter_trivial_on_deep_units S.chain S.n hψ S.b q.tail 0 hθ
  have hsmooth : ∀ g : simpleJ S.chain S.n S.b q.tail, (g : G) ∈ S.chain.unitFiltration k →
      κ g = 1 := by
    intro g hg
    obtain ⟨hgH, hθg⟩ := hθk g hg
    have e1 : g = Subgroup.inclusion hle (Subgroup.inclusion hHJ ⟨(g : G), hgH⟩) := rfl
    have e2 : κ (Subgroup.inclusion hle (Subgroup.inclusion hHJ ⟨(g : G), hgH⟩)) =
        η (Subgroup.inclusion hHJ ⟨(g : G), hgH⟩) := by
      rw [← hκη']
      rfl
    rw [e1, e2, hscalar, hθg, Units.val_one, one_smul]
    rfl
  -- intertwining by the centralizer
  have hint : ∀ y ∈ centralizerUnitGroup S.b, y ∈ representationSelfIntertwining κ := by
    intro y hy
    obtain ⟨k₁, hk₁, k₂, hk₂, d, hdB, rfl, hdc, hgen⟩ := hD.cartan y hy
    have hdI : d ∈ representationSelfIntertwining η := by
      rw [hsupport]
      have h1 := Set.mul_mem_mul (Set.mul_mem_mul
        (show (1 : G) ∈ (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) from one_mem _) hdB)
        (show (1 : G) ∈ (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) from one_mem _)
      rwa [one_mul, mul_one] at h1
    have hone : Module.finrank ℂ (intertwiningSpace η η d) = 1 :=
      heisenberg_intertwining_finrank_eq_one hV₁ simpleStratumLatticeProperties
        simpleStratumGroupProperties ψ hψ S hr hs q θ hθ η hη d hdI
    have hsub : contractingGenerators (simpleJGroup S.chain S.n S.b q.tail 1)
        (simpleJ S.chain S.n S.b q.tail) L M U d p ⊆
        contractingGenerators (simpleJGroup S.chain S.n S.b q.tail 1)
          (simpleJ S.chain S.n S.b q.tail) L M U d (Module.finrank ℂ W) := by
      rintro g (((h | h) | h) | ⟨hg, hcomm, e', he', hge⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · refine Or.inr ⟨hg, hcomm, e', ?_, hge⟩
        rw [hd₀]
        exact Nat.Coprime.pow_right d₀ he'
    have hdκ : d ∈ representationSelfIntertwining κ := by
      refine mem_representationSelfIntertwining_of_isContracting hle hnorm
        (by rw [hκη']; exact hpair) hD.iwahori hD.trivial_lower hD.trivial_upper hdc
        (by rw [hκη']; exact hone) (by rw [hκη']; exact hκU) (by rw [hκη']; exact hκL)
        (hgen.trans (Subgroup.closure_mono hsub))
    exact (intertwines_mul_left_right_iff κ d ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩).mpr hdκ
  -- transport to a coordinate space
  let b := (Module.finBasis ℂ W).equivFun
  let κ₀ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin (Module.finrank ℂ W) → ℂ) :=
    b.conjRingEquiv.toMonoidHom.comp κ
  have t : Representation.Equiv κ κ₀ := Representation.Equiv.mk b fun j => by
    apply LinearMap.ext
    intro v
    change b (κ j v) = b (κ j (b.symm (b v)))
    rw [b.symm_apply_apply]
  refine ⟨Module.finrank ℂ W, κ₀, inferInstance, ⟨S.chain, k, fun g hg => ?_⟩, ?_, ?_⟩
  · change b.conjRingEquiv (κ g) = 1
    rw [hsmooth g hg, map_one]
  · refine ⟨Representation.Equiv.mk b.symm fun j => ?_⟩
    apply LinearMap.ext
    intro v
    change b.symm (b (κ (Subgroup.inclusion hle j) (b.symm v))) = η j (b.symm v)
    rw [b.symm_apply_apply, ← hκη']
    rfl
  · intro y hy
    obtain ⟨f, hf⟩ := hint y hy
    exact ⟨intertwiningSpaceCongr t y f, (LinearEquiv.map_ne_zero_iff _).mpr hf⟩

end Main

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
