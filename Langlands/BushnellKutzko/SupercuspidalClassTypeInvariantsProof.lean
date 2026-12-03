import Langlands.BushnellKutzko.SupercuspidalClassTypeInvariantsStatement
import Langlands.BushnellKutzko.SimpleTypeSelfTwistProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.HeisenbergRepresentationProof
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof
import Langlands.BushnellKutzko.FundamentalStratumLevelProof
import Langlands.BushnellKutzko.SupercuspidalSwanLevelProof
import Langlands.BushnellKutzko.PrincipalOrderConjugacy
import Langlands.BushnellKutzko.PureStratumApproximationCandidateBound
import Langlands.BushnellKutzko.SimpleTypesOverCharacterResidue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Torsion number and Swan exponent from a contained maximal simple type -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uK uV uT

private theorem action_eq_smul_of_equiv {G W W' : Type*} [Group G]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G W} {σ : Representation ℂ G W'} (e : ρ.Equiv σ)
    (g : G) (c : ℂ) (h : σ g = c • LinearMap.id) : ρ g = c • LinearMap.id := by
  ext v
  apply e.toLinearEquiv.injective
  change e (ρ g v) = e (c • v)
  rw [← Representation.Equiv.coe_toIntertwiningMap, e.toIntertwiningMap.isIntertwining,
    h, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

private theorem exists_eigenvector_of_containsType {G : Type*} [Group G] [TopologicalSpace G]
    {J : Subgroup G} {ρ : SmoothRep.{0, _, uT} ℂ J} {π : SmoothRep.{0, _, uV} ℂ G}
    (hcontains : ContainsType π ρ) (H : Subgroup G) (hHJ : H ≤ J) (c : H → ℂ)
    (hscalar : ∀ g : H, ρ.representation (Subgroup.inclusion hHJ g) = c g • LinearMap.id) :
    ∃ v : π, v ≠ 0 ∧ ∀ g : H, π.representation (g : G) v = c g • v := by
  obtain ⟨f, hf⟩ := hcontains
  obtain ⟨w, hw⟩ : ∃ w : ρ, f w ≠ 0 := by
    by_contra! h
    apply hf
    ext w
    exact h w
  refine ⟨f w, hw, fun g => ?_⟩
  have he := (f.isIntertwining _ _ (Subgroup.inclusion hHJ g) w).symm
  change π.representation (g : G) (f w) = f (ρ.representation (Subgroup.inclusion hHJ g) w) at he
  rw [he, hscalar g, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

section Padic

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

private local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
private local instance : ValuativeRel K.Carrier := K.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField K.Carrier := K.canonicalTopologicalData.localField

variable {k : ℕ}

local notation "𝕂" => K.Carrier
local notation "V" => (Fin (k + 1) → 𝕂)
local notation "matToAut" => (Matrix.GeneralLinearGroup.toLin :
  GeneralLinear (k + 1) 𝕂 ≃* (Module.End 𝕂 V)ˣ)

private theorem mem_of_toLin_mem_glSubgroupToAut
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {g : GeneralLinear (k + 1) 𝕂}
    (hg : matToAut g ∈ glSubgroupToAut J) : g ∈ J := by
  exact (Subgroup.mem_map_iff_mem (matToAut).injective).mp hg

private theorem containsStratum_of_positiveDepth
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {ρ : SmoothRep.{0, uK, uT} ℂ J}
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1))
    {ψF : AddChar 𝕂 ℂ} {S : Stratum 𝒪[𝕂] 𝕂 V} {q : S.DefiningSequenceChoice} {m : ℕ}
    (hm : 1 ≤ m) (hn : S.n = (m : ℤ))
    (hdata : IsSimpleTypeData ψF S q 1 (glRepresentationToAut ρ))
    (hcontains : ContainsType A.obj ρ) :
    ContainsStratum K (k + 1) ψF (Correspondence.supercuspidalToAutomorphic K (n := k.succPNat) A.isoClass)
      S.chain m S.b := by
  obtain ⟨hψ, hr, _, hS, _, θ, hθ, _, η, hη, _, κ, hκ, _, _, _, _, _, _, _, _, _, σ, _, hσ,
    _, hJ, ⟨eType⟩⟩ := hdata
  let H := simpleHGroup S.chain S.n S.b q.tail
  have hres := simpleCharacterRestrictionTheorem 𝕂 V ψF hψ S hr hS q
  -- Iterate restriction up to index m - 1, where the trace character describes the action.
  have hrestrict (j : ℕ) (hj : (j : ℤ) < S.n) :
      simpleCharacterRestriction S q (Nat.zero_le j) θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail j := by
    induction j with
    | zero =>
      have heq : simpleCharacterRestriction S q (Nat.zero_le 0) θ = θ := by
        ext g
        rfl
      rwa [heq]
    | succ j ih =>
      have heq : simpleCharacterRestriction S q (Nat.zero_le (j + 1)) θ =
          simpleCharacterRestriction S q (Nat.le_succ j)
            (simpleCharacterRestriction S q (Nat.zero_le j) θ) := by
        ext g
        rfl
      rw [heq, ← hres.2.2.2.1 j (by omega)]
      exact ⟨_, ih (by omega), rfl⟩
  obtain ⟨hdeep, χ, hC, hχ⟩ := hres.1 (m - 1) (by omega) (by omega)
  have hχ_eq : simpleCharacterRestriction S q (Nat.zero_le (m - 1)) θ = χ :=
    Set.mem_singleton_iff.mp (hC ▸ hrestrict (m - 1) (by omega))
  have hdeep' : H (m - 1 + 1) = S.chain.unitFiltration m := by
    simpa only [Nat.sub_add_cancel hm] using hdeep
  have hU : S.chain.unitFiltration m ≤ H 1 :=
    hdeep' ▸ simpleHGroup_antitone S.chain S.n S.b q.tail (by omega : 1 ≤ m - 1 + 1)
  have htrace (g : S.chain.unitFiltration m) :
      (θ (Subgroup.inclusion hU g) : ℂ) = elementCharacter (traceCharacter ψF) S.b g := by
    let g' : H (m - 1 + 1) := ⟨g, hdeep'.symm ▸ g.property⟩
    change (simpleCharacterRestriction S q (Nat.zero_le (m - 1)) θ g' : ℂ) = _
    rw [hχ_eq, hχ]
  -- The beta extension inherits the Heisenberg scalar action, and σ is trivial on J¹.
  let iH := Subgroup.inclusion (simpleHGroup_le_simpleJGroup S.chain S.n S.b q.tail 1)
  let iJ := Subgroup.inclusion (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail)
  have hηscalar :=
    ((heisenbergRepresentation.{uK, uK, 0, 0, 0} 𝕂 V ψF hψ S hr hS q θ hθ).2.2 _ η hη).1
  obtain ⟨eκ⟩ := hκ.2.2.1
  have hTensor (h : H 1) : (κ.tprod σ) (iJ (iH h)) = (θ h : ℂ) • LinearMap.id := by
    have hk : κ (iJ (iH h)) = (θ h : ℂ) • LinearMap.id :=
      action_eq_smul_of_equiv eκ (iH h) _ (hηscalar h)
    have hs : σ (iJ (iH h)) = 1 := hσ _ (iH h).property
    rw [Representation.tprod_apply, hk, hs]
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.one_apply, TensorProduct.smul_tmul']
  -- Return to matrix coordinates and transport the scalar action to a vector in A.
  have hUJ : unitSubgroup K S.chain m ≤ J := by
    intro g hg
    apply mem_of_toLin_mem_glSubgroupToAut K
    rw [hJ]
    exact (iJ (iH ⟨matToAut g, hU hg⟩)).property
  have hscalar (g : unitSubgroup K S.chain m) :
      ρ.representation (Subgroup.inclusion hUJ g) =
        elementCharacter (traceCharacter ψF) S.b (matToAut (g : GeneralLinear (k + 1) 𝕂)) •
          LinearMap.id := by
    let a : S.chain.unitFiltration m := ⟨matToAut (g : GeneralLinear (k + 1) 𝕂), g.property⟩
    let h := Subgroup.inclusion hU a
    have he := action_eq_smul_of_equiv eType (iJ (iH h)) _ (hTensor h)
    change glRepresentationToAut ρ ((MulEquiv.subgroupCongr hJ).symm (iJ (iH h))) = _ at he
    rw [show (MulEquiv.subgroupCongr hJ).symm (iJ (iH h)) =
        glSubgroupToAutEquiv J (Subgroup.inclusion hUJ g) from Subtype.ext rfl,
      glRepresentationToAut_apply, htrace a] at he
    exact he
  obtain ⟨v, hv, hact⟩ := exists_eigenvector_of_containsType hcontains _ hUJ _ hscalar
  have hb : S.b ∈ S.chain.endFiltration (-(m : ℤ)) :=
    hn ▸ PureApproximation.mem_endFiltration_of_le_valuation S.chain (by
      exact_mod_cast S.valuation_ge)
  refine ⟨hm, hb, A.toIrreducibleAdmissible, rfl, v, hv, ?_⟩
  exact fun g hg => hact ⟨g, hg⟩

private theorem normalizedLevel_zero_of_levelZero
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {ρ : SmoothRep.{0, uK, uT} ℂ J}
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1))
    {L : LatticeChain 𝒪[𝕂] 𝕂 V} (hdata : IsLevelZeroSimpleTypeData L 1 (glRepresentationToAut ρ))
    (hcontains : ContainsType A.obj ρ) :
    IsNormalizedLevel K (k + 1) (Correspondence.supercuspidalToAutomorphic K (n := k.succPNat) A.isoClass) 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htriv, hJ, _⟩ := hdata
  have hUJ : unitSubgroup K L 1 ≤ J := by
    intro g hg
    apply mem_of_toLin_mem_glSubgroupToAut K
    rw [hJ]
    exact L.unitFiltration_antitone (Nat.zero_le 1) hg
  have hscalar (g : unitSubgroup K L 1) :
      ρ.representation (Subgroup.inclusion hUJ g) = (1 : ℂ) • LinearMap.id := by
    have h := htriv (glSubgroupToAutEquiv J (Subgroup.inclusion hUJ g)) g.property
    rw [glRepresentationToAut_apply] at h
    simpa only [one_smul, Module.End.one_eq_id] using h
  obtain ⟨v, hv, hact⟩ := exists_eigenvector_of_containsType hcontains _ hUJ (fun _ => 1) hscalar
  refine ⟨⟨L, 0, by simp, ?_⟩, ?_⟩
  · change fixedVectors A.obj.representation (unitSubgroup K L 1) ≠ ⊥
    refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv⟩
    change ∀ g : unitSubgroup K L 1, A.obj.representation (g : GeneralLinear (k + 1) 𝕂) v = v
    simpa only [one_smul] using hact
  · rintro x ⟨L', m, rfl, _⟩
    show 0 ≤ (m : ℚ) / L'.period
    positivity

private theorem swan_of_positiveDepth
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {ρ : SmoothRep.{0, uK, uT} ℂ J}
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1))
    {ψF : AddChar 𝕂 ℂ} {S : Stratum 𝒪[𝕂] 𝕂 V} {q : S.DefiningSequenceChoice} {t m : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hperiod : S.chain.period = t) (hn : S.n = (m : ℤ))
    (hdata : IsSimpleTypeData ψF S q 1 (glRepresentationToAut ρ))
    (hcontains : ContainsType A.obj ρ) (hdvd : t ∣ k + 1) :
    Henniart.Numerical.HasSupercuspidalSwan K A.isoClass (m * ((k + 1) / t)) := by
  obtain ⟨hS, _⟩ := hdata.2.2.2
  have hcontainsTop := containsStratum_of_positiveDepth K A hm hn hdata hcontains
  -- Nonsplitting of the top stratum gives fundamentality.
  have hfund (y : Module.End 𝕂 V) (hy : y ∈ S.chain.endFiltration (1 - (m : ℤ))) :
      ¬ IsNilpotent (S.b + y) := by
    apply (PureApproximation.topNonsplitPremise 𝕂 V S hS.1).1.2
    change S.b + y - S.b ∈ S.chain.endFiltration (-(S.n - 1))
    simpa only [add_sub_cancel_left, hn, neg_sub] using hy
  have hlevel := fundamentalStratumLevel p K (k + 1) (by omega) ψF hdata.1
    (Correspondence.supercuspidalToAutomorphic K (n := k.succPNat) A.isoClass) S.chain m S.b hm
    hcontainsTop.2.1 hfund hcontainsTop
  obtain ⟨c, hc, hsw⟩ := supercuspidalSwanLevel p K k A.isoClass _ hlevel
  simp only [hperiod] at hsw
  have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hmul : (((k + 1) / t : ℕ) : ℚ) * (t : ℚ) = ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  refine ⟨c, hc, ?_⟩
  have hsw' : ((c - (k + 1) : ℕ) : ℚ) = ((m * ((k + 1) / t) : ℕ) : ℚ) := by
    rw [hsw, Nat.cast_mul]
    have hdiv := (eq_div_iff htQ).mpr hmul
    calc
      ((k + 1 : ℕ) : ℚ) * ((m : ℚ) / t) = (m : ℚ) * (((k + 1 : ℕ) : ℚ) / t) := by ring
      _ = _ := by rw [← hdiv]
  exact_mod_cast hsw'

private theorem swan_of_levelZero
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {ρ : SmoothRep.{0, uK, uT} ℂ J}
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1))
    {L : LatticeChain 𝒪[𝕂] 𝕂 V} (hdata : IsLevelZeroSimpleTypeData L 1 (glRepresentationToAut ρ))
    (hcontains : ContainsType A.obj ρ) : Henniart.Numerical.HasSupercuspidalSwan K A.isoClass 0 := by
  obtain ⟨c, hc, hsw⟩ := supercuspidalSwanLevel p K k A.isoClass 0
    (normalizedLevel_zero_of_levelZero K A hdata hcontains)
  rw [mul_zero] at hsw
  exact ⟨c, hc, by exact_mod_cast hsw⟩

private theorem ramificationIndex_of_positiveDepth
    {J : Subgroup (GeneralLinear (k + 1) 𝕂)} {ρ : SmoothRep.{0, uK, uT} ℂ J}
    {ψF : AddChar 𝕂 ℂ} {S : Stratum 𝒪[𝕂] 𝕂 V} {q : S.DefiningSequenceChoice}
    (hdata : IsSimpleTypeData ψF S q 1 (glRepresentationToAut ρ)) :
    (GLSimpleTypeData.positiveDepth S q 1 hdata).ramificationIndex = S.chain.period := by
  obtain ⟨_, _, _, hS, he, _⟩ := hdata
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : IsScalarTower 𝕂 E V := ⟨fun _ _ _ => rfl⟩
  let : FiniteDimensional 𝕂 E := S.chain.finiteDimensional_subfield E
  let : IsScalarTower (subfieldIntegers 𝕂 E) E V := ⟨fun _ _ _ => rfl⟩
  let := subfieldIntegers_isDiscreteValuationRing 𝕂 E
  have he' : (S.chain.subfieldChain E hS.1.1.snd).period = 1 := he.symm
  have h := S.chain.subfieldChain_period_mul_ramification (E := E) hS.1.1.snd
  change (S.chain.subfieldChain E hS.1.1.snd).period * subfieldRamificationIndex 𝕂 E =
    S.chain.period at h
  change subfieldRamificationIndex 𝕂 E = S.chain.period
  rwa [he', one_mul] at h

private theorem isUnramifiedQuasicharacter_parameter (z : ℂˣ) :
    IsUnramifiedQuasicharacter (K.canonicalTopologicalData.unramifiedCharacter z) := by
  intro u
  let T := K.canonicalTopologicalData
  let a := Units.map 𝒪[𝕂].subtype.toMonoidHom u
  have hv : valuation 𝕂 (a : 𝕂) = 1 :=
    (Valuation.integer.integers (valuation 𝕂)).isUnit_iff_valuation_eq_one.mp u.isUnit
  have habs : T.normalizedAbs (a : 𝕂) = 1 := by
    rw [T.normalizedAbs_eq_one_iff_discreteValuation]
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt 𝕂 (valuation 𝕂 (a : 𝕂)) = 1
    rw [hv, map_one]
  change z ^ T.ord (a : 𝕂) = 1
  rw [(T.ord_eq_zero_iff_normalizedAbs a).mpr habs, zpow_zero]

private theorem supercuspidalUnramifiedTwist_isoClass_eq_iff
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1)) (z : ℂˣ)
    (hχ : IsUnramifiedQuasicharacter (K.canonicalTopologicalData.unramifiedCharacter z)) :
    Henniart.Numerical.supercuspidalUnramifiedTwist K k z A.isoClass = A.isoClass ↔
      Nonempty ((unramifiedTwist A.obj (K.canonicalTopologicalData.unramifiedCharacter z)
        hχ).representation.Equiv A.obj.representation) := by
  let T := K.canonicalTopologicalData
  let B := GeneralLinear.SupercuspidalRep.twist (T.determinantUnramifiedCharacter (k + 1) z)
    (T.isOpen_ker_determinantUnramifiedCharacter (k + 1) z)
    (T.ker_determinant_le_ker_determinantUnramifiedCharacter (k + 1) z) A
  change B.isoClass = A.isoClass ↔ Nonempty (B.obj.representation.Equiv A.obj.representation)
  rw [GeneralLinear.SupercuspidalRep.isoClass_eq_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨SmoothRep.equivOfIso ((GeneralLinear.supercuspidalProperty (F := 𝕂) (n := k + 1)).ι.mapIso e)⟩
  · rintro ⟨e⟩
    exact ⟨GeneralLinear.SupercuspidalRep.isoMk (SmoothRep.mkIso e)⟩

private theorem torsionNumber_of_characterPower
    (A : GeneralLinear.SupercuspidalRep.{uK, uV} (F := 𝕂) (n := k + 1))
    (N : ℕ) (hpos : 0 < N)
    (hSelf : ∀ (χ : 𝕂ˣ →* ℂˣ) (hχ : IsUnramifiedQuasicharacter χ),
      Nonempty ((unramifiedTwist A.obj χ hχ).representation.Equiv A.obj.representation) ↔
        χ ^ N = 1) :
    Henniart.Numerical.supercuspidalTorsionNumber K A.isoClass = N := by
  let T := K.canonicalTopologicalData
  have hfix (z : ℂˣ) :
      Henniart.Numerical.supercuspidalUnramifiedTwist K k z A.isoClass = A.isoClass ↔ z ^ N = 1 := by
    have hχ := isUnramifiedQuasicharacter_parameter K z
    rw [supercuspidalUnramifiedTwist_isoClass_eq_iff K A z hχ, hSelf _ hχ]
    change T.unramifiedCharacterHom z ^ N = 1 ↔ z ^ N = 1
    rw [← map_pow T.unramifiedCharacterHom z N, ← map_one T.unramifiedCharacterHom]
    exact T.unramifiedCharacter_injective.eq_iff
  let : NeZero N := ⟨Nat.ne_of_gt hpos⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight
    (fun z => (hfix z).trans (mem_rootsOfUnity N z).symm))).trans (Complex.card_rootsOfUnity N)

end Padic

/-- The torsion number and Swan formulas for positive-depth and level-zero maximal simple types. -/
theorem supercuspidalClassTypeInvariants :
    SupercuspidalClassTypeInvariantsStatement.{uK, uV, uT} := by
  intro p _ K k π
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  constructor
  · intro t m ht hm x hx hcontains
    obtain ⟨ψF, S, q, hperiod, hn, hdata⟩ := hx
    obtain ⟨A, rfl, hcontains⟩ := hcontains
    have hdvd : t ∣ k + 1 := by
      simpa only [hperiod, Module.finrank_fin_fun] using
        S.chain.period_dvd_finrank_of_isPrincipalOrder hdata.2.2.1
    let d := GLSimpleTypeData.positiveDepth S q 1 hdata
    have hd : d.ramificationIndex = t := (ramificationIndex_of_positiveDepth K hdata).trans hperiod
    have hpos : 0 < (k + 1) / t := by
      exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdvd) (by omega)
    refine ⟨hdvd, torsionNumber_of_characterPower K A _ hpos ?_,
      swan_of_positiveDepth K A ht hm hperiod hn hdata hcontains hdvd⟩
    intro χ hχ
    have hself :=
      simpleTypeSelfTwist.{uK, uT, uV} K.Carrier (k + 1) (Nat.succ_pos k)
        ψF x.1 x.2 d A.obj A.property hcontains χ hχ
    rw [hd, orderOf_dvd_iff_pow_eq_one] at hself
    exact hself.trans ⟨And.right, fun h => ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, h⟩, h⟩⟩
  · intro x hx hcontains
    obtain ⟨L, hdata⟩ := hx
    obtain ⟨A, rfl, hcontains⟩ := hcontains
    exact ⟨torsionNumber_of_characterPower K A (k + 1) (Nat.succ_pos k)
      (levelZeroSimpleTypeSelfTwist (Nat.succ_pos k) hdata A.obj A.property hcontains),
      swan_of_levelZero K A hdata hcontains⟩

end Langlands.BushnellKutzko
