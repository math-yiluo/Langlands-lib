import Langlands.BushnellKutzko.SimpleCharacterOrderPresentation
import Langlands.BushnellKutzko.StratumEquivalenceProof
import Langlands.BushnellKutzko.SubfieldLayerLifting
import Langlands.BushnellKutzko.PrincipalOrderConjugacy

/-! # Relative periods and residue scalars for equal simple character pairs -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko

universe uF uV uE uE'

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q) 0

section Strata

variable [FiniteDimensional F V]

private theorem commonCharacter_fieldData
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    (ho : S.chain.order = T.chain.order) (hn : S.n = T.n)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩) :
    elementRamificationIndex F S.b = elementRamificationIndex F T.b ∧
      centralizerLattice S.chain S.b 0 ⊔ S.chain.endFiltration 1 =
        centralizerLattice S.chain T.b 0 ⊔ S.chain.endFiltration 1 := by
  let T₀ := T.withChainAndLevel S.chain S.n ho hn
  let q₀ := q'.withChainAndLevel S.chain S.n ho hn
  have ht₀ : T₀.IsSimple := T.isSimple_withChainAndLevel S.chain S.n ho hn ht
  have hr₀ : T₀.r = 0 := hr'
  have hex : ∃ χ ∈ C[ψF,T₀,q₀], (⟨_, θ'⟩ : CharacterPair G) = ⟨_, χ⟩ := by
    change ∃ χ ∈ simpleCharacters ψF S.chain S.n T.b q'.tail 0, (⟨_, θ'⟩ : CharacterPair G) = ⟨_, χ⟩
    rw [hn]
    exact exists_simpleCharacter_of_order_eq ψF ho.symm T.n T.b q'.tail 0 hθ'
  obtain ⟨χ, hχ, hpχ⟩ := hex
  have hχP : (⟨_, θ⟩ : CharacterPair G) = ⟨_, χ⟩ := hp.trans hpχ
  have hPS : (⟨_, θ⟩ : CharacterPair G) ∈ simpleCharacterPairs ψF S 0 :=
    Set.mem_iUnion.mpr ⟨q, Set.mem_image_of_mem _ hθ⟩
  have hPT : (⟨_, θ⟩ : CharacterPair G) ∈ simpleCharacterPairs ψF T₀ 0 :=
    hχP.symm ▸ Set.mem_iUnion.mpr ⟨q₀, Set.mem_image_of_mem _ hχ⟩
  have hInv := simpleCharacterInvariants F V ψF hψ S.chain S.n 0
    ⟨S, rfl, rfl, hr, hs⟩ ⟨T₀, rfl, rfl, hr₀, ht₀⟩ ⟨_, hPS, hPT⟩
  have hnS : (0 : ℤ) < S.n := hr ▸ S.r_lt_n
  have hnT : (0 : ℤ) < T₀.n := hr₀ ▸ T₀.r_lt_n
  have hcS : ((0 : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b :=
    hr ▸ CentralizerResidue.lt_simpleCriticalDepth_of_isSimple hs
  have hcT : ((0 : ℤ) : WithTop ℤ) < simpleCriticalDepth T₀.chain T₀.b :=
    hr₀ ▸ CentralizerResidue.lt_simpleCriticalDepth_of_isSimple ht₀
  exact ⟨hInv.2.1, CentralizerResidue.sup_eq_of_pair_eq simpleCharacterIntertwining ψF hψ
    (S := S) (T := T₀) hr hr₀ hs ht₀ rfl q q₀ hnS hnT hcS hcT hθ hχ hχP⟩

end Strata

section Fields

variable {E : Type uE} [Field E] [Algebra F E] [Module E V] [IsScalarTower F E V]
  [FiniteDimensional F E] (L : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)

local notation "O[" E "]" => subfieldIntegers F E
local notation "k[" E "]" => ResidueField (subfieldIntegers F E)

include hE in
/-- The relative period times the ramification index is the base period. -/
theorem LatticeChain.subfieldChain_period_mul_ramification :
    let := subfieldIntegers_isDiscreteValuationRing F E
    (L.subfieldChain E hE).period * subfieldRamificationIndex F E = L.period := by
  let := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isFractionRing F E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O[E]
  have h := L.fieldShift_uniformizer_mul_ramification E hE hπ
  change (L.fieldShift E hE (subfieldIntegerUnit E hπ.ne_zero)).toAdd *
    (subfieldRamificationIndex F E : ℤ) = (L.period : ℤ) at h
  rw [← L.subfieldChain_period_eq_shift E hE hπ] at h
  change ((L.subfieldChain E hE).period : ℤ) * _ = _ at h
  exact_mod_cast h

variable [FiniteDimensional F V] [IsDiscreteValuationRing (subfieldIntegers F E)]
  {E' : Type uE'} [Field E'] [Algebra F E'] [Module E' V] [IsScalarTower F E' V]
  [FiniteDimensional F E'] [IsDiscreteValuationRing (subfieldIntegers F E')]
  (hE' : ∀ a : E'ˣ, subfieldUnits F E' V a ∈ L.stabilizer)

omit [FiniteDimensional F E] in
private theorem residueScalars_range_le
    (h : StratumEquivalence.fieldOrder L E ⊔ L.endFiltration 1 =
      StratumEquivalence.fieldOrder L E' ⊔ L.endFiltration 1) :
    let := L.subfieldLayerResidueModule E hE 0
    let := L.subfieldLayerResidueModule E' hE' 0
    (Module.toAddMonoidEnd k[E] (L.Layer 0)).range ≤
      (Module.toAddMonoidEnd k[E'] (L.Layer 0)).range := by
  let := L.subfieldLayerResidueModule E hE 0
  let := L.subfieldLayerResidueModule E' hE' 0
  let α := Module.toAddMonoidEnd k[E] (L.Layer 0)
  let β := Module.toAddMonoidEnd k[E'] (L.Layer 0)
  change α.range ≤ β.range
  intro x hx
  obtain ⟨c, rfl⟩ := RingHom.mem_range.mp hx
  obtain ⟨a, rfl⟩ := residue_surjective c
  have ha := StratumEquivalence.subfieldEmbedding_mem_residueCommutant L hE a.2
  rw [h] at ha
  obtain ⟨b, hb⟩ := StratumEquivalence.exists_integer_sub_mem_layerKernel L hE' ha
  refine ⟨residue O[E'] b, AddMonoidHom.ext fun y => ?_⟩
  obtain ⟨v, hv, rfl⟩ := L.intervalMk_surjective 0 (0 + 1) y
  change residue O[E'] b • L.intervalMk 0 (0 + 1) v hv =
    residue O[E] a • L.intervalMk 0 (0 + 1) v hv
  rw [L.subfieldLayer_residue_smul_mk E' hE', L.subfieldLayer_residue_smul_mk E hE,
    L.intervalMk_eq_iff]
  have hneg := neg_mem (hb v hv)
  change -((a : E) • v - (b : E') • v) ∈ L.lattice 1 at hneg
  rwa [neg_sub] at hneg

include hE hE' in
/-- The common reduction of the centralizer order determines the residue scalar field on
`L₀/L₁`, together with the comparison between the two integral actions. -/
theorem LatticeChain.exists_residueEquiv_of_fieldOrder_sup_eq
    (h : StratumEquivalence.fieldOrder L E ⊔ L.endFiltration 1 =
      StratumEquivalence.fieldOrder L E' ⊔ L.endFiltration 1) :
    ∃ γ : k[E] ≃+* k[E'], ∀ (a : O[E]) (b : O[E']), residue O[E'] b = γ (residue O[E] a) →
      ∀ v ∈ L.lattice 0, (a : E) • v - (b : E') • v ∈ L.lattice 1 := by
  let := L.subfieldLayerResidueModule E hE 0
  let := L.subfieldLayerResidueModule E' hE' 0
  have := L.layer_nontrivial 0
  have : Nontrivial (AddMonoid.End (L.Layer 0)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : L.Layer 0)
    refine ⟨⟨1, 0, fun h => hx ?_⟩⟩
    change (1 : AddMonoid.End (L.Layer 0)) x = (0 : AddMonoid.End (L.Layer 0)) x
    rw [h]
  let α := Module.toAddMonoidEnd k[E] (L.Layer 0)
  let β := Module.toAddMonoidEnd k[E'] (L.Layer 0)
  have he : α.range = β.range := le_antisymm
    (residueScalars_range_le L hE hE' h) (residueScalars_range_le L hE' hE h.symm)
  let eα := RingEquiv.ofBijective α.rangeRestrict
    ⟨fun _ _ h => α.injective (congrArg Subtype.val h), α.rangeRestrict_surjective⟩
  let eβ := RingEquiv.ofBijective β.rangeRestrict
    ⟨fun _ _ h => β.injective (congrArg Subtype.val h), β.rangeRestrict_surjective⟩
  let γ := eα.trans ((RingEquiv.subringCongr he).trans eβ.symm)
  have hγ (c : k[E]) : β (γ c) = α c := by
    have hc : eβ (γ c) = RingEquiv.subringCongr he (eα c) := eβ.apply_symm_apply _
    exact congrArg Subtype.val hc
  refine ⟨γ, fun a b hab v hv => ?_⟩
  have h' := DFunLike.congr_fun ((hγ (residue O[E] a)).symm.trans (congrArg β hab.symm))
    (L.intervalMk 0 (0 + 1) v hv)
  change residue O[E] a • L.intervalMk 0 (0 + 1) v hv =
    residue O[E'] b • L.intervalMk 0 (0 + 1) v hv at h'
  rwa [L.subfieldLayer_residue_smul_mk E hE, L.subfieldLayer_residue_smul_mk E' hE',
    L.intervalMk_eq_iff] at h'

end Fields

variable [FiniteDimensional F V]

set_option maxHeartbeats 800000 in
/-- A common simple character at the same level identifies the relative periods and
compares the two residue fields on the first layer of a common chain. -/
theorem commonCharacter_relativePeriod_and_residueEquiv
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hr : S.r = 0) (hr' : T.r = 0) (hs : S.IsSimple) (ht : T.IsSimple)
    (ho : S.chain.order = T.chain.order) (hn : S.n = T.n)
    {θ : H[S,q] →* ℂˣ} {θ' : H[T,q'] →* ℂˣ} (hθ : θ ∈ C[ψF,S,q])
    (hθ' : θ' ∈ C[ψF,T,q']) (hp : (⟨_, θ⟩ : CharacterPair G) = ⟨_, θ'⟩) :
    let := hs.1.1.fst.toField
    let := ht.1.1.fst.toField
    let := S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    let := T.chain.finiteDimensional_subfield (elementAlgebra T.b)
    let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra T.b)
    (S.chain.subfieldChain (elementAlgebra S.b) hs.1.1.snd).period =
      (T.chain.subfieldChain (elementAlgebra T.b) ht.1.1.snd).period ∧
    ∃ γ : ResidueField (subfieldIntegers F (elementAlgebra S.b)) ≃+*
        ResidueField (subfieldIntegers F (elementAlgebra T.b)),
      ∀ (a : subfieldIntegers F (elementAlgebra S.b)) (b : subfieldIntegers F (elementAlgebra T.b)),
        residue _ b = γ (residue _ a) →
        ∀ v ∈ S.chain.lattice 0, (a : elementAlgebra S.b) • v - (b : elementAlgebra T.b) • v ∈
          S.chain.lattice 1 := by
  let := hs.1.1.fst.toField
  let := ht.1.1.fst.toField
  let := S.chain.finiteDimensional_subfield (elementAlgebra S.b)
  let := T.chain.finiteDimensional_subfield (elementAlgebra T.b)
  let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
  let := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra T.b)
  obtain ⟨hram, hB⟩ := commonCharacter_fieldData ψF hψ S T q q' hr hr' hs ht ho hn hθ hθ' hp
  unfold elementRamificationIndex at hram
  rw [dite_eq_left hs.1.1.fst, dite_eq_left ht.1.1.fst] at hram
  have heS := S.chain.subfieldChain_period_mul_ramification hs.1.1.snd
  have heT := T.chain.subfieldChain_period_mul_ramification ht.1.1.snd
  rw [← hram, ← LatticeChain.period_eq_of_order_eq ho, ← heS] at heT
  have hne := LatticeChain.subfieldRamificationIndex_pos (elementAlgebra S.b) S.chain hs.1.1.snd
  refine ⟨(Nat.eq_of_mul_eq_mul_right hne heT).symm, ?_⟩
  have hEt : ∀ a : (elementAlgebra T.b)ˣ, subfieldUnits F (elementAlgebra T.b) V a ∈ S.chain.stabilizer :=
    fun a => (LatticeChain.stabilizer_eq_of_order_eq ho).symm ▸ ht.1.1.snd a
  apply S.chain.exists_residueEquiv_of_fieldOrder_sup_eq hs.1.1.snd hEt
  rwa [StratumEquivalence.fieldOrder_elementAlgebra S.chain hs.1.1.fst,
    StratumEquivalence.fieldOrder_elementAlgebra S.chain ht.1.1.fst]

end Langlands.BushnellKutzko
