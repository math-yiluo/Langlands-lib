import Langlands.Covering.KazhdanPatterson.KPSegmentReverseSoclePeeling

/-! # Peeling the earlier segment in the reverse-product socle -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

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

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

/-- The first piece of `A` commutes with `B`, and the first weak class of the remainder of
`A` is absent from `B`. -/
def KPSegmentEarlierPeelCondition (A B : Seg) (hlen : 1 < A.val.length) : Prop :=
  KPSegmentsCommute hn hA K H c D ε (A.initial 1 Nat.one_pos) B ∧
    ∀ j : Fin B.val.shape.length, B.memberWeakClass j ≠ (A.terminal 1 hlen).memberWeakClass 0

set_option maxHeartbeats 1300000 in
/-- Suppose the irreducible factors `X` and `Y` commute, `V` embeds in `X × Z`, and `U`
embeds in `Y × Z`. If `X × Y × Z` has Jacquet multiplicity one, the irreducible socle of
`Y × V` embeds into `X × U` at the original character. -/
theorem KPProductCalculus.socle_isSubrepresentationOf_pair_of_commuting_rightSplit
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {N a b d s v u' : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hs : a + b = s) (hv : a + d = v) (hu : b + d = u')
    (hPdeg : b + v = N) (hWdeg : a + u' = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d} {C : 𝓡 s} {V IV : 𝓡 v} {U IU : 𝓡 u'}
    (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    (hZ : letI := (D d).topology; Z.obj.IsIrreducible)
    (hV : letI := (D v).topology; V.obj.IsIrreducible)
    (hU : letI := (D u').topology; U.obj.IsIrreducible)
    {ωC : Subgroup.center (𝒢 s).Extension →* ℂˣ}
    (hC : IsKPCommutingProduct hn hA K H c D ε ha hb hs (by omega) X Y ωC C)
    {ωV : Subgroup.center (𝒢 v).Extension →* ℂˣ} {ωU : Subgroup.center (𝒢 u').Extension →* ℂˣ}
    (hIV : IsKPPairProduct (hn := hn) (hA := hA) ha hd hv X Z ωV IV)
    (hVIV : letI := (D v).topology; V.obj.IsSubrepresentation IV.obj)
    (hIU : IsKPPairProduct (hn := hn) (hA := hA) hb hd hu Y Z ωU IU)
    (hUIU : letI := (D u').topology; U.obj.IsSubrepresentation IU.obj)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P S : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) hb (by omega) hPdeg Y V ω P)
    (hS : letI := (D N).topology; Classification.IsIrreducibleSocle P.obj.representation S.obj.representation)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofTriple a b d ha hb hd (by omega)) (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd (by omega) X Y Z) ω) :
    IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA) ha (by omega) hWdeg X U ω S := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  have hs0 : 0 < s := by omega
  have hv0 : 0 < v := by omega
  have hsN : s + d = N := by omega
  obtain ⟨ωY, hY₁⟩ := hcalc.exists_oneBlock_self hb hY
  obtain ⟨ωZ, hZ₁⟩ := hcalc.exists_oneBlock_self hd hZ
  have hC₁ := hC.2.1
  have hC₂ := hC.2.2
  have hCi := hC.1
  obtain ⟨hgen, hscalar⟩ := hcalc.pair_scalar hb hv0 hPdeg hY hV hP
  have hVscalar (z : Fˣ) : kpScalarPowerValue V z = kpScalarPowerValue X z * kpScalarPowerValue Z z :=
    (hIV.kpScalarPowerValue_of_isSubrepresentation hV hVIV z).trans
      ((hcalc.pair_scalar ha hd hv hX hZ hIV).2 z)
  have hCscalar (z : Fˣ) : kpScalarPowerValue C z = kpScalarPowerValue X z * kpScalarPowerValue Y z :=
    (hC₁.kpScalarPowerValue_of_isSubrepresentation hCi (SmoothRep.isSubrepresentation_self _) z).trans
      ((hcalc.pair_scalar ha hb hs hX hY hC₁).2 z)
  obtain ⟨Q, hQ⟩ := hcalc.exists_triple ha hb hd (by omega : a + b + d = N) hX hY hZ hgen
    fun z => by rw [hscalar, hVscalar]; ring
  obtain ⟨Q', hQ'⟩ := hcalc.exists_triple hb ha hd (by omega : b + a + d = N) hY hX hZ hgen
    fun z => by rw [hscalar, hVscalar]; ring
  obtain ⟨R, hR⟩ := hcalc.exists_pair hs0 hd hsN hCi hZ hgen
    fun z => by rw [hscalar, hVscalar, hCscalar]; ring
  obtain ⟨e⟩ := (hcalc.assoc.leftTriple ha hb hd hs hsN hX hY hZ hCi hC₁ hZ₁ hR hQ).2.2 ⟨Iso.refl C⟩
  obtain ⟨e'⟩ := (hcalc.assoc.leftTriple hb ha hd (by omega) hsN hY hX hZ hCi hC₂ hZ₁ hR hQ').2.2
    ⟨Iso.refl C⟩
  have hPQ' := (hcalc.assoc.rightTriple hb ha hd hv hPdeg hY hX hZ hV hY₁ hIV hP hQ').1 hVIV
  obtain ⟨f, hf⟩ := SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hS
  obtain ⟨g, hg⟩ := hPQ'.trans_iso ((ObjectProperty.ι _).mapIso (e'.symm ≪≫ e))
  have hSQ : S.obj.IsSubrepresentation Q.obj := ⟨f ≫ g, hg.comp hf⟩
  have hQSoc := hQ.isIrreducibleSocle_of_jacquetMultiplicityOne hmult hS.1 hSQ
  have hRSoc := hQSoc.of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e.symm))
  exact hcalc.socle_isSubrepresentationOf_pair_of_leftSplit ha hb hd hs hu hsN hWdeg
    hX hY hZ hCi hU hC₁ (SmoothRep.isSubrepresentation_self _) hIU hUIU hR hRSoc hmult

set_option maxHeartbeats 1300000 in
/-- If `A` precedes `B` and the earlier peel condition holds, the socle of `Z(B) × Z(A)`
embeds into a product of the first member representation of `A` with any irreducible
subrepresentation of `Z(B) × Z(A.terminal 1)`. -/
theorem KPProductCalculus.socle_isSubrepresentationOf_pair_of_peel_earlier
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {A B : Seg} (hpre : A.Precedes B) (hlen : 1 < A.val.length)
    (hpeel : KPSegmentEarlierPeelCondition A B hlen)
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ωI : Subgroup.center (𝒢 (A.val.initial 1 Nat.one_pos).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (A.val.terminal 1 hlen).degree).Extension →* ℂˣ}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ZI : 𝓡 (A.val.initial 1 Nat.one_pos).degree} {ZT : 𝓡 (A.val.terminal 1 hlen).degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (A.val.initial 1 Nat.one_pos) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (A.val.terminal 1 hlen) ωT ZT)
    {N u' : ℕ} (hUdeg : B.val.degree + (A.val.terminal 1 hlen).degree = u')
    (hPdeg : B.val.degree + A.val.degree = N) (hWdeg : (A.val.initial 1 Nat.one_pos).degree + u' = N)
    {ωU : Subgroup.center (𝒢 u').Extension →* ℂˣ} {U : 𝓡 u'}
    (hUi : letI := (D u').topology; U.obj.IsIrreducible)
    (hU : IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA)
      B.val.degree_pos (A.val.terminal 1 hlen).degree_pos hUdeg ZB ZT ωU U)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P S : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos hPdeg ZB ZA ω P)
    (hS : letI := (D N).topology; Classification.IsIrreducibleSocle P.obj.representation S.obj.representation) :
    IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA) (A.val.initial 1 Nat.one_pos).degree_pos
      (by have hpos := B.val.degree_pos; omega) hWdeg ZI U ω S := by
  obtain ⟨hcomm, hAvoidTail⟩ := hpeel
  obtain ⟨IU, hIU, hUIU⟩ := hU
  obtain ⟨IV, hIV, hVIV⟩ := hcalc.exists_initialSplit_product A.val A.property.1.1 A.property.1.2
    1 Nat.one_pos hlen hZA hZI hZT
  obtain ⟨ωC, C, hC⟩ := hcalc.exists_isKPCommutingProduct hcomm hZI hZB rfl (Nat.add_comm _ _)
  obtain ⟨T, hT, hmem⟩ := IsKPSegmentSocle.exists_unique_support hfac B hZB
  have hnot₁ : A.memberWeakClass 0 ∉ T := fun ht => by
    obtain ⟨i, hi⟩ := hmem _ ht
    exact hpre.memberWeakClass_ne_first hUnique i hi
  have hnot₂ : (A.terminal 1 hlen).memberWeakClass 0 ∉ T := fun ht => by
    obtain ⟨i, hi⟩ := hmem _ ht
    exact hAvoidTail i hi
  have hne := (A.terminal_memberWeakClass_ne_zero hlen Nat.one_pos 0).symm
  have hsplit := A.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen
  have htriple : (A.val.initial 1 Nat.one_pos).degree + B.val.degree + (A.val.terminal 1 hlen).degree = N := by omega
  have hmult := hcrit.tripleMultiplicityOne (A.val.initial 1 Nat.one_pos).degree_pos B.val.degree_pos
    (A.val.terminal 1 hlen).degree_pos htriple hZI.isIrreducible hZB.isIrreducible hZT.isIrreducible
    hne hnot₁ hnot₂ (fun _ hT => IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one hfac A hZI hT)
    hT (IsKPSegmentSocle.kpJacquetHeadContains hhead hfac (A.terminal 1 hlen) hZT) ω
  exact hcalc.socle_isSubrepresentationOf_pair_of_commuting_rightSplit (A.val.initial 1 Nat.one_pos).degree_pos
    B.val.degree_pos (A.val.terminal 1 hlen).degree_pos rfl hsplit hUdeg hPdeg hWdeg
    hZI.isIrreducible hZB.isIrreducible hZT.isIrreducible hZA.isIrreducible hUi hC
    hIV hVIV hIU hUIU hP hS hmult

end Langlands.KazhdanPatterson
