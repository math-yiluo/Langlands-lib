import Langlands.Covering.KazhdanPatterson.KPSegmentReverseProductSocle

/-! # Peeling the later segment in the reverse-product socle -/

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

/-- `S` embeds into an ordered two-factor product at the indicated character. -/
def IsSubrepresentationOfKPPairProduct {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (X : 𝓡 a) (Y : 𝓡 b) (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (S : 𝓡 N) : Prop :=
  letI := (D N).topology
  ∃ P : 𝓡 N, IsKPPairProduct (hn := hn) (hA := hA) ha hb h X Y ω P ∧ S.obj.IsSubrepresentation P.obj

set_option maxHeartbeats 1300000 in
/-- Let `V` embed in `X × Y` and `U` embed in `Y × Z`, with all five factors irreducible.
If `X × Y × Z` has Jacquet multiplicity one, the irreducible socle of `V × Z` embeds in a
product `X × U` at the original outer character. -/
theorem KPProductCalculus.socle_isSubrepresentationOf_pair_of_leftSplit
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {N a b d v u' : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hv : a + b = v) (hu : b + d = u') (hPdeg : v + d = N) (hWdeg : a + u' = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d} {V IV : 𝓡 v} {U IU : 𝓡 u'}
    (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    (hZ : letI := (D d).topology; Z.obj.IsIrreducible)
    (hV : letI := (D v).topology; V.obj.IsIrreducible)
    (hU : letI := (D u').topology; U.obj.IsIrreducible)
    {ωV : Subgroup.center (𝒢 v).Extension →* ℂˣ} {ωU : Subgroup.center (𝒢 u').Extension →* ℂˣ}
    (hIV : IsKPPairProduct (hn := hn) (hA := hA) ha hb hv X Y ωV IV)
    (hVIV : letI := (D v).topology; V.obj.IsSubrepresentation IV.obj)
    (hIU : IsKPPairProduct (hn := hn) (hA := hA) hb hd hu Y Z ωU IU)
    (hUIU : letI := (D u').topology; U.obj.IsSubrepresentation IU.obj)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P S : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) (by omega) hd hPdeg V Z ω P)
    (hS : letI := (D N).topology; Classification.IsIrreducibleSocle P.obj.representation S.obj.representation)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofTriple a b d ha hb hd (by omega)) (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd (by omega) X Y Z) ω) :
    IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA) ha (by omega) hWdeg X U ω S := by
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  obtain ⟨ωX, hX₁⟩ := hcalc.exists_oneBlock_self ha hX
  obtain ⟨ωZ, hZ₁⟩ := hcalc.exists_oneBlock_self hd hZ
  have hVscalar (z : Fˣ) : kpScalarPowerValue V z = kpScalarPowerValue X z * kpScalarPowerValue Y z :=
    (hIV.kpScalarPowerValue_of_isSubrepresentation hV hVIV z).trans
      ((hcalc.pair_scalar ha hb hv hX hY hIV).2 z)
  have hUscalar (z : Fˣ) : kpScalarPowerValue U z = kpScalarPowerValue Y z * kpScalarPowerValue Z z :=
    (hIU.kpScalarPowerValue_of_isSubrepresentation hU hUIU z).trans
      ((hcalc.pair_scalar hb hd hu hY hZ hIU).2 z)
  obtain ⟨hgen, hscalar⟩ := hcalc.pair_scalar (by omega) hd hPdeg hV hZ hP
  obtain ⟨Q, hQ⟩ := hcalc.exists_triple ha hb hd (by omega : a + b + d = N) hX hY hZ hgen
    fun z => by rw [hscalar, hVscalar]
  obtain ⟨W, hW⟩ := hcalc.exists_pair ha (by omega) hWdeg hX hU hgen
    fun z => by rw [hscalar, hVscalar, hUscalar, mul_assoc]
  have hPQ := (hcalc.assoc.leftTriple ha hb hd hv hPdeg hX hY hZ hV hIV hZ₁ hP hQ).1 hVIV
  have hWQ := (hcalc.assoc.rightTriple ha hb hd hu hWdeg hX hY hZ hU hX₁ hIU hW hQ).1 hUIU
  obtain ⟨f, hf⟩ := SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hS
  obtain ⟨g, hg⟩ := hPQ
  have hSQ : S.obj.IsSubrepresentation Q.obj := ⟨f ≫ g, hg.comp hf⟩
  have hQSoc := hQ.isIrreducibleSocle_of_jacquetMultiplicityOne hmult hS.1 hSQ
  have hWSoc := hW.isIrreducibleSocle_of_isSubrepresentation (by omega) hWQ hQSoc
  exact ⟨W, hW, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hWSoc⟩

set_option maxHeartbeats 1300000 in
/-- For `A` preceding `B`, split off the first member of `B`. If `U` is an irreducible
subrepresentation of `Z(B.terminal 1) × Z(A)`, the socle of `Z(B) × Z(A)` embeds into
`Z(B.initial 1) × U` at the original character. -/
theorem KPProductCalculus.socle_isSubrepresentationOf_pair_of_peel_later
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {A B : Seg} (hpre : A.Precedes B) (hlen : 1 < B.val.length)
    {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
    {ωI : Subgroup.center (𝒢 (B.val.initial 1 Nat.one_pos).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (B.val.terminal 1 hlen).degree).Extension →* ℂˣ}
    {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
    {ZI : 𝓡 (B.val.initial 1 Nat.one_pos).degree} {ZT : 𝓡 (B.val.terminal 1 hlen).degree}
    (hZA : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
    (hZB : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (B.val.initial 1 Nat.one_pos) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (B.val.terminal 1 hlen) ωT ZT)
    {N u' : ℕ} (hUdeg : (B.val.terminal 1 hlen).degree + A.val.degree = u')
    (hPdeg : B.val.degree + A.val.degree = N) (hWdeg : (B.val.initial 1 Nat.one_pos).degree + u' = N)
    {ωU : Subgroup.center (𝒢 u').Extension →* ℂˣ} {U : 𝓡 u'}
    (hUi : letI := (D u').topology; U.obj.IsIrreducible)
    (hU : IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA)
      (B.val.terminal 1 hlen).degree_pos A.val.degree_pos hUdeg ZT ZA ωU U)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P S : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos hPdeg ZB ZA ω P)
    (hS : letI := (D N).topology; Classification.IsIrreducibleSocle P.obj.representation S.obj.representation) :
    IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA) (B.val.initial 1 Nat.one_pos).degree_pos
      (by have hpos := A.val.degree_pos; omega) hWdeg ZI U ω S := by
  obtain ⟨IU, hIU, hUIU⟩ := hU
  obtain ⟨IV, hIV, hVIV⟩ := hcalc.exists_initialSplit_product B.val B.property.1.1 B.property.1.2
    1 Nat.one_pos hlen hZB hZI hZT
  have hne := hpre.memberWeakClass_ne_first hUnique 0
  have htail (j : Fin (B.terminal 1 hlen).val.shape.length) :
      (B.terminal 1 hlen).memberWeakClass j ≠ A.memberWeakClass 0 := by
    have he : (B.terminal 1 hlen).memberWeakClass j = B.memberWeakClass (1 + j.val) := by
      rw [KPCuspidalSegment.memberWeakClass_eq_weakClassAt, KPCuspidalSegment.weakClassAt_terminal,
        KPCuspidalSegment.memberWeakClass_eq_weakClassAt, Nat.cast_add, Nat.cast_one]
      change B.weakClassAt (B.val.start + 1 + (j.val : ℤ)) =
        B.weakClassAt (B.val.start + (1 + (j.val : ℤ)))
      rw [add_assoc]
    rw [he]
    exact hpre.memberWeakClass_ne_first hUnique (1 + j.val)
  have hsplit := B.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen
  have htriple : (B.val.initial 1 Nat.one_pos).degree + (B.val.terminal 1 hlen).degree + A.val.degree = N :=
    (congrArg (· + A.val.degree) hsplit).trans hPdeg
  have hmult := hcrit.segmentTripleMultiplicityOne hhead hfac B A hlen hne htail hZI hZT hZA htriple ω
  exact hcalc.socle_isSubrepresentationOf_pair_of_leftSplit (B.val.initial 1 Nat.one_pos).degree_pos
    (B.val.terminal 1 hlen).degree_pos A.val.degree_pos hsplit hUdeg hPdeg hWdeg
    hZI.isIrreducible hZT.isIrreducible hZA.isIrreducible hZB.isIrreducible hUi
    hIV hVIV hIU hUIU hP hS hmult

end Langlands.KazhdanPatterson
