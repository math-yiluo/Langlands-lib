import Langlands.Covering.KazhdanPatterson.KPReverseQuotientProducts
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitHead

/-! # Reassociation of two segment cosocle splits -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection
    ((K r).pointwiseMul (KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K) (H := H) (c := c) (D := D) (ε := ε)

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Reassociate the two splits `X × Y → L` and `X × Z → U`. If the products
of `Y, Z` and of `Y, U` each have an irreducible realization in both orders,
the head can be transferred from `X × (Y × Z)` to `L × Z`. -/
def KPSplitPairHeadFor : Prop :=
  ∀ {a b d l u₀ m N : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hal : a + b = l) (hdu : d + a = u₀) (hbm : b + d = m)
    (hPN : l + d = N) (hWN : b + u₀ = N)
    {X : 𝓡 a} {Y : 𝓡 b} {Z : 𝓡 d} {L : 𝓡 l} {U : 𝓡 u₀} {M : 𝓡 m} {P W : 𝓡 N}
    {ωL : Char l} {ωU : Char u₀} {ωM : Char m} {ω : Char N},
    (letI := (D a).topology; X.obj.IsIrreducible) →
    (letI := (D b).topology; Y.obj.IsIrreducible) →
    (letI := (D d).topology; Z.obj.IsIrreducible) →
    (letI := (D l).topology; L.obj.IsIrreducible) →
    (letI := (D u₀).topology; U.obj.IsIrreducible) →
    IsKPSubrepresentationAndReverseQuotient hn hA hb ha
      ((Nat.add_comm b a).trans hal) Y X L ωL →
    IsKPSubrepresentationAndReverseQuotient hn hA hd ha hdu Z X U ωU →
    IsKPCommutingProduct hn hA K H c D ε hb hd hbm
      ((Nat.add_comm d b).trans hbm) Y Z ωM M →
    IsKPCommutingProduct hn hA K H c D ε hb (by omega) hWN
      ((Nat.add_comm u₀ b).trans hWN) Y U ω W →
    Pair (by omega) hd hPN L Z ω P →
    (∀ {R R' : 𝓡 N},
      Pair (by omega) ha (show m + a = N by omega) M X ω R' →
      Pair ha (by omega) (show a + m = N by omega) X M ω R →
      (letI := (D N).topology; W.obj.IsQuotient R.obj) →
      letI := (D N).topology
      Classification.IsIrreducibleHead R.obj.representation W.obj.representation) →
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation W.obj.representation

set_option maxHeartbeats 1000000 in
/-- The product calculus proves the head transfer for the two splits. -/
theorem KPProductCalculus.isIrreducibleHead_of_splits
    (hcalc : KPProductCalculus hn hA K H c D ε) : KPSplitPairHeadFor hn hA K H c D ε := by
  intro a b d l u₀ m N ha hb hd hal hdu hbm hPN hWN X Y Z L U M P W ωL ωU ωM ω
    hX hY hZ hL hU hLs hUs hM hW hP hHead
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  have hWsplit : IsKPSubrepresentationAndReverseQuotient hn hA hb (by omega) hWN Y U W ω :=
    ⟨W, W, hW.2.1, hW.2.2, SmoothRep.isSubrepresentation_self _, ⟨𝟙 W.obj, fun w => ⟨w, rfl⟩⟩⟩
  have hsplit := hcalc.reassociate_reverseQuotient_left hb hd ha hbm hdu hWN
    hY hZ hX hM.1 hU hUs hWsplit hM.2.1 hM.2.2
  obtain ⟨R', R, hR', hR, _, hWR⟩ := hsplit
  have hRhead := hHead hR' hR hWR
  obtain ⟨_, I, _, hI, _, hLI⟩ := hLs
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar ha (show 0 < m by omega)
    (show a + m = N by omega) hX hM.1 hR
  have hMsc (z : Fˣ) := (hM.2.1.kpScalarPowerValue_of_isSubrepresentation hM.1
    (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hb hd hbm hY hZ hM.2.1).2 z)
  obtain ⟨T, hT⟩ := hcalc.exists_triple ha hb hd (show a + b + d = N by omega)
    hX hY hZ hgen (fun z => (hsc z).trans
      ((congrArg (fun q => kpScalarPowerValue X z * q) (hMsc z)).trans (mul_assoc _ _ _).symm))
  obtain ⟨ωX, hOneX⟩ := hcalc.exists_oneBlock_self ha hX
  obtain ⟨ωZ, hOneZ⟩ := hcalc.exists_oneBlock_self hd hZ
  have hPT := (hcalc.assoc.leftTriple ha hb hd hal hPN hX hY hZ hL hI hOneZ hP hT).2.1 hLI
  obtain ⟨e⟩ := (hcalc.assoc.rightTriple ha hb hd hbm (show a + m = N by omega)
    hX hY hZ hM.1 hOneX hM.2.1 hR hT).2.2 ⟨Iso.refl M⟩
  let _ : Nontrivial P.obj := hP.nontrivial (by omega)
  exact SmoothRep.isIrreducibleHead_of_isQuotient hRhead hR.hasFiniteLength
    (hPT.trans_iso ((ObjectProperty.ι _).mapIso e.symm))

end Langlands.KazhdanPatterson
