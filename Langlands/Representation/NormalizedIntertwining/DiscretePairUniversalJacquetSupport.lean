import Langlands.Representation.Jacquet.StableImageCompletion
import Langlands.Representation.NormalizedIntertwining.DiscretePairCommonLeviFibre
import Langlands.Representation.NormalizedIntertwining.DiscretePairUniversalSupportPolynomial
import Langlands.Representation.NormalizedIntertwining.UnnormalizedContinuation
import Langlands.Representation.Plancherel.UniversalJacquetSupportFromFibres

/-! # The two-block support polynomial in the universal Jacquet module -/

noncomputable section

set_option autoImplicit false

open scoped NNReal TensorProduct CategoryTheory.MonObj

namespace Langlands.NormalizedIntertwining.Unnormalized

open Aubert.General _root_.CategoryTheory Classification GeneralLinear Geometric Induction
open _root_.Langlands.Topology
open PadicField.TopologicalData Plancherel Plancherel.UnramifiedNormalized
open _root_.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology GroupScheme
open _root_.Polynomial

universe uF uV uG uI uW uE

section PolynomialLift

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency.types true

variable {Γ : Type uG} [Group Γ] [TopologicalSpace Γ]
  [LocallyCompactSpace Γ] [NonarchimedeanGroup Γ]
  {P₀ M₀ U₀ : Subgroup Γ} (d : IsSemidirectDecomposition P₀ M₀ U₀)
  (hd : IsClosed (U₀ : Set Γ)) {Idx : Type uI} (norms : Idx → M₀ →* ℝ≥0ˣ)
  (C : SmoothRep.{0, uG, uW} ℂ M₀)
  (N : Subgroup Γ) (hN : IsClosed (N : Set Γ))
  (hMN : M₀ ≤ Subgroup.normalizer (N : Set Γ))

local notation "S" => unramifiedRegularFunctions norms
local notation "Y" => unramifiedCharacters norms
local notation "Jind" => UniversalInduced norms d hd C.representation
local notation "ru" => universalInducedRepresentation norms d hd C.representation
local notation "rc" => complexInducedRepresentation norms d hd C.representation
local notation "mkU" => Jacquet.Localization.mk ru N 1
local notation "Ju₀" => UnramifiedNormalized.jacquetRepresentation norms ru N M₀ hN hMN
local notation "invC" => HaarModulus.closedInverseHalfCharacter N hN M₀ hMN
set_option quotPrecheck false in
local notation "invU" => (jacquetCharacter norms N M₀ hN hMN).toMonoidHom

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

private def SmoothSupportPolynomial (D : SmoothRep.{0, uG, uE} ℂ Γ)
    (ev : D → Γ → W) (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀) (poly : ℂ[X]) : Prop :=
  let q := Jacquet.Localization.mk D.representation N 1
  let J := (Aubert.General.normalizedJacquetFunctor N M₀ hN hMN).obj D
  ∀ f : D, ∃ g : D, quotientSupport P₀ (ev g) ⊆ O₀ ∧ q g = aeval (J.representation a₀) poly (q f)

omit [Module ℂ W] in
private theorem smoothSupportPolynomial_congr
    {D D' : SmoothRep.{0, uG, uE} ℂ Γ} (hD : D = D')
    {ev : D → Γ → W} {ev' : D' → Γ → W} (he : HEq ev ev')
    (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀) (poly : ℂ[X])
    (hf : SmoothSupportPolynomial N hN hMN D ev O₀ a₀ poly) :
    SmoothSupportPolynomial N hN hMN D' ev' O₀ a₀ poly := by
  cases hD
  cases he
  exact hf

private abbrev fullInducedObject (κ : Representation ℂ P₀ W) :=
  SmoothRep.of (Induction.smoothInduced P₀ κ) (Induction.smoothInduced_smooth P₀ κ)

private abbrev fibreTargetAction (κ : Representation ℂ P₀ W) :
    Representation ℂ M₀ (Jacquet.Localization.Coinvariants (Induction.smoothInduced P₀ κ) N 1) :=
  ((Aubert.General.normalizedJacquetFunctor N M₀ hN hMN).obj (fullInducedObject κ)).representation

private def FibreSupportPolynomial (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀)
    (κ : Representation ℂ P₀ W) (poly : ℂ[X]) : Prop :=
  SmoothSupportPolynomial N hN hMN (fullInducedObject κ) (Induction.eval P₀ κ) O₀ a₀ poly

private theorem fibreSupportPolynomial_congr (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀)
    {κ κ' : Representation ℂ P₀ W} (hκ : κ = κ') (poly : ℂ[X])
    (hf : FibreSupportPolynomial N hN hMN O₀ a₀ κ' poly) :
    FibreSupportPolynomial N hN hMN O₀ a₀ κ poly :=
  hκ.symm ▸ hf

private def UniversalSupportPolynomial (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀)
    (poly : Polynomial S) : Prop :=
  ∀ f : Jind, ∃ g : Jind,
    quotientSupport P₀
      (Induction.eval P₀ (universalInducingRepresentation norms d hd C.representation) g) ⊆ O₀ ∧
      mkU g = aeval (Ju₀ a₀) poly (mkU f)

private theorem fibreSupport_of_preimage (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀)
    (poly : Polynomial S) (f w : Jind) (hw : mkU w = aeval (Ju₀ a₀) poly (mkU f)) (χ : Y)
    (hf : FibreSupportPolynomial N hN hMN O₀ a₀
      (complexInducingRepresentation norms d hd C.representation χ) (poly.map (evaluation norms χ))) :
    ∃ y : ComplexInduced norms d hd C.representation χ,
      quotientSupport P₀
        (Induction.eval P₀ (complexInducingRepresentation norms d hd C.representation χ) y) ⊆ O₀ ∧
      Jacquet.Localization.mk (rc χ) N 1 y = Jacquet.Localization.mk (rc χ) N 1
        (inducedEvaluation norms d hd C.representation χ w) := by
  let E := inducedEvaluation norms d hd C.representation χ
  let i := inducedEvaluation_action norms d hd C.representation χ
  let L := quotientEvaluation ru (rc χ) N E i
  let j := Ju₀ a₀
  let a := fibreTargetAction N hN hMN
    (complexInducingRepresentation norms d hd C.representation χ) a₀
  have hL (x : Jacquet.Localization.Coinvariants ru N 1) : L (j x) = a (L x) :=
    quotientEvaluation_twist_action ru (rc χ) N E i M₀ hMN invU invC (fun _ => rfl) a₀ x
  unfold FibreSupportPolynomial SmoothSupportPolynomial at hf
  dsimp only at hf
  obtain ⟨y, hy, hyq⟩ := hf (E f)
  refine ⟨y, hy, ?_⟩
  have hs := (congrArg L.toFun hw).trans (aeval_semilinear_apply L j a hL poly (mkU f))
  exact hyq.trans hs.symm

set_option maxHeartbeats 650000 in
private theorem universalSupportPolynomialOfFibres
    (K : ℕ → OpenSubgroup N) (O₀ : Set (LeftQuotient P₀)) (a₀ : M₀)
    (poly : Polynomial S)
    (hb : BaireSpace Y)
    (hi : ∀ (b : S) (D : Set Y), IsOpen D → D.Nonempty → (∀ χ ∈ D, b.val χ = 0) → b = 0)
    (hk : ∀ n, IsCompact (K n : Set N))
    (he : ∀ D : Set N, IsCompact D → ∃ n, D ⊆ K n)
    (ho : ∀ (x : Γ) (u : N), quotientMap P₀ x ∈ O₀ → quotientMap P₀ (x * (u : Γ)) ∈ O₀)
    (hf : ∀ χ : Y, FibreSupportPolynomial N hN hMN O₀ a₀
      (complexInducingRepresentation norms d hd C.representation χ) (poly.map (evaluation norms χ))) :
    UniversalSupportPolynomial d hd norms C N hN hMN O₀ a₀ poly := by
  intro f
  let x := aeval (Ju₀ a₀) poly (mkU f)
  have hx : ∃ w : Jind, mkU w = x := Jacquet.Localization.mk_surjective ru N 1 x
  obtain ⟨w, hw⟩ := hx
  change ∃ g : Jind,
    quotientSupport P₀
      (Induction.eval P₀ (universalInducingRepresentation norms d hd C.representation) g) ⊆ O₀ ∧
      mkU g = x
  rw [← hw]
  have hlift : UniversalJacquetSupportFromFibresStatement d hd norms C N K O₀ w :=
    universalJacquetSupportFromFibres d hd norms C N K O₀ w
  have hs := hlift hb hi hk he ho
  apply hs
  intro χ
  exact fibreSupport_of_preimage d hd norms C N hN hMN O₀ a₀ poly f w hw χ (hf χ)

end PolynomialLift

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {m : ℕ} (B : BlockShape (m + 1))

local notation "T" => F.canonicalTopologicalData
local instance : TopologicalSpace F.Carrier := (T).topology
local instance : ValuativeRel F.Carrier := (T).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing (T)
local instance : T2Space F.Carrier := (T).fieldT2
local instance : LocallyCompactSpace (GeneralLinear (m + 1) F.Carrier) :=
  (T).generalLinearLocallyCompactSpace _
local instance : NonarchimedeanGroup (GeneralLinear (m + 1) F.Carrier) :=
  (T).generalLinearNonarchimedean _

local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin B.length))
local notation "P" => B.parabolic F.Carrier
local notation "M" => B.leviSubgroup F.Carrier
local notation "U" => B.unipotentSubgroup F.Carrier
local notation "V" => targetRadical F B σ
local notation "h" => B.generalSemidirectDecomposition (F := F.Carrier)
local notation "hU" => B.isClosed_unipotentSubgroup F.Carrier
local notation "hV" => isClosed_targetRadical F B σ
set_option quotPrecheck false in
local notation "hMV" => (targetDecomposition F B σ).levi_le_normalizer
local notation "ν" => leviNorms F B
local notation "R" => unramifiedRegularFunctions ν
local notation "O" => cosetOrbit P V 1
local notation "z" => reverseFirstBlockScalar F B (PadicField.TopologicalData.uniformizerUnit T)

variable (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)

local notation "A" => embeddedInducing T B π 0
local notation "Aₛ" => inducingAction F B π 0
local notation "FS" => FibreSupportPolynomial V hV hMV O z

private abbrev blockInducing (s : Fin B.length → ℂ) :
    Representation ℂ P (BlockTensor T B π) :=
  show Representation ℂ P (leviTensor T B π s) from
    B.inducingRepresentation ((T).leviHalfCharacter B) (leviTensor T B π s).representation

private theorem complexInducingRepresentation_eq_block (s : Fin B.length → ℂ) :
    (complexInducingRepresentation ν h hU Aₛ (parameterMap F B (parameterPoint T s)) :
      Representation ℂ P (BlockTensor T B π)) =
      blockInducing F B π s := by
  have hl := leviInflatedInducing_eq T B (leviTensor T B π s)
  refine Eq.trans ?_ hl
  change Langlands.twist _ ((Langlands.twist _ (inducingAction F B π 0)).comp (h).projection) =
    (Langlands.twist _ (inducingAction F B π s)).comp (h).projection
  rw [← inducingAction_eq_twist F B π s, Langlands.twist_comp _ (inducingAction F B π s),
    closedHalfCharacter_eq_comp_projection h hU (sourceRadical_isUnimodular F B)]

private def CommonLeviFibreSupport (s : Fin B.length → ℂ) (poly : ℂ[X]) : Prop :=
  let A₁ := leviTensor T B π s
  let I := ((T).normalizedParabolicInductionFunctor B).obj A₁
  SmoothSupportPolynomial V hV hMV I
    (Induction.eval P (B.inducingRepresentation ((T).leviHalfCharacter B) A₁.representation))
    O z poly

set_option maxHeartbeats 700000 in
private theorem fibreSupportPolynomial_of_commonLevi (s : Fin B.length → ℂ) (poly : ℂ[X])
    (hf : CommonLeviFibreSupport F B π s poly) : FS (blockInducing F B π s) poly := by
  let κ := blockInducing F B π s
  let e := Induction.eval P κ
  let I := ((T).normalizedParabolicInductionFunctor B).obj (leviTensor T B π s)
  let I₀ := fullInducedObject κ
  let eI : I → G → BlockTensor T B π := e
  have hI : I = I₀ := rfl
  have he : HEq eI e := HEq.rfl
  change SmoothSupportPolynomial V hV hMV I eI O z poly at hf
  change SmoothSupportPolynomial V hV hMV I₀ e O z poly
  exact smoothSupportPolynomial_congr V hV hMV hI he O z poly hf

set_option maxHeartbeats 800000 in
private theorem exists_complexFibreSupport (hB : B.length = 2)
    (Δ : Fin B.length → Segment.{max uF uV, uF} T)
    (hΔ : ∀ i, (Δ i).degree = B.size i)
    (hπ : ∀ i, (T).IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i))
    (hrank : (Δ (Fin.cast hB.symm (1 : Fin 2))).rank =
      (Δ (Fin.cast hB.symm (0 : Fin 2))).rank)
    (s : Fin B.length → ℂ) :
    let i₀ := Fin.cast hB.symm (0 : Fin 2)
    let i₁ := Fin.cast hB.symm (1 : Fin 2)
    FS (complexInducingRepresentation ν h hU Aₛ (parameterMap F B (parameterPoint T s)))
      (segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁)) := by
  intro i₀ i₁
  let poly := segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁)
  apply fibreSupportPolynomial_congr V hV hMV O z
    (complexInducingRepresentation_eq_block F B π s) poly
  apply fibreSupportPolynomial_of_commonLevi
  unfold CommonLeviFibreSupport SmoothSupportPolynomial
  intro A₁ I q J f
  have hf := discretePairCommonLeviFibre.{uF, uV} F B
    (Nat.succ_pos m) hB π Δ hΔ hπ hrank s f
  obtain ⟨g, hs, hq⟩ := hf
  exact ⟨g, hs, hq⟩

private theorem exists_targetCompactExhaustion :
    ∃ K : ℕ → OpenSubgroup V, (∀ n, IsCompact (K n : Set V)) ∧
      ∀ C : Set V, IsCompact C → ∃ n, C ⊆ K n := by
  have hbasis := targetRadical_hasOppositeIwahoriContractionBasis F B σ
  obtain ⟨H, hH, _, hI, _⟩ := hbasis Set.univ isOpen_univ (Set.mem_univ _)
  let t := weylConj F B σ ((permutedShape B σ).blockScalar F.Carrier
    (contractingScalar F (permutedShape B σ)))
  let e (n : ℕ) := HaarModulus.normalizerConj V ⟨t ^ n, pow_mem (hMV hI.mem_levi) n⟩
  let j (n : ℕ) := (V).subtype.comp (e n).toMonoidHom
  let K (n : ℕ) := H.comap (j n) (continuous_subtype_val.comp (e n).continuous)
  refine ⟨K, fun n => ?_, fun C hC => ?_⟩
  · exact ((hV).isClosedEmbedding_subtypeVal.comp
      (e n).toHomeomorph.isClosedEmbedding).isCompact_preimage hH
  · obtain ⟨n, hn⟩ := hI.exists_uniform_exhaust hMV
      (Subtype.val '' C) (hC.image continuous_subtype_val)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    exact ⟨n, fun x hx => hn x ⟨x, hx, rfl⟩⟩

local instance : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance
local instance : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

private theorem blockCharacter_baireSpace : BaireSpace (unramifiedCharacters ν) := by
  let H := leviScheme F B
  let e := ((schemeCharacterEquiv F B).symm.trans
    ((rationalImageUnramifiedContinuousEquiv H
      (continuous_rationalValuationImageProjection H)).symm.trans
      (rationalReductiveImageCharacterCoordinates H
        (leviScheme_isConnectedReductive F B)))).toHomeomorph
  exact e.symm.baireSpace

set_option maxHeartbeats 1000000 in
private theorem blockRegular_eq_zero_of_isOpen (b : R)
    {D : Set (unramifiedCharacters ν)} (hD : IsOpen D) (hne : D.Nonempty)
    (hb : ∀ χ ∈ D, b.val χ = 0) : b = 0 := by
  let H := leviScheme F B
  let e := schemeCharacterEquiv F B
  let eL := leviPointEquiv F B
  let L : R ≃ₐ[ℂ] unramifiedRegularFunctions (schemeNorms F B) :=
    (unramifiedRegularFunctionsEquiv eL (schemeNorms F B)).symm
  have hzeroScheme : L b = 0 := rationalUnramifiedRegular_eq_zero_of_isOpen H
    (continuous_rationalValuationImageProjection H) (leviScheme_isConnectedReductive F B)
    (L b) (hD.preimage e.continuous) (hne.preimage e.surjective) (fun χ hχ =>
      (unramifiedRegularFunctionsEquiv_symm_apply eL (schemeNorms F B) b χ).trans (hb (e χ) hχ))
  have hzero : ∀ c : R, L c = 0 ↔ c = 0 := fun c =>
    RingEquiv.map_eq_zero_iff (f := L.toRingEquiv) (x := c)
  exact (hzero b).mp hzeroScheme

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The product of the cut factors sends every universal Jacquet class into the
image of sections supported in the opposite-radical orbit of the identity. -/
def DiscretePairUniversalJacquetSupportStatement : Prop :=
  ∀ (hB : B.length = 2)
    (Δ : Fin B.length → Segment.{max uF uV, uF} T)
    (hΔ : ∀ i, (Δ i).degree = B.size i),
    (∀ i, (T).IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
    (Δ (Fin.cast hB.symm (1 : Fin 2))).rank = (Δ (Fin.cast hB.symm (0 : Fin 2))).rank →
    let i₀ := Fin.cast hB.symm (0 : Fin 2)
    let i₁ := Fin.cast hB.symm (1 : Fin 2)
    let poly := segmentPairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁)
    UniversalSupportPolynomial h hU ν A V hV hMV O z poly

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem discretePairUniversalJacquetSupport :
    DiscretePairUniversalJacquetSupportStatement.{uF, uV} F B π := by
  intro hB Δ hΔ hπ hrank i₀ i₁ poly
  obtain ⟨K, hK, hcofinal⟩ := exists_targetCompactExhaustion F B
  have hf : ∀ χ : unramifiedCharacters ν, FS (complexInducingRepresentation ν h hU Aₛ χ)
      (poly.map (evaluation ν χ)) := by
    intro χ
    obtain ⟨s, rfl⟩ := parameterMap_surjective F B χ
    let χ := parameterMap F B (parameterPoint T s)
    have hpoly : poly.map (evaluation ν χ) =
        segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁) :=
      discretePairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁) s
    exact hpoly.symm ▸ exists_complexFibreSupport.{uF, uV} F B π hB Δ hΔ hπ hrank s
  exact universalSupportPolynomialOfFibres h hU ν A V hV hMV K O z poly
    (blockCharacter_baireSpace F B) (fun b D => blockRegular_eq_zero_of_isOpen F B b (D := D))
    hK hcofinal (fun x u hx => cosetOrbit_right_invariant P V 1 u hx) hf

end Langlands.NormalizedIntertwining.Unnormalized
