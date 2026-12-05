import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.BaseChange.DistinguishedSigmaLiftMatch
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.BaseChange.SigmaLiftOnSupercuspidals
import Langlands.Correspondence.HenniartBaseChangeSlopeProof
import Langlands.LocalField.PadicTowerModuleTopology
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.Representation.Induction.BinaryProduct
import Langlands.Representation.Category.Twist
import Langlands.Representation.Twist.AlgebraProof

/-! # σ-lifts at a unique place above a finite place, over identified p-adic fields -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uK uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Henniart.Numerical Langlands.BaseChange Langlands.GeneralLinear
open scoped FiniteExtension

variable {p : ℕ} [Fact p.Prime]

local instance uniquePlaceSigmaTopology (K : PadicField.{uK} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology

local instance uniquePlaceSigmaValuativeRel (K : PadicField.{uK} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel

local instance uniquePlaceSigmaLocalField (K : PadicField.{uK} p) :
    IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField

local instance uniquePlaceSigmaCharZero (K : PadicField.{uK} p) : CharZero K.Carrier :=
  letI := K.algebra
  Algebra.charZero_of_charZero (Padic p) K.Carrier

local instance uniquePlaceSigmaGLT2 (K : PadicField.{uK} p) (n : ℕ) :
    T2Space (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_t2Space K.Carrier n

local instance uniquePlaceSigmaGLLocallyCompact (K : PadicField.{uK} p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K.Carrier n

local instance uniquePlaceSigmaGLTotallyDisconnected (K : PadicField.{uK} p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace K.Carrier n

local instance uniquePlaceSigmaRationalGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions M n) := Submodule.addCommGroup _

local instance uniquePlaceSigmaContinuousGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions M n) := Submodule.addCommGroup _

local instance uniquePlaceSigmaSmoothGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions M n) := Submodule.addCommGroup _

local instance uniquePlaceSigmaFormsGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (AutomorphicForms M n) := Submodule.addCommGroup _

local instance uniquePlaceSigmaLocalSpace {M : Type} [Field M] [NumberField M]
    {n : ℕ} {v : FinitePlace M} (A : LocalRealization M n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

/-- The automorphism of the top field of `S` corresponding, through the identification `b`
of `S.top` with the completion `E_w`, to an automorphism `τ` of `E_w` over `F_v`. -/
def galoisTransport (S : CyclicPrimeStep.{uK} p)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (a : S.base.Carrier ≃+* v.adicCompletion F) (b : S.top.Carrier ≃+* w.1.adicCompletion E)
    (hab : ∀ x : S.base.Carrier,
      b (S.embedding x) = FiniteExtension.completionMap v w.1 (a x))
    (τ : w.1.adicCompletion E ≃ₐ[v.adicCompletion F] w.1.adicCompletion E) : S.Gal :=
  letI := S.algebra
  { toRingEquiv := (b.trans τ.toRingEquiv).trans b.symm
    commutes' := fun r => by
      have h1 : τ (FiniteExtension.completionMap v w.1 (a r)) =
          FiniteExtension.completionMap v w.1 (a r) := τ.commutes (a r)
      change b.symm (τ (b (S.embedding r))) = S.embedding r
      rw [hab, h1, ← hab, RingEquiv.symm_apply_apply] }

theorem galoisTransport_apply (S : CyclicPrimeStep.{uK} p)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (a : S.base.Carrier ≃+* v.adicCompletion F) (b : S.top.Carrier ≃+* w.1.adicCompletion E)
    (hab : ∀ x : S.base.Carrier,
      b (S.embedding x) = FiniteExtension.completionMap v w.1 (a x))
    (τ : w.1.adicCompletion E ≃ₐ[v.adicCompletion F] w.1.adicCompletion E)
    (x : S.top.Carrier) : b (galoisTransport S w a b hab τ x) = τ (b x) :=
  b.apply_symm_apply _

theorem galoisTransport_ne_one (S : CyclicPrimeStep.{uK} p)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (a : S.base.Carrier ≃+* v.adicCompletion F) (b : S.top.Carrier ≃+* w.1.adicCompletion E)
    (hab : ∀ x : S.base.Carrier,
      b (S.embedding x) = FiniteExtension.completionMap v w.1 (a x))
    {τ : w.1.adicCompletion E ≃ₐ[v.adicCompletion F] w.1.adicCompletion E} (hτ : τ ≠ 1) :
    galoisTransport S w a b hab τ ≠ 1 := by
  intro h
  apply hτ
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := b.surjective y
  rw [← galoisTransport_apply S w a b hab τ x, h]
  rfl

/-- A nontrivial automorphism of the top field of `S` presents it as a cyclic algebra of
degree `[S.top : S.base]` over the base. -/
theorem isCyclicAlgebra_of_ne_one (S : CyclicPrimeStep.{uK} p) {σ : S.Gal} (hσ : σ ≠ 1) :
    letI := S.algebra
    IsCyclicAlgebra σ S.degree := by
  let := S.algebra
  have := Weil.Local.extensionAlgebra_finiteDimensional S.base S.top S.embedding
  have := S.isGalois
  have : Fact (Nat.card S.Gal).Prime := ⟨S.card_prime⟩
  exact isCyclicAlgebra_of_galois_generator σ
    (fun _ => mem_zpowers_of_prime_card rfl hσ)

set_option maxHeartbeats 1600000 in
/-- Local identification at a unique place. Let `E/F` be a Galois extension of number fields,
`w` the unique place of `E` above the finite place `v` of `F`, and `S` a cyclic prime-degree
step of p-adic fields whose base and top are identified with `F_v` and `E_w` by homeomorphic
field isomorphisms `a`, `b` compatible with the embedding and the completion map. Suppose the
local components `A` at `v` and `B` at `w` of global realizations satisfy the distributional
lift at the distinguished tensor for a nontrivial `σ₀ ∈ Gal(E/F)` with `[E : F] = [S.top : S.base]`,
and `B` is irreducible. If `ρ` is a σ-lift of `π` for the automorphism `σ_S` of `S.top`
corresponding to the completion of `σ₀`, and `A` pulled back along `a` is equivalent to `π`,
then `B` pulled back along `b` is equivalent to `ρ`. -/
theorem nonempty_equiv_of_isSigmaLift_uniquePlace (S : CyclicPrimeStep.{uK} p)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (a : S.base.Carrier ≃+* v.adicCompletion F) (b : S.top.Carrier ≃+* w.1.adicCompletion E)
    (ha : Continuous a) (ha' : Continuous a.symm) (hb : Continuous b) (hb' : Continuous b.symm)
    (hab : ∀ x : S.base.Carrier,
      b (S.embedding x) = FiniteExtension.completionMap v w.1 (a x))
    (σ₀ : E ≃ₐ[F] E) (hσ₀ : σ₀ ≠ 1) (hdeg : Module.finrank F E = S.degree)
    {k : ℕ} (A : LocalRealization F (k + 1) v) (B : LocalRealization E (k + 1) w.1)
    (hA : A.IsAdmissible) (hB : B.IsAdmissible) (hBi : B.representation.IsIrreducible)
    (hAB : IsLiftAtDistinguishedTensor w hw σ₀ (Module.finrank F E) A B)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (k + 1) S.base.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear (k + 1) S.top.Carrier) W)
    (hπi : π.IsIrreducible) (hρi : ρ.IsIrreducible) (hπ : IsAdmissible π) (hρ : IsAdmissible ρ)
    (I : letI := S.algebra
      SigmaIntertwiner (galoisTransport S w a b hab (uniquePlaceCompletionAutEquiv w hw σ₀))
        (k + 1) ρ)
    (c : ℂ)
    (hL : letI := S.algebra
      IsSigmaLift (galoisTransport S w a b hab (uniquePlaceCompletionAutEquiv w hw σ₀))
        (orderOf (galoisTransport S w a b hab (uniquePlaceCompletionAutEquiv w hw σ₀)))
        π hπ ρ hρ I c)
    (eA : Nonempty (Representation.Equiv (A.representation.comp
      (Matrix.GeneralLinearGroup.map a.toRingHom)) π)) :
    Nonempty (Representation.Equiv
      (B.representation.comp (Matrix.GeneralLinearGroup.map b.toRingHom)) ρ) := by
  classical
  let := S.algebra
  let τw := uniquePlaceCompletionAutEquiv w hw σ₀
  let σS := galoisTransport S w a b hab τw
  have hτw : τw ≠ 1 := fun h =>
    hσ₀ ((uniquePlaceCompletionAutEquiv w hw).injective (h.trans (map_one _).symm))
  have hcyc : IsCyclicAlgebra σS S.degree :=
    isCyclicAlgebra_of_ne_one S (galoisTransport_ne_one S w a b hab hτw)
  have hL' : IsSigmaLift σS S.degree π hπ ρ hρ I c := hcyc.2.2.2.1 ▸ hL
  let Kv := v.adicCompletion F
  let Lw := w.1.adicCompletion E
  let : ValuativeRel Kv := (topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField Kv := (topologicalData v).localField
  let : ValuativeRel Lw := (topologicalData w.1).valuativeRel
  let : IsNonarchimedeanLocalField Lw := (topologicalData w.1).localField
  let := LocalFieldTopology.generalLinear_t2Space Kv (k + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace Kv (k + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Kv (k + 1)
  let := LocalFieldTopology.generalLinear_t2Space Lw (k + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace Lw (k + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Lw (k + 1)
  obtain ⟨J₀, c₀, hLift₀⟩ := distinguishedTensorLiftTransport F E k v w hw σ₀
    (Module.finrank F E) A B hA hB hAB
  rw [hdeg] at hLift₀
  have : IsScalarTower (Padic p) S.base.Carrier S.top.Carrier :=
    Weil.Local.extensionAlgebra_isScalarTower S.base S.top S.embedding
  let : IsModuleTopology S.base.Carrier S.top.Carrier :=
    PadicField.padicTowerModuleTopology p S.base S.top
  let aG := fieldEquiv (k + 1) a ha ha'
  let bG := fieldEquiv (k + 1) b hb hb'
  let R : Representation ℂ (GeneralLinear (k + 1) Kv) V := π.comp aG.symm.toMonoidHom
  let S' : Representation ℂ (GeneralLinear (k + 1) Lw) W := ρ.comp bG.symm.toMonoidHom
  let eR : π.Equiv (R.comp (Matrix.GeneralLinearGroup.map a.toRingHom)) :=
    equivOfRepresentationEq (MonoidHom.ext fun g => congrArg π (aG.symm_apply_apply g).symm)
  let eS : ρ.Equiv (S'.comp (Matrix.GeneralLinearGroup.map b.toRingHom)) :=
    equivOfRepresentationEq (MonoidHom.ext fun g => congrArg ρ (bG.symm_apply_apply g).symm)
  obtain ⟨eA⟩ := eA
  have hRA : (A.representation.comp (Matrix.GeneralLinearGroup.map a.toRingHom)).comp
      aG.symm.toMonoidHom = A.representation :=
    MonoidHom.ext fun g => congrArg A.representation (aG.apply_symm_apply g)
  let eRA : R.Equiv A.representation :=
    (BinaryTensor.compEquiv eA.symm aG.symm.toMonoidHom).trans (equivOfRepresentationEq hRA)
  let μ : HarmonicAnalysis.Quasicharacter Kv := 1
  have hμ : (μ.toMonoidHom.comp determinant : GeneralLinear (k + 1) Kv →* ℂˣ) = 1 :=
    MonoidHom.ext fun _ => rfl
  have hμE : ((μ.toMonoidHom.comp (LocalClassField.normUnits Kv Lw)).comp determinant :
      GeneralLinear (k + 1) Lw →* ℂˣ) = 1 :=
    MonoidHom.ext fun _ => rfl
  have eTw : Nonempty ((twist (μ.toMonoidHom.comp determinant) R).Equiv A.representation) := by
    rw [hμ, twist_one]
    exact ⟨eRA⟩
  obtain ⟨e⟩ := distinguishedSigmaLiftMatch sigmaLiftUniqueness S.base.Carrier S.top.Carrier
    Kv Lw σS τw S.degree (k + 1) hcyc a b ha ha' hb hb'
    (FiniteExtension.continuous_completionMap v w.1) hab
    (galoisTransport_apply S w a b hab τw) V W π ρ hπi hρi hπ hρ I c hL' R S' ⟨eR⟩ ⟨eS⟩ μ
    A.Space B.Space A.representation B.representation hBi eTw hA hB J₀ c₀ hLift₀
  rw [hμE, twist_one] at e
  exact ⟨(eS.trans (BinaryTensor.compEquiv e (Matrix.GeneralLinearGroup.map b.toRingHom))).symm⟩

end Langlands.Automorphic.Unramified
