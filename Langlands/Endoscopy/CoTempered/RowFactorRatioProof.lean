import Langlands.Endoscopy.CoTempered.RowFactorRatio
import Langlands.Endoscopy.CoTempered.MixedTraceSum
import Langlands.Endoscopy.LClassNormalizationProof
import Langlands.Endoscopy.Parameter.SumGammaProof
import Langlands.Endoscopy.Parameter.PairwiseCancellation
import Langlands.Correspondence.AutomorphicPairFactors
import Langlands.Correspondence.BaseLocalEuler
import Langlands.Correspondence.RankOneEpsilonFieldTransport
import Langlands.Representation.NormalizedIntertwining.LanglandsPairShiftedFactors

/-! # From Rankin–Selberg row factors to common-closure monodromy factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open CommonClosureWeilDeligne Langlands.Endoscopy.LocalFactor
open NormalizedIntertwining RankinSelberg _root_.Polynomial Filter _root_.Topology
open Correspondence Weil.Local MixedOperators

universe u t l
namespace RowComparison
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime]

section Standalone
variable (K : PadicField.{u} p)
local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance (n : ℕ) : TopologicalSpace (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopology n
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopologicalGroup n

local notation "Param" n => LRep nonarchimedean (localWeilGroup K) n

variable (ψ : NontrivialAdditiveCharacter K) (ν : PadicAbelian.SelfDualHaar K.canonicalTopologicalData ψ)

/-- Use the same parameter in the bottom field of its own closure. -/
private def bottom {n : ℕ} (X : Param n) := changeWeil (baseWeilEquiv K).symm X

open WeilDeligneRepresentation in
private def bottomEquiv {n : ℕ} (X : Param n) :
    WeilDeligneRepresentation.Equiv
      (restrict (weilSubgroup K (baseExtension K)).subtype (localWDPair.{u,t} K X).dual)
      (artinFactorPair.{u,t} K (baseExtension K) (bottom K X)) := by
  refine (restrictDualEquiv _ _).trans (WeilDeligneRepresentation.dualEquiv ?_)
  refine ⟨Representation.Equiv.mk
    ((ULift.moduleEquiv : ULift.{max u t} (Fin n → ℂ) ≃ₗ[ℂ] _).trans ULift.moduleEquiv.symm)
    (fun _ => ?_), ?_⟩ <;> rfl

open WeilDeligneRepresentation in
private def bottomTensor {m n : ℕ} (X : Param m) (Y : Param n) :
    WeilDeligneRepresentation.Equiv
      (tensor (artinFactorPair.{u,t} K (baseExtension K) (bottom K X))
        (artinFactorPair.{u,t} K (baseExtension K) (bottom K Y)))
      (artinFactorPair.{u,t} K (baseExtension K) (bottom K (tensorL X Y))) := by
  let f := (tensorDualEquiv (localWDPair.{u,max u t} K X) (localWDPair.{u,max u t} K Y)).trans
    (WeilDeligneRepresentation.dualEquiv (localWDPairTensorEquiv K X Y).symm)
  let b := (weilSubgroup K (baseExtension K)).subtype
  exact (restrictTensorEquiv b (localWDPair.{u,max u t} K X).dual
    (localWDPair.{u,max u t} K Y).dual).symm.trans (restrictEquiv b f)

open WeilDeligneRepresentation in
private theorem euler {m n : ℕ} (X : Param m) (Y : Param n) (L : ℂ[X])
    (h : GLNormalization.artinPairL K (classOf (localWDPair.{u,t} K X))
      (classOf (localWDPair.{u,t} K Y)) = (algebraMap ℂ[X] (RatFunc ℂ) L)⁻¹) (z : ℂ) :
    pairL K (baseExtension K) (artinFactorPair.{u,t} K (baseExtension K)
      (bottom K (tensorL X Y))) (baseGeometricFrobenius K) z =
      (L.eval (spectralPoint K.canonicalTopologicalData.residueCardinality z))⁻¹ := by
  let D := (tensor (localWDPair.{u,t} K X) (localWDPair.{u,t} K Y)).dual
  have hL : WeilDeligne.eulerPolynomial D (localInertia K) (localGeometricFrobenius K) = L :=
    RatFunc.algebraMap_injective ℂ (inv_inj.mp h)
  let f : WeilDeligneRepresentation.Equiv D (localWDPair.{u,t} K (tensorL X Y)).dual :=
    WeilDeligneRepresentation.dualEquiv (localWDPairTensorEquiv K X Y).symm
  have he := eulerPolynomial_base_of_equiv K D _ ((restrictEquiv _ f).trans
    (bottomEquiv K (tensorL X Y))) (baseGeometricFrobenius K)
  rw [hL] at he
  change ((WeilDeligne.eulerPolynomial (artinFactorPair.{u,t} K (baseExtension K)
    (bottom K (tensorL X Y))) (inertia K (baseExtension K)) (baseGeometricFrobenius K).val).eval
    (spectralParameter (residueCardinality K (baseExtension K))
      (residueCardinality_pos K (baseExtension K)) z : ℂ))⁻¹ = _
  rw [he, spectralPoint_eq_spectralParameter _ K.canonicalTopologicalData.residueCardinality_real_pos]
  simp only [spectralParameter, baseResidueCardinality_real]

open WeilDeligneRepresentation in
private theorem epsilon {m n : ℕ} (X : Param m) (Y : Param n) (e : ℂˣ × ℤ)
    (a : ReciprocityFamily K) (ε : NonabelianSystem.Assignment.{u,t} K)
    (hε : NonabelianSystem.IsSystem K a ε)
    (h : GLNormalization.IsArtinPairEpsilon K a ε hε ψ (classOf (localWDPair.{u,t} K X))
      (classOf (localWDPair.{u,t} K Y)) e) (z : ℂ) :
    (conditionalEpsilonValue K a ε hε (baseExtension K) (baseFieldAdditiveCharacterEquiv K ψ)
      (baseFieldHaarMeasureEquiv K ν.val) (artinFactorPair.{u,t} K (baseExtension K)
        (bottom K (tensorL X Y))) (artinFactorPair_continuous K _ _) (baseGeometricFrobenius K) z : ℂ) =
      epsilonMonomial K.canonicalTopologicalData.residueCardinality e.1 e.2 z := by
  have he := h.2.2 (baseFieldAdditiveCharacterEquiv K ψ) (baseFieldHaarMeasureEquiv K ν.val)
    (artinFactorPair.{u,t} K _ (bottom K X)) (artinFactorPair.{u,t} K _ (bottom K Y))
    ⟨fun _ => rfl, (isSelfDual_baseFieldTransport_iff K ψ ν.val).mpr ν.property,
      ⟨(localWDPair K X).dual, rfl, ⟨bottomEquiv K X⟩⟩,
      ⟨(localWDPair K Y).dual, rfl, ⟨bottomEquiv K Y⟩⟩⟩
    (artinFactorPair_continuous K _ _) (artinFactorPair_continuous K _ _)
    (baseGeometricFrobenius K) z
  unfold CommonClosureGamma.conditionalPairEpsilonValue at he
  rw [conditionalEpsilonValue_eq_of_equiv K a ε hε _ _ _ _
    (artinFactorPair_continuous K _ _) (bottomTensor K X Y)] at he
  exact he

/-- The arithmetic factor certificates give the inverse modified gamma function,
with the character and self-dual measure transported to the bottom field. -/
private theorem arithmetic {m n : ℕ} (X : Param m) (Y : Param n) (L : ℂ[X]) (e : ℂˣ × ℤ)
    (a : ReciprocityFamily K) (ε : NonabelianSystem.Assignment.{u,t} K)
    (hε : NonabelianSystem.IsSystem K a ε)
    (hL : GLNormalization.artinPairL K (WeilDeligneRepresentation.classOf (localWDPair.{u,t} K X))
      (WeilDeligneRepresentation.classOf (localWDPair.{u,t} K Y)) = (algebraMap ℂ[X] (RatFunc ℂ) L)⁻¹)
    (he : GLNormalization.IsArtinPairEpsilon K a ε hε ψ
      (WeilDeligneRepresentation.classOf (localWDPair.{u,t} K X))
      (WeilDeligneRepresentation.classOf (localWDPair.{u,t} K Y)) e) (z : ℂ) :
    rowNormalizer K.canonicalTopologicalData.residueCardinality L e z =
      (normalizedGamma.{u,t} K (baseExtension K) (bottom K (tensorL X Y))
        (baseFieldAdditiveCharacterEquiv K ψ) (baseFieldHaarMeasureEquiv K ν.val) z)⁻¹ := by
  rw [normalizedGamma_eq K _ _ _ _ a ε hε (baseGeometricFrobenius K)]
  unfold parameterGamma modifiedGamma arthurGamma rowNormalizer
  dsimp only
  erw [epsilon K ψ ν X Y e a ε hε he z, euler K X Y L hL, euler K X Y L hL]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

variable (c : FullMap.{u,t,max u l} K)

/-- A specified smooth representation realizes the Artin image of an L-parameter. -/
private def Matches {n : ℕ} (hn : 0 < n) (X : Param n)
    (P : SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)) : Prop :=
  ∃ A : AutomorphicObject.{u,max u l} K ⟨n,hn⟩,
    GLNormalization.onLClasses K (GLNormalization.artinMap K c) ⟨n,hn⟩ (lClassOf X) =
      automorphicClassOf K A ∧ Nonempty (A.obj.representation.Equiv P.representation)

private theorem matches_dual (hc : IsFullCorrespondence K c) {n : ℕ} {hn : 0 < n}
    {X : Param n} {P : SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)}
    (h : Matches K c hn X P) :
    Matches K c hn (dualL X) P.contragredient := by
  obtain ⟨_,_,_,_,_,_,ho,_⟩ := (GLNormalization.lClassNormalizationStatement p K).2 c hc
  obtain ⟨A,hA,⟨f⟩⟩ := h
  obtain ⟨B,C,hB,hC,⟨g⟩⟩ := ho.2.2.2 ⟨n,hn⟩ (lClassOf X)
  obtain ⟨e⟩ := (automorphicClassOf_eq_iff K B A).mp (hB.trans hA)
  exact ⟨C,hC.symm,⟨g.symm.trans (smoothContragredientEquiv (e.trans f)).symm⟩⟩

/-- Match certificates of arbitrary positive rank against the correspondence. -/
private theorem normalizer (hc : IsFullCorrespondence K c) {m n : ℕ}
    {hm : 0 < m} {hn : 0 < n} {X : Param m} {Y : Param n}
    {Q : SmoothRep.{0,u,max u l} ℂ (GeneralLinear m K.Carrier)}
    {P : SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)}
    (hX : Matches K c hm X Q) (hY : Matches K c hn Y P) {L : ℂ[X]} {e : ℂˣ × ℤ}
    (hL : IsBlockPairLPolynomial.{u,l} K ψ ν Q P L)
    (he : IsBlockPairEpsilonFactor.{u,l} K ψ ν Q P e) (z : ℂ) :
    rowNormalizer K.canonicalTopologicalData.residueCardinality L e z =
      (normalizedGamma.{u,t} K (baseExtension K) (bottom K (tensorL X Y))
        (baseFieldAdditiveCharacterEquiv K ψ) (baseFieldHaarMeasureEquiv K ν.val) z)⁻¹ := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ r =>
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ s =>
      obtain ⟨_,_,_,_,_,_,_,⟨a,ε,hε,_,hf⟩,_⟩ :=
        (GLNormalization.lClassNormalizationStatement p K).2 c hc
      obtain ⟨A,hA,⟨f⟩⟩ := hX
      obtain ⟨B,hB,⟨g⟩⟩ := hY
      obtain ⟨R,b,hR,hr,hb,ha⟩ := (hf ψ r s (lClassOf X) (lClassOf Y)).2.2.2 ν.val ν.property
      change GLNormalization.onLClasses K _ r.succPNat (lClassOf X) = _ at hA
      change GLNormalization.onLClasses K _ s.succPNat (lClassOf Y) = _ at hB
      rw [hA,hB] at hR hb
      have h₁ := (isAutomorphicPairLPolynomial_iff K A B Q P f.symm g.symm).mp hR
      have h₂ := (isAutomorphicPairEpsilonFactor_iff K A B Q P f.symm g.symm).mp hb
      have hLR : L = R := IsLanglandsPairLPolynomial.eq_of_saturated.{u,l,l} K ψ ν hL h₁
      have heb : e = b := IsLanglandsPairEpsilonFactor.unique he
        (langlandsPairEpsilonUniverseComparison.{u,l,l} p K ψ ν.val r s Q P b h₂)
      rw [hLR, heb]
      exact arithmetic K ψ ν X Y R b a ε hε hr ha z

end Standalone

section ChangeField
variable (F : PadicField.{u} p) (E : Extension F)
local notation "K" => E.asPadicField (p := p)
local notation "D" => baseExtension K
local notation "Par" n => LRep nonarchimedean (weilSubgroup F E) n

/-- The bottom Weil group over the standalone field, in the original closure. -/
private def viaBase : weilSubgroup K D ≃ₜ* weilSubgroup F E :=
  (baseWeilEquiv K).symm.trans (standaloneWeilEquiv F E)

private theorem viaBase_norm (w : weilSubgroup K D) :
    normCharacter F E (viaBase F E w) = normCharacter K D w :=
  standaloneWeilEquiv_normCharacter F E w.val

private theorem viaBase_inertia :
    (inertia F E).comap (viaBase F E).toMulEquiv.toMonoidHom = inertia K D := by
  ext w
  exact standaloneWeilEquiv_mem_inertia F E w.val

private theorem viaBase_diagonal (w : weilSubgroup K D) :
    (geometricNorm F E).diagonal (viaBase F E w) = (geometricNorm K D).diagonal w := by
  have hw : (geometricNorm F E).norm (viaBase F E w) = (geometricNorm K D).norm w := by
    apply Complex.ofReal_injective
    rw [← geometricNorm_spec, ← geometricNorm_spec]
    exact congrArg Units.val (viaBase_norm F E w)
  have he : (geometricNorm F E).half (viaBase F E w) = (geometricNorm K D).half w :=
    congrArg Real.sqrt hw
  apply Subtype.ext
  have hd {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (v : WeilNorm G) (g : G) :
      (v.diagonal g).val = !![(v.half g : ℂ), 0; 0, (v.half g : ℂ)⁻¹] :=
    Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (v.positive g)).ne')
  rw [hd, hd, he]

private theorem viaBase_lambda {n : ℕ} (X : Par n) (w : weilSubgroup K D) :
    artinLambda K D (bottom K (changeWeil (standaloneWeilEquiv F E) X)) w =
      artinLambda F E X (viaBase F E w) := by
  have hd : (artinNorm F E).diagonal (viaBase F E w) = (artinNorm K D).diagonal w := by
    apply mul_right_cancel (b := normReversal)
    rw [← normReversal_diagonal, ← normReversal_diagonal, viaBase_diagonal]
  change X.val (viaBase F E w, (artinNorm K D).diagonal w) =
    X.val (viaBase F E w, (artinNorm F E).diagonal (viaBase F E w))
  rw [hd]

/-- Pull back a pair, expressing covariance by the norm in the new coordinates. -/
private def pull (A : Pair.{u,u} F E) : Pair.{u,u} K D where
  toFiniteRepresentation := FiniteRepresentation.restrict (viaBase F E).toMonoidHom A.toFiniteRepresentation
  monodromy := A.monodromy
  nilpotent := A.nilpotent
  covariance w := by
    change A.representation (viaBase F E w) * A.monodromy * A.representation (viaBase F E w⁻¹) =
      (normCharacter K D w : ℂ) • A.monodromy
    rw [map_inv, ← viaBase_norm F E w]
    exact A.covariance _

private def pullDual (A : Pair.{u,u} F E) :
    WeilDeligneRepresentation.Equiv (pull F E A.dual) (pull F E A).dual where
  representationEquiv := (WeilDeligneRepresentation.restrictDualEquiv
    (viaBase F E).toMonoidHom A).representationEquiv
  comm_monodromy := rfl

local notation "baseParam" x => bottom K (changeWeil (standaloneWeilEquiv F E) x)

private def pullGeometric {n : ℕ} (φ : Par n) : WeilDeligneRepresentation.Equiv
    (pull F E (geometricPair.{u,u} F E φ)) (geometricPair.{u,t} K D (baseParam φ)) := by
  refine ⟨Representation.Equiv.mk
    ((ULift.moduleEquiv : ULift.{u} (Fin n → ℂ) ≃ₗ[ℂ] _).trans ULift.moduleEquiv.symm) ?_, ?_⟩
  · intro w
    apply LinearMap.ext
    intro (x : ULift.{u} (Fin n → ℂ))
    apply ULift.ext
    change (φ.val (viaBase F E w, (geometricNorm F E).diagonal (viaBase F E w))).val.mulVec x.down =
      (φ.val (viaBase F E w, (geometricNorm K D).diagonal w)).val.mulVec x.down
    rw [viaBase_diagonal]
  · have hm : deligneMonodromy (baseParam φ) = deligneMonodromy φ := by
      have hr (z : ℂ) : rootAction (baseParam φ) z = rootAction φ z := by
        change (φ.val (viaBase F E 1, deligneRoot z)).val = (φ.val (1,deligneRoot z)).val
        rw [map_one]
      simp only [deligneMonodromy, hr]
    apply LinearMap.ext
    intro (x : ULift.{u} (Fin n → ℂ))
    apply ULift.ext
    change (deligneMonodromy φ).mulVec x.down = (deligneMonodromy (baseParam φ)).mulVec x.down
    rw [hm]

private def pullArtin {n : ℕ} (φ : Par n) : WeilDeligneRepresentation.Equiv
    (artinFactorPair.{u,t} K D (baseParam φ)) (pull F E (artinFactorPair.{u,u} F E φ)) :=
  (WeilDeligneRepresentation.dualEquiv (pullGeometric F E φ)).trans (pullDual F E _).symm

open Langlands.LocalFactor.WeilDeligne in
private theorem transport {n : ℕ} (φ : Par n) :
    monodromyFactor.{u,t} K D (baseParam φ) = monodromyFactor.{u,u} F E φ := by
  let A := artinFactorPair.{u,u} F E φ
  let B := artinFactorPair.{u,t} K D (baseParam φ)
  let f := pullArtin.{u,t} F E φ
  let Φ := baseGeometricFrobenius K
  have hi := viaBase_inertia F E
  have hq : residueCardinality K D = residueCardinality F E := baseResidueCardinality_real K
  have hL : WeilDeligne.eulerPolynomial B (inertia K D) (parameterFrobenius K D).val =
      WeilDeligne.eulerPolynomial A (inertia F E) (parameterFrobenius F E).val := by
    rw [CommonClosureGamma.eulerPolynomial_eq_of_frobenius K D B Φ _,
      eulerPolynomial_eq_of_equiv (inertia K D) f]
    have h := Transport.eulerPolynomial_restrict (viaBase F E).toMulEquiv A (inertia F E) Φ.val
    simp only [hi] at h
    exact h
  have hQ (z : ℂ) : quotientValue K D B (parameterFrobenius K D) z =
      quotientValue F E A (parameterFrobenius F E) z := by
    rw [quotientValue_eq_of_frobenius K D B Φ _]
    have hs : spectralParameter (residueCardinality K D) (residueCardinality_pos K D) z =
        spectralParameter (residueCardinality F E) (residueCardinality_pos F E) z := by
      apply Units.ext
      simp only [spectralParameter, hq]
    have h := Transport.quotientCorrectionValue_restrict (viaBase F E).toMulEquiv A
      (inertia F E) Φ.val (spectralParameter (residueCardinality F E) (residueCardinality_pos F E) z)
    simp only [hi] at h
    conv_lhs at h => rw [← hs]
    have h' : quotientValue K D (pull F E A) Φ z =
        quotientValue F E A (parameterFrobenius F E) z := h
    refine Eq.trans ?_ h'
    apply Units.ext
    simp only [quotientValue, quotientCorrectionValue_eq_eval]
    exact congrArg (eval (spectralParameter (residueCardinality K D)
      (residueCardinality_pos K D) z : ℂ))
      (quotientCorrectionPolynomial_eq_of_equiv (inertia K D) f Φ.val)
  unfold monodromyFactor
  apply congrArg₂ arthurGamma
  · funext z
    change ((WeilDeligne.eulerPolynomial B (inertia K D) (parameterFrobenius K D).val).eval
      (spectralParameter (residueCardinality K D) (residueCardinality_pos K D) z : ℂ))⁻¹ =
      ((WeilDeligne.eulerPolynomial A (inertia F E) (parameterFrobenius F E).val).eval
      (spectralParameter (residueCardinality F E) (residueCardinality_pos F E) z : ℂ))⁻¹
    simp only [hL, spectralParameter, hq]
  · funext z
    exact congrArg Units.val (hQ z)

end ChangeField

section Rows
open StandardParameter Matrix
variable {F : PadicField.{u} p} {E : Extension F} {m n : ℕ} {d : Fin m → ℕ}
local notation "K" => E.asPadicField (p := p)
local notation "sW" => standaloneWeilEquiv F E
local notation "Par" n => LRep nonarchimedean (weilSubgroup F E) n

private theorem dual_character (X : Par n) (x : weilSubgroup F E × SL₂) :
    character (dualL X) x = character X x⁻¹ := by
  change trace ((X.val x)⁻¹).valᵀ = trace (X.val x⁻¹).val
  rw [trace_transpose, map_inv]

private theorem sum_character {N : ℕ} (X : ∀ i, Par (d i))
    (e : (Σ i, Fin (d i)) ≃ Fin N) :
    ∃ U : Par N, (∀ x, character U x = ∑ i, character (X i) x) ∧
      ∀ z, monodromyFactor.{u,u} F E U z = ∏ i, monodromyFactor.{u,u} F E (X i) z := by
  obtain ⟨U,hU⟩ := directSumL X e
  refine ⟨U,fun x => ?_,(sumGamma.{u,u} F E U X e 1 ?_).1⟩
  · simp only [character, hU, ← trace_blockDiagonal']
    exact Equiv.sum_comp e.symm (fun j => (blockDiagonal' fun i =>
      ((X i).val x).val) j j)
  · intro x
    rw [hU, Units.val_one, one_mul, mul_one]

/-- Identify a matching representative by its character on the full product. -/
private theorem matches_of_trace {c : FullMap.{u,t,max u l} K}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {P : MixedSign.Space.{u,max u l} F E (∑ i, d i)} {h : 0 < ∑ i, d i}
    (hp : HasParameter.{u,t,l} c Y P h) (X : Par (∑ i, d i))
    (ht : ∀ x, character X x = ∑ i, character (associatedArtinRep (Y i)) x) :
    Matches K c h (changeWeil sW X) P := by
  obtain ⟨φ,hφ,A,ha,hA⟩ := hp
  have hs := (completeReducibility F E (∑ i, d i)).1
  have he : lClassOf X = lClassOf (changeWeil (sW).symm φ) := by
    apply class_eq_of_character_eq (hs _) (hs _)
    rintro ⟨w,b⟩
    rw [ht]
    change _ = trace (φ.val ((sW).symm w,b)).val
    rw [hφ, ContinuousMulEquiv.apply_symm_apply]
    rfl
  obtain ⟨g,hg⟩ := Quotient.exact he
  have hc : lClassOf (changeWeil sW X) = lClassOf φ := by
    refine Quotient.sound ⟨g, ?_⟩
    rintro ⟨w,b⟩
    have hh : g * X.val (sW w,b) = φ.val ((sW).symm (sW w),b) * g := hg (sW w,b)
    rwa [ContinuousMulEquiv.symm_apply_apply] at hh
  refine ⟨A,?_,hA⟩
  exact (congrArg (GLNormalization.onLClasses K (GLNormalization.artinMap K c) ⟨_,h⟩) hc).trans ha

/-- Put both singletons in the ranks used for the smooth representations. -/
private theorem singleton_parameters {N : ℕ} (h : N = n) (B B' : Par n)
    (hb : artinLambda F E B = artinLambda F E B') :
    ∃ X X' : Par N, artinLambda F E X = artinLambda F E X' ∧
      (∀ x, character X x = character B x) ∧ (∀ x, character X' x = character B' x) := by
  subst N
  exact ⟨B,B',hb,fun _ => rfl,fun _ => rfl⟩

private theorem split_tensor {N : ℕ} (hn : N = n) (X : Par N) (B : Par n)
    (U : Par (∑ i, d i)) (Y : ∀ i, Par (d i))
    (hx : ∀ x, character X x = character B x)
    (hu : ∀ x, character U x = ∑ i, character (Y i) x) (z : ℂ) :
    monodromyFactor.{u,u} F E (tensorL X (dualL U)) z =
      ∏ i, monodromyFactor.{u,u} F E (tensorL (dualL (Y i)) B) z := by
  subst N
  rw [monodromyFactor_tensor_comm]
  let e : (Σ i, Fin (d i * n)) ≃ Fin ((∑ i, d i) * n) :=
    Fintype.equivOfCardEq (by simp [Finset.sum_mul])
  obtain ⟨V,hV,hprod⟩ := sum_character (fun i => tensorL (dualL (Y i)) B) e
  have hs := (completeReducibility F E ((∑ i, d i) * n)).1
  have he : lClassOf (tensorL (dualL U) X) = lClassOf V := by
    apply class_eq_of_character_eq (hs _) (hs _)
    intro x
    simp only [hV, tensor_character, dual_character, hu, hx, Finset.sum_mul]
  obtain ⟨g,hg⟩ := Quotient.exact he
  rw [monodromyFactor_congr F E _ V g hg, hprod]

private theorem cancel {r : ℕ} (X X' : Par n) (U : Par r)
    (hx : artinLambda F E X = artinLambda F E X')
    (ψ : AdditiveCharacter K (baseExtension K)) (μ : HaarMeasure K (baseExtension K)) (z : ℂ) :
    (normalizedGamma.{u,t} K (baseExtension K)
      (bottom K (tensorL (changeWeil sW X) (dualL (changeWeil sW U)))) ψ μ z)⁻¹ /
    (normalizedGamma.{u,t} K (baseExtension K)
      (bottom K (tensorL (changeWeil sW X') (dualL (changeWeil sW U)))) ψ μ z)⁻¹ =
    monodromyFactor.{u,u} F E (tensorL X' (dualL U)) z /
      monodromyFactor.{u,u} F E (tensorL X (dualL U)) z := by
  let T (A : Par n) := tensorL A (dualL U)
  let V (A : Par n) := bottom K (changeWeil sW (T A))
  have hl (w : weilSubgroup F E) : artinLambda F E (T X') w = artinLambda F E (T X) w := by
    change tensorGL (artinLambda F E X' w, artinLambda F E (dualL U) w) =
      tensorGL (artinLambda F E X w, artinLambda F E (dualL U) w)
    rw [hx]
  have hg (w : weilSubgroup K (baseExtension K)) :
      1 * artinLambda K (baseExtension K) (V X') w = artinLambda K (baseExtension K) (V X) w * 1 := by
    unfold V
    rw [one_mul, mul_one, viaBase_lambda, viaBase_lambda, hl]
  rw [inv_div_inv]
  refine (normalizedGamma_div.{u,t} K _ (V X') (V X) ψ μ 1 hg z).trans ?_
  unfold V
  rw [transport, transport]

end Rows
end RowComparison

open RowComparison StandardParameter in
/-- The normalizing quotient is the quotient of the modified gamma factors in
reverse order. The ordinary Weil constants cancel on the standalone field. -/
theorem rowFactorRatio : RowFactorRatioStatement.{u,t,l} := by
  intro p hp F E ψ ν c hc m n d Y B B' hB P Q Q' ha hb hP hQ hQ' K L L' b b' hL he hL' he' _
  let T (i : Fin m) := associatedArtinRep (Y i)
  let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := Fintype.equivOfCardEq (by simp)
  obtain ⟨U,hU,_⟩ := sum_character T e
  have hn : (∑ _ : Fin 1, n) = n := Fin.sum_univ_one _
  obtain ⟨X,X',hx,hX,hX'⟩ := singleton_parameters hn _ _ hB
  have h₁ := matches_dual K c hc (matches_of_trace hP U hU)
  have h₂ := matches_of_trace hQ X (fun x => by rw [hX, Fin.sum_univ_one])
  have h₃ := matches_of_trace hQ' X' (fun x => by rw [hX', Fin.sum_univ_one])
  refine Eventually.of_forall fun z => ?_
  refine (congrArg₂ (fun a b : ℂ => a / b) (normalizer K ψ ν c hc h₂ h₁ hL he z)
    (normalizer K ψ ν c hc h₃ h₁ hL' he' z)).trans ?_
  refine (cancel.{u,t} X X' U hx (baseFieldAdditiveCharacterEquiv K ψ)
    (baseFieldHaarMeasureEquiv K ν.val) z).trans ?_
  rw [split_tensor hn X' _ U T hX' hU, split_tensor hn X _ U T hX hU,
    Finset.prod_div_distrib]

end Langlands.Endoscopy.CoTempered
