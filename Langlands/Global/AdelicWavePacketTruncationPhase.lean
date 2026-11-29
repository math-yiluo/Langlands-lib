import Langlands.Global.ArthurTruncationCentralTranslation
import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.AdelicWavePacketSpectralCoordinates
import Langlands.Global.AdelicWavePacketChamberDecayReduction
import Langlands.Analysis.CompactSpectralPacketPairing

/-! # The central Fourier phase after Arthur truncation -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces PositiveRealTorus
open Langlands.Analysis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T A : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- On a central point with the given logarithm, the imaginary parameter power is the
Fourier character in the dual central coordinates. -/
theorem parameterPower_eq_centralPhase (J : Set (characterLattice T))
    {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
    (y : Fin m → ℝ) (a : AdelicGroupPoints F T.toGrp)
    (hlog : characterLog F T.toGrp a = cocharacterFunctional (∑ r, y r • (b r : V T)))
    (lam : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    parameterPower F _ (imaginaryParameter F _ lam)
      (map F _ _ (torusToParabolic F i ν J) a) =
      coordinatePhase (wavePacketCentralFrequency b (restrictToTorus F i ν J lam)) y := by
  let v : V T := ∑ r, y r • (b r : V T)
  have hp : characterLog F _ (map F _ _ (torusToParabolic F i ν J) a) =
      toCharacterDual F i ν J v := by
    rw [characterLog_map, hlog]
    apply AddMonoidHom.ext
    intro χ
    change pair T ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict (torusToParabolic F i ν J) χ) v =
      pair T (rationalCharacterRestrictReal (torusToParabolic F i ν J) ((1 : ℝ) ⊗ₜ[ℤ] χ)) v
    rw [rationalCharacterRestrictReal_tmul]
  rw [parameterPower, hp, ChamberDecay.complexParameterPairing_imaginaryParameter,
    realParameterPairing_toCharacterDual, coordinatePhase]
  simp only [v, map_sum, map_smul, smul_eq_mul, wavePacketCentralFrequency_apply, mul_comm (y _)]

/-- A family member with the central transformation law separates into its Fourier phase and
its norm-one truncation, evaluated at the corresponding point of the full quotient. -/
def WavePacketTruncationPhaseStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T A : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (_hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (Tp : V T)
    (J : Set (characterLattice T)) (f : A ⟶ T),
    IsSplitTorus A.toGrp → IsCentral (CommGroupScheme.groupHom f ≫ i) →
    ∀ {m : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
      (y : Fin m → ℝ) (a : AdelicGroupPoints F A.toGrp),
    characterLog F T.toGrp (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f) a) =
      cocharacterFunctional (∑ r, y r • (b r : V T)) →
    ∀ (lam : RealCharacterParameter F (Standard.parabolicScheme i ν J))
      (φ : AdelicGroupPoints F G → ℂ),
    let z := map F A.toGrp G (CommGroupScheme.groupHom f ≫ i) a
    let s := parameterPower F _ (imaginaryParameter F _ lam)
      (map F _ _ (torusToParabolic F i ν J)
        (map F A.toGrp T.toGrp (CommGroupScheme.groupHom f) a))
    (∀ r ∈ rationalSubgroup F G, ∀ g, φ (r * g) = φ g) →
    (∀ g, φ (g * z) = s * φ g) →
    ∀ q : NormOneRationalQuotient F G,
      truncation hG hi D hK hρ Tp φ
        (LeftCosetSpace.mk (rationalSubgroup F G) ((q.out : AdelicGroupPoints F G) * z)).out =
      coordinatePhase (wavePacketCentralFrequency b (restrictToTorus F i ν J lam)) y *
        normOneTruncation hG hi D hK hρ Tp (fun g => φ g) q.out

/-- Transport the scalar through truncation, and use rational invariance to evaluate the
full quotient expression at the product of the chosen norm-one point and the central point. -/
theorem wavePacketTruncationPhase : WavePacketTruncationPhaseStatement := by
  intro F _ _ G _ _ T A i _ ν hG hi hν D K hK hρ Tp J f hA hc m b y a hlog lam φ z s hinv hz q
  let L := truncation hG hi D hK hρ Tp φ
  have hLinv : ∀ r ∈ rationalSubgroup F G, ∀ g, L (r * g) = L g :=
    fun r hr g => Idempotence.truncation_rational_mul hG hi hν D hK hρ Tp φ hinv hr g
  change L (LeftCosetSpace.mk (rationalSubgroup F G) ((q.out : AdelicGroupPoints F G) * z)).out = _
  rw [LeftCosetSpace.out_mk_of_invariant (rationalSubgroup F G) L hLinv,
    normOneTruncation_restrict hG hi D hK hρ hν Tp]
  have htrans := truncation_rightTranslate_splitCentral hi hK hρ hG D f hA hc a Tp φ
    (q.out : AdelicGroupPoints F G)
  change truncation hG hi D hK hρ Tp (fun g => φ (g * z)) q.out =
    L ((q.out : AdelicGroupPoints F G) * z) at htrans
  rw [← htrans, funext hz, truncation_const_mul]
  exact congrArg (· * L q.out) (parameterPower_eq_centralPhase J b y _ hlog lam)

end Langlands.Global.ArthurTruncation
