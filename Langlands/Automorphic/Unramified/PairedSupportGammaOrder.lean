import Langlands.Automorphic.IsobaricLocalSupportOperations
import Langlands.Automorphic.Unramified.IsobaricPairedCuspidalPresentations
import Langlands.Automorphic.Unramified.SupportConstituentPairGamma
import Langlands.Automorphic.CuspidalContragredientLocalCompatibilityProof
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Global.Factors.IsobaricFinitePlaceComparison
import Langlands.Representation.Category.Twist
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.LeviCuspidalQuotientProof
import Langlands.Representation.Smooth.Contragredient.Equivalence
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransportOperations

/-! # Local gamma orders of paired presentations from supercuspidal supports

For two paired cuspidal presentations `X` and `Y` over a number field `F`, a Hecke
character `χ` and a finite place `v`, the order at `s = 0` of the local gamma factor at
`v` of the pair formed by the twist of `X` by `χ` and the contragredient of `Y` is the
number of pairs `(x, y)` with `x` in the supercuspidal support of the local component
of `X`, `y` in that of `Y`, and `x ⊗ (χ_v ∘ det) ≅ y`, counted with multiplicity, when
both supports consist of unitary classes and the local component `χ_v` has absolute
value one. The supports are taken over a p-adic field `K` identified with the
completion at `v`, and `χ_v` is read on `K` through this identification.
-/

noncomputable section

set_option autoImplicit false

universe uF uP uQ uK uV uR

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.Correspondence
open Langlands.VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)
open scoped Classical

variable {F : Type uF} [Field F] [NumberField F]

attribute [local instance] supportPairRationalAddCommGroup supportPairContinuousAddCommGroup
  supportPairSmoothAddCommGroup supportPairFormAddCommGroup supportPairLocalAddCommGroup

variable [CompactSpace (AdeleQuotient F)]

/-- If an irreducible smooth representation `ρ` of `GL_{r+1}(K)` is attached by
`HasPadicLocalComponent` to the class of a cuspidal realization `T`, then the pullback
along `α` of the irreducible local component at `v` of any spectral presentation of `T`
is equivalent to `ρ`. -/
theorem nonempty_localComponent_equiv_of_hasPadicLocalComponent {r : ℕ}
    {T : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{uF, uP} T)
    (v : FinitePlace F) (hP : (P.localComponent v).IsIrreducible)
    {p : ℕ} [Fact p.Prime] {hp : residuePrime v = p} {K : PadicField.{uK} p}
    {α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier)}
    (hρ : T.isoClass.HasPadicLocalComponent.{uF, uQ, uK, uR} v hp K α ρ)
    (hiρ : letI := K.canonicalTopologicalData.topology; ρ.IsIrreducible) :
    letI := (padicFieldAt v hp).algebra
    letI := K.canonicalTopologicalData.topology
    letI := (padicFieldAt v hp).canonicalTopologicalData.topology
    Nonempty (Representation.Equiv ((P.localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
          (continuous_algEquiv K (padicFieldAt v hp) α)
          (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
      ρ.representation) := by
  let := K.canonicalTopologicalData.topology
  let := (padicFieldAt v hp).canonicalTopologicalData.topology
  let := (padicFieldAt v hp).algebra
  obtain ⟨S, Q, hS, ⟨eρ⟩⟩ := hρ
  let g := GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
    (continuous_algEquiv K (padicFieldAt v hp) α)
    (continuous_algEquiv (padicFieldAt v hp) K α.symm)
  have hQ : (Q.localComponent v).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ g).mp ((isIrreducible_iff_of_equiv eρ).mpr hiρ)
  exact ((T.isoClass_eq_iff S).mp hS.symm).elim fun e =>
    (P.nonempty_localComponent_equiv_of_equivalence Q e v hP hQ).map fun ev =>
      (SmoothRep.pullbackEquiv g ev).trans eρ

/-- Let `χK` be a quasi-character of `K` that is the local component `χ_v` read through
`α`. If the pullback along `α` of the local component at `v` of a spectral presentation
`P` is equivalent to `ρ`, then the pullback of the local component at `v` of the twist
of `P` by `χ ∘ det` is equivalent to the twist of `ρ` by `χK ∘ det`. -/
theorem nonempty_heckeDeterminantTwist_localComponent_equiv {r : ℕ}
    {T : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{uF, uP} T)
    (v : FinitePlace F) (χ : HeckeCharacter F)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier))
    (χK : QuasiCharacter K)
    (hχ : ∀ (y : K.Carrierˣ) (z : (padicFieldAt v hp).Carrierˣ),
      (z : (padicFieldAt v hp).Carrier) = α (y : K.Carrier) →
        χK y = χ.finiteComponent v z)
    (he : letI := (padicFieldAt v hp).algebra
      letI := K.canonicalTopologicalData.topology
      letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      Nonempty (Representation.Equiv ((P.localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
          (continuous_algEquiv K (padicFieldAt v hp) α)
          (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
      ρ.representation)) :
    letI := (padicFieldAt v hp).algebra
    letI := K.canonicalTopologicalData.topology
    letI := (padicFieldAt v hp).canonicalTopologicalData.topology
    Nonempty (Representation.Equiv
      (((P.heckeDeterminantTwist χ).localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
          (continuous_algEquiv K (padicFieldAt v hp) α)
          (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
      (ρ.twist (χK.toMonoidHom.comp GeneralLinear.determinant)
        ((RankinSelberg.quasicharacter_isOpen_ker K.canonicalTopologicalData χK).preimage
          (K.canonicalTopologicalData.generalLinearDeterminant (r + 1)).continuous)).representation) := by
  subst hp
  let φ := (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
  let J := padicField v
  let := K.canonicalTopologicalData.topology
  let := J.canonicalTopologicalData.topology
  let := J.algebra
  let g := GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
    (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)
  have hφ : φ.comp g.toMonoidHom = χK.toMonoidHom.comp GeneralLinear.determinant := by
    ext h
    exact congrArg Units.val
      ((HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det χ (r + 1) v _).trans
        (hχ _ _ (GeneralLinear.determinant_fieldEquiv α.toRingEquiv
          (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm) h)).symm)
  exact he.map fun eX =>
    ((SmoothRep.pullbackEquiv g
      ((P.heckeDeterminantTwistLocalComponentEquiv χ v).trans
        ((P.localComponent v).heckeDeterminantTwistRepresentationEquiv χ).symm)).trans
      (equivOfRepresentationEq
        (ρ := (Langlands.twist φ (P.localComponent v).representation).comp g.toMonoidHom)
        (σ := Langlands.twist (φ.comp g.toMonoidHom)
          ((P.localComponent v).representation.comp g.toMonoidHom))
        (MonoidHom.ext fun _ => rfl))).trans
    ((Langlands.twistEquiv (φ.comp g.toMonoidHom) eX).trans
      (equivOfRepresentationEq (congrArg (fun c => Langlands.twist c ρ.representation) hφ)))

/-- In an automorphic twist setup, if the pullback along `α` of the local component at `v`
of the presentation of the contragredient `Td'` of the second realization is equivalent
to `ρ`, then the pullback of the local component at `v` of the presentation of the second
realization `T'` is equivalent to the smooth contragredient of `ρ`. -/
theorem _root_.Langlands.Global.CuspidalPairFunctionalEquation.AutomorphicTwistSetup.nonempty_secondLocalComponent_equiv
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}
    (D : AutomorphicTwistSetup.{uF, uP} ψ r t)
    (v : FinitePlace F) {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p)
    (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (t + 1) K.Carrier))
    (he : letI := (padicFieldAt v hp).algebra
      letI := K.canonicalTopologicalData.topology
      letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      Nonempty (Representation.Equiv ((D.Pd'.localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
          (continuous_algEquiv K (padicFieldAt v hp) α)
          (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
      ρ.representation)) :
    letI := (padicFieldAt v hp).algebra
    letI := K.canonicalTopologicalData.topology
    letI := (padicFieldAt v hp).canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.generalLinearTopologicalGroup (t + 1)
    Nonempty (Representation.Equiv
      ((D.P'.localComponent v).representation.comp
        (GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
          (continuous_algEquiv K (padicFieldAt v hp) α)
          (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
      ρ.contragredient.representation) := by
  subst hp
  let J := padicField v
  let := K.canonicalTopologicalData.topology
  let := J.canonicalTopologicalData.topology
  let := J.algebra
  let := K.canonicalTopologicalData.generalLinearTopologicalGroup (t + 1)
  let := J.canonicalTopologicalData.generalLinearTopologicalGroup (t + 1)
  let g := GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
    (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)
  exact (cuspidalContragredientLocalCompatibility F t D.Td' D.T'
    (CuspidalOperatorRealization.isContragredientOf_symm D.hTd')
    D.Pd' D.P' v (D.hd' v).1 (D.hd' v).2 (D.h' v).1 (D.h' v).2).elim fun hDual =>
    he.map fun eY =>
      ((SmoothRep.pullbackEquiv g hDual).trans
        (CuspidalSupport.QuotientAssembly.smoothDualPullbackEquiv
          (D.Pd'.localComponent v).representation g).symm).trans
      (smoothContragredientEquiv eY).symm

namespace PairedCuspidalPresentation

/-- Let `ρX` and `ρY` be the local components at `v` of the classes of `X` and `Y`,
over a p-adic field `K` identified with the completion at `v` by `α`, with supercuspidal
supports `sX` and `sY` of unitarizable classes. Let `χK` be a unitary quasi-character of
`K` that is the local component `χ_v` read through `α`. Then the order at `s = 0` of the
local gamma factor at `v` of the pair setup of `X` and the dual of `Y`, twisted by `χ`,
is the number of pairs `(x, y) ∈ sX × sY` with `x ⊗ (χK ∘ det) = y`, counted with
multiplicity. -/
theorem localPairGammaOrder_support {r t : ℕ} (X : PairedCuspidalPresentation.{uF, uP} F r)
    (Y : PairedCuspidalPresentation.{uF, uP} F t) (v : FinitePlace F) (χ : HeckeCharacter F)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (ρX : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r + 1) K.Carrier))
    (ρY : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (t + 1) K.Carrier))
    (hX : X.T.isoClass.HasPadicLocalComponent.{uF, uQ, uK, max uK uV} v hp K α ρX)
    (hY : Y.T.isoClass.HasPadicLocalComponent.{uF, uQ, uK, max uK uV} v hp K α ρY)
    (sX sY : Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat))
    (hsX : K.canonicalTopologicalData.IsSupercuspidalSupport ρX
      (sX.map (supercuspidalSupportDatum K)))
    (hsY : K.canonicalTopologicalData.IsSupercuspidalSupport ρY
      (sY.map (supercuspidalSupportDatum K)))
    (huX : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sX, GeneralLinear.SupercuspidalClass.IsUnitarizable x.2)
    (huY : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sY, GeneralLinear.SupercuspidalClass.IsUnitarizable x.2)
    (χK : QuasiCharacter K) (hχK : ∀ y, ‖(χK y : ℂ)‖ = 1)
    (hχ : ∀ (y : K.Carrierˣ) (z : (padicFieldAt v hp).Carrierˣ),
      (z : (padicFieldAt v hp).Carrier) = α (y : K.Carrier) →
        χK y = χ.finiteComponent v z) :
    meromorphicOrderAt ((X.pairSetup Y.dual).localFactors χ (.inr v)).gamma 0 =
      ((((sX.map fun x => (⟨x.1, supercuspidalTwist K χK x.2⟩ :
          Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)).map
        fun x => (sY.count x : ℤ)).sum : ℤ) : WithTop ℤ) := by
  have hiX : letI := K.canonicalTopologicalData.topology; ρX.IsIrreducible := by
    obtain ⟨_, _, _, _, _, _, hi, _⟩ := hsX
    exact hi
  have hiY : letI := K.canonicalTopologicalData.topology; ρY.IsIrreducible := by
    obtain ⟨_, _, _, _, _, _, hi, _⟩ := hsY
    exact hi
  let D := X.pairSetup Y.dual
  have hA := nonempty_heckeDeterminantTwist_localComponent_equiv D.P v χ hp K α ρX χK hχ
    (nonempty_localComponent_equiv_of_hasPadicLocalComponent D.P v (D.h v).1 hX hiX)
  have hB := D.nonempty_secondLocalComponent_equiv v hp K α ρY
    (nonempty_localComponent_equiv_of_hasPadicLocalComponent D.Pd' v (D.hd' v).1 hY hiY)
  have hsA := IsobaricData.isSupercuspidalSupport_twist K hsX χK
  have hsB := IsobaricData.isSupercuspidalSupport_contragredient K hsY
  have huA : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sX.map fun x => (⟨x.1, supercuspidalTwist K χK x.2⟩ :
        Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat),
      GeneralLinear.SupercuspidalClass.IsUnitarizable x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact (IsobaricData.isUnitarizable_supercuspidalTwist_iff K χK hχK y.2).mpr (huX y hy)
  have huB : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sY.map fun x => (⟨x.1, supercuspidalDual K x.2⟩ :
        Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat),
      GeneralLinear.SupercuspidalClass.IsUnitarizable x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact (IsobaricData.isUnitarizable_supercuspidalDual_iff K y.2).mpr (huY y hy)
  refine hA.elim fun eA => hB.elim fun eB => ?_
  rw [AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_supportCount D χ v hp
    K α _ _ _ _ hsA hsB huA huB eA eB, IsobaricData.map_supercuspidalDual_map_supercuspidalDual]

end PairedCuspidalPresentation

end Langlands.Automorphic.Unramified
