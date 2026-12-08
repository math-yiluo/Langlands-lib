import Langlands.Covering.BrylinskiDeligne.PadicPlaceLGroup
import Langlands.Covering.BrylinskiDeligne.NumberFieldGlobalLGroup
import Langlands.Covering.BrylinskiDeligne.DualGroupBaseChange
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapExistenceProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferProof
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Global.Factors.CompletionReciprocityTransport
import Langlands.Global.Arithmetic.HenniartCompletionConjugation
import Langlands.LocalFactor.BrauerKernel.RealizationPlace
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Automorphic.AssociatedFactorStatement

/-! # Local–global maps of L-groups over relative Weil groups at the finite places

Let `K` be a number field, `L / K` a finite Galois extension of number fields and `c` a class
family satisfying `RelativeWeilGroup.IsArithmeticClassFamily`; such a family exists
(`exists_isArithmeticClassFamily`). At a finite place `v` of `K`, the local Weil group of the
`p`-adic field `finitePlacePadicField v` (carrier `K_v`) maps continuously into the relative
Weil group `W_{L/K}`: transport along a `ℚ_p`-algebra isomorphism of `K_v` with the adic
completion `padicFieldAt v h`, followed by a local-to-relative Weil map at a place of `L`
above `v`. Composed with `relativeWeilPowerClass`, this map takes the geometric local reciprocity
class in `K_vˣ/K_vˣⁿ`, inserts it at `v` into `𝔸ˣ/𝔸ˣⁿ` (`finitePlaceIdeleModPow`) and passes to
the quotient `𝔸ˣ/Kˣ𝔸ˣⁿ`, which is the compatibility required by `finitePlaceLGroupLocalGlobal`.
The composite `K_vˣ/K_vˣⁿ → 𝔸ˣ/Kˣ𝔸ˣⁿ` need not be injective. Hence Weissman's L-group of a base
change of a lattice datum to `K_v` maps to the global L-group extension of the lattice datum
over `W_{L/K}`, on the dual groups by `dualGroupPointsBaseChange`.

The maps are over the relative Weil group `W_{L/K}` of a finite Galois extension, not over the
absolute Weil group `W_K` of Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), §13.2. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory Langlands.ClassFieldTheory.Global
  Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

/-- Arithmetic class families exist: the local invariant families of
`localRelativeClassFormation` form class formations with the arithmetic normalization, and
`globalFundamentalClassStatement` gives a class family of global fundamental classes for
them. -/
theorem exists_isArithmeticClassFamily :
    ∃ c : FundamentalClass.ClassFamily.{u}, RelativeWeilGroup.IsArithmeticClassFamily c := by
  let I : ∀ (p : ℕ) [Fact p.Prime], ClassFieldTheory.Local.InvariantFamily.{u, u} p :=
    fun p _ => Classical.choose (ClassFieldTheory.Local.localRelativeClassFormation.{u} p)
  have hI : ∀ (p : ℕ) [Fact p.Prime],
      (I p).RelativeClassFormation ∧ (I p).ArithmeticNormalization := fun p _ =>
    ⟨(Classical.choose_spec (ClassFieldTheory.Local.localRelativeClassFormation.{u} p)).2.1,
      (Classical.choose_spec (ClassFieldTheory.Local.localRelativeClassFormation.{u} p)).1⟩
  obtain ⟨c, ⟨hgen, hres, hinf, hloc⟩, -⟩ := globalFundamentalClassStatement.{u}.2 I hI
  exact ⟨c, I, hI, hgen, hres, hinf, hloc⟩

section FinitePlace

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

attribute [local instance high] idelesModPowCommGroup

variable {K : Type} [Field K] [NumberField K]

section Comparison

variable (v : HeightOneSpectrum (𝓞 K))

/-- The canonical topology of the `p`-adic field `finitePlacePadicField v` is the completion
topology of `K_v`. -/
theorem finitePlacePadicField_canonicalTopology :
    (finitePlacePadicField v).canonicalTopology =
      (inferInstance : TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion) := by
  rw [← PadicField.canonicalTopologicalData_topology,
    ← PadicField.TopologicalData.eq_canonicalTopologicalData (finitePlaceTopologicalData v)]
  rfl

/-- The comparison `finitePlaceCompletionRingEquiv v` of the completion of `K` for the absolute
value `adicAbv` with the adic completion is continuous for the canonical topology of
`finitePlacePadicField v`. -/
theorem continuous_finitePlaceCompletionRingEquiv :
    @Continuous _ _ (finitePlacePadicField v).canonicalTopology _
      (finitePlaceCompletionRingEquiv v) := by
  rw [finitePlacePadicField_canonicalTopology]
  exact (finitePlaceCompletionRingHom_isometry v).continuous

/-- The residue prime of `v`, the rational prime below `v`, is the residue characteristic of
the completion `K_v` used for the Hilbert symbols of `K`. -/
theorem residuePrime_eq_finitePlaceResidueChar :
    residuePrime v = finitePlaceResidueChar v :=
  LocalFactor.NonabelianBrauer.residuePrime_eq_of_ringEquiv v (finitePlacePadicField v)
    (finitePlaceCompletionRingEquiv v).symm (continuous_finitePlaceCompletionRingEquiv v)

/-- In `𝔸ˣ/Kˣ𝔸ˣⁿ`, the class of the idèle class of `x ∈ K_vˣ` (Mathlib's
`IdeleClassGroup.ofAdicCompletion`) is the class of `x` read in the completion for `adicAbv`
and inserted at `v` by `finitePlaceIdeleModPow`. -/
theorem ideleClassPowerClass_ofAdicCompletion (n : ℕ) [NeZero n]
    (x : (finitePlacePadicField v).Carrierˣ) :
    ideleClassPowerClass K n (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v
        (finitePlaceCompletionUnitsContinuousMulEquiv v x)) =
      QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
        (finitePlaceIdeleModPow v n (x : UnitsModPow (finitePlacePadicField v).Carrier n)) := by
  have h : (IdeleGroup.ideleClassGroupEquivMathlib K).symm
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v
        (finitePlaceCompletionUnitsContinuousMulEquiv v x)) =
      IdeleGroup.finitePlaceIdeleClass v (finitePlaceCompletionUnitsContinuousMulEquiv v x) :=
    (MulEquiv.symm_apply_eq _).mpr
      (IdeleGroup.ideleClassGroupEquivMathlib_finitePlaceIdeleClass K v _).symm
  have h' : ∀ y, ideleClassPowerClass K n y = ideleClassModPowEquiv (K := K) (n := n)
      (QuotientGroup.mk' (powMonoidHom (α := _root_.IdeleClassGroup K) n).range
        ((IdeleGroup.ideleClassGroupEquivMathlib K).symm y)) := fun _ => rfl
  rw [h', h]
  rfl

end Comparison

variable {c : FundamentalClass.ClassFamily.{0}} (hc : RelativeWeilGroup.IsArithmeticClassFamily c)
  (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))

include hc in
/-- **Local-to-relative Weil maps at a finite place, from the `p`-adic field `K_v`.** For an
arithmetic class family `c`, a finite Galois extension `L / K` and a finite place `v` of `K`,
there is a continuous homomorphism `τ` from the local Weil group of `finitePlacePadicField v`
to the relative Weil group `W_{L/K}` such that

* (a) `τ` is a local-to-relative Weil map `ι` (`RelativeWeilGroup.IsLocalRelativeWeilMap`, at a
  place `w` of `L` above `v` and a geometric reciprocity candidate `e` of `L_w`) composed with
  the transport `completionWeilEquiv` along a `ℚ_p`-algebra isomorphism `f` of `K_v` with the
  adic completion `padicFieldAt v h`;
* (b) for every `n`, `relativeWeilPowerClass` of `τ g` is the class in `𝔸ˣ/Kˣ𝔸ˣⁿ` of the
  reciprocity class `weilPowerClass (finitePlacePadicField v) n g ∈ K_vˣ/K_vˣⁿ` inserted at
  `v`. -/
theorem exists_finitePlaceRelativeWeilMap :
    ∃ τ : Weil.Local.localWeilGroup (finitePlacePadicField v) →ₜ* RelativeWeilGroup c K L,
      (∃ (h : residuePrime v = finitePlaceResidueChar v)
        (f : letI := (padicFieldAt v h).algebra
          (finitePlacePadicField v).Carrier ≃ₐ[Padic (finitePlaceResidueChar v)]
            (padicFieldAt v h).Carrier)
        (w : FinitePlacesAbove L v)
        (e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w.1))
        (ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c K L),
        RelativeWeilGroup.IsLocalRelativeWeilMap v w.1 e ι ∧
          ∀ g, τ g = ι (completionWeilEquiv v h (finitePlacePadicField v) f g)) ∧
      ∀ (n : ℕ) [NeZero n] (g : Weil.Local.localWeilGroup (finitePlacePadicField v)),
        relativeWeilPowerClass K n c L (τ g) =
          QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
            (finitePlaceIdeleModPow v n (weilPowerClass (finitePlacePadicField v) n g)) := by
  -- the residue prime and the `ℚ_p`-algebra isomorphism `f : K_v ≅ v.adicCompletion K`
  have h := residuePrime_eq_finitePlaceResidueChar v
  let f := completionAlgEquivOfContinuous v (finitePlacePadicField v) h
    (finitePlaceCompletionRingEquiv v).symm (continuous_finitePlaceCompletionRingEquiv v)
  -- a local-to-relative Weil map at a place `w` of `L` above `v`
  let w : FinitePlacesAbove L v := Classical.arbitrary _
  obtain ⟨e, he, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness
    (residuePrime v) (towerPadicField v w.1) (towerPadicField v w.1).canonicalTopologicalData
  obtain ⟨I, hI, hgen, hres, hinf, hloc⟩ := hc
  obtain ⟨ι, hι⟩ :=
    localRelativeWeilMapExistence I hI c ⟨hgen, hres, hinf, hloc⟩ K L v w.1 e he
  let φ := completionWeilEquiv v h (finitePlacePadicField v) f
  refine ⟨ι.comp (φ : Weil.Local.localWeilGroup (finitePlacePadicField v) →ₜ*
      Weil.Local.localWeilGroup (padicField v)), ⟨h, f, w, e, ι, hι, fun g => rfl⟩,
    fun n _ g => ?_⟩
  -- transport the geometric candidate of `K_v` used by `weilPowerClass` to `padicField v`
  obtain ⟨e', he', hrec⟩ := exists_geometric_completionReciprocity v h
    (finitePlacePadicField v) f (LocalClassField.canonicalStandaloneReciprocity _)
    (LocalClassField.canonicalStandaloneReciprocity_geometric _)
  have htr := RelativeWeilGroup.localTransferReciprocity c K L v w.1 e ι hι e' he' (φ g)
  have hu : LocalFactor.RankOne.reciprocityUnits (padicField v) e' (φ g) =
      finitePlaceCompletionUnitsContinuousMulEquiv v
        (LocalFactor.RankOne.reciprocityUnits (finitePlacePadicField v)
          (LocalClassField.canonicalStandaloneReciprocity _) g) :=
    Units.ext (hrec g)
  change (ideleClassPowerClass K n (RelativeWeilGroup.transfer c K L (ι (φ g))))⁻¹ = _
  rw [htr, hu, map_inv, inv_inv, ideleClassPowerClass_ofAdicCompletion]
  rfl

/-- A continuous homomorphism from the local Weil group of `finitePlacePadicField v` to the
relative Weil group `W_{L/K}` with the properties of `exists_finitePlaceRelativeWeilMap`,
chosen. -/
def finitePlaceRelativeWeilMap :
    Weil.Local.localWeilGroup (finitePlacePadicField v) →ₜ* RelativeWeilGroup c K L :=
  Classical.choose (exists_finitePlaceRelativeWeilMap hc L v)

/-- `finitePlaceRelativeWeilMap hc L v` is a local-to-relative Weil map composed with the
transport of local Weil groups along a `ℚ_p`-algebra isomorphism `K_v ≅ padicFieldAt v h`. -/
theorem finitePlaceRelativeWeilMap_isLocalRelativeWeilMap :
    ∃ (h : residuePrime v = finitePlaceResidueChar v)
      (f : letI := (padicFieldAt v h).algebra
        (finitePlacePadicField v).Carrier ≃ₐ[Padic (finitePlaceResidueChar v)]
          (padicFieldAt v h).Carrier)
      (w : FinitePlacesAbove L v)
      (e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v w.1))
      (ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c K L),
      RelativeWeilGroup.IsLocalRelativeWeilMap v w.1 e ι ∧
        ∀ g, finitePlaceRelativeWeilMap hc L v g =
          ι (completionWeilEquiv v h (finitePlacePadicField v) f g) :=
  (Classical.choose_spec (exists_finitePlaceRelativeWeilMap hc L v)).1

/-- `relativeWeilPowerClass` of `finitePlaceRelativeWeilMap hc L v` is the geometric reciprocity
class in `K_vˣ/K_vˣⁿ`, inserted at `v` into `𝔸ˣ/𝔸ˣⁿ` and followed by the quotient map to
`𝔸ˣ/Kˣ𝔸ˣⁿ`. -/
theorem relativeWeilPowerClass_finitePlaceRelativeWeilMap (n : ℕ) [NeZero n]
    (g : Weil.Local.localWeilGroup (finitePlacePadicField v)) :
    relativeWeilPowerClass K n c L (finitePlaceRelativeWeilMap hc L v g) =
      QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range
        (finitePlaceIdeleModPow v n (weilPowerClass (finitePlacePadicField v) n g)) :=
  (Classical.choose_spec (exists_finitePlaceRelativeWeilMap hc L v)).2 n g

section LGroup

open scoped CategoryTheory.MonObj

variable (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] {P : SplitPinning G}
  {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E] (𝔈 : LatticeDatum P Q E)
  (pK : P.BaseChange (finitePlacePadicField v).Carrier)

/-- The homomorphism from Weissman's L-group of the base change of the lattice datum `𝔈` to the
`p`-adic field `K_v` (`LocalLGroup`, over the local Weil group of `finitePlacePadicField v`) to
the global L-group extension of `𝔈` over the relative Weil group `W_{L/K}`
(`NumberFieldGlobalLGroup` with `ρ = relativeWeilPowerClass K n c L`): the map
`finitePlaceLGroupLocalGlobal` for `θ = dualGroupPointsBaseChange pK Q n` and
`τ = finitePlaceRelativeWeilMap hc L v`. -/
def finitePlaceRelativeLGroupLocalGlobal :
    LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n
        (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
        (finitePlaceRootsCharacter v n hζ ε) →*
      NumberFieldGlobalLGroup 𝔈 n hζ ε (relativeWeilPowerClass K n c L) :=
  finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK (dualGroupPointsBaseChange pK Q n).toMonoidHom
    (dualGroupPointsBaseChange_dualCentreCharacter pK Q n) (relativeWeilPowerClass K n c L)
    (finitePlaceRelativeWeilMap hc L v).toMonoidHom
    (relativeWeilPowerClass_finitePlaceRelativeWeilMap hc L v n)

/-- On the dual groups the homomorphism is `dualGroupPointsBaseChange pK Q n`. -/
theorem finitePlaceRelativeLGroupLocalGlobal_inl
    (x : DualGroupPoints (Q.baseChange pK) n) :
    finitePlaceRelativeLGroupLocalGlobal hc L v n hζ ε 𝔈 pK
        ((localLGroupExtension (finitePlacePadicField v) (𝔈.baseChange pK) n
          (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
          (finitePlaceRootsCharacter v n hζ ε)).inl x) =
      (numberFieldGlobalLGroupExtension 𝔈 n hζ ε (relativeWeilPowerClass K n c L)).inl
        (dualGroupPointsBaseChange pK Q n x) :=
  finitePlaceLGroupLocalGlobal_inl v n hζ ε 𝔈 pK _ _ _ _ _ x

/-- The homomorphism covers `finitePlaceRelativeWeilMap hc L v`. -/
theorem finitePlaceRelativeLGroupLocalGlobal_rightHom
    (z : LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n
      (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
      (finitePlaceRootsCharacter v n hζ ε)) :
    (numberFieldGlobalLGroupExtension 𝔈 n hζ ε (relativeWeilPowerClass K n c L)).rightHom
        (finitePlaceRelativeLGroupLocalGlobal hc L v n hζ ε 𝔈 pK z) =
      finitePlaceRelativeWeilMap hc L v
        ((localLGroupExtension (finitePlacePadicField v) (𝔈.baseChange pK) n
          (primitiveRoots_finitePlacePadicField_nonempty v n hζ)
          (finitePlaceRootsCharacter v n hζ ε)).rightHom z) :=
  rfl

end LGroup

end FinitePlace

end Langlands.Covering.BrylinskiDeligne
