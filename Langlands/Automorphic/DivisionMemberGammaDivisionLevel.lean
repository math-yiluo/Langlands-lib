import Langlands.Automorphic.DivisionMemberGammaOrder
import Langlands.Automorphic.DivisionMemberGammaLevelStatement
import Langlands.Algebra.CentralSimpleScalarExtension
import Langlands.Global.AdelicL2CommonLevel
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology
import Langlands.LocalField.Normalization.Proof

/-! # Conductor bounds and fixed vectors for the summands of `L²([G'])` at a division place

Let `E` be a number field, `A` a central division algebra of dimension `(r + 1)²` over `E`,
`G' = Aˣ`, and `w` a finite place at which `B = E_w ⊗[E] A` is a division algebra. This module
proves the conclusion of `DivisionMemberGammaLevelStatement` at such a place
(`divisionMemberGammaLevel_of_division`), with the irreducibility of the summand `T` used only to
find a nonzero vector of `T` fixed by an open subgroup of `G'(E_w)`.

The right action of `G'(E_w)` on `L²([G'])`, transported to `Bˣ` by the chart
`placeUnitChart w`, is a unitary representation `π` of `Bˣ`; inside the proof of
`divisionMemberGammaLevel_of_division`, a local step identifies `placeCoefficient hG' w y z` with
`unitCoefficient π y z` by unfolding both definitions. The chart is a homeomorphism for the
module topology of `B` (`FiniteAlgebraUnits.affinePointsContinuousEquiv`), so the vectors smooth at
`w` are those fixed by a congruence subgroup `unitLattice F B k`. The normalized absolute value of
`E_w` satisfies `IsNormalizedAbs`. The local estimates `one_sub_le_orderAtZero` and
`le_orderAtZero_of_no_fixed` then give the lower bound `1 - m₁` for the orders of the gamma factors
and, for `N` given, a nonzero vector fixed by the preimage of `unitLattice F B ℓ` in every summand
with a gamma factor of order at most `N`, where `ℓ + 2 - m₁ > N`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory ValuativeRel Topology
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.CentralDivision

section Absolute

variable {E : Type} [Field E] [NumberField E] (w : Langlands.Global.FinitePlace E)

/-- The normalized absolute value of `E_w` satisfies `IsNormalizedAbs` for the residue cardinality
`q_w`. -/
theorem isNormalizedAbs_topologicalData :
    letI : ValuativeRel (FiniteCompletion E w) := (CompletionPadic.topologicalData w).valuativeRel
    letI : IsNonarchimedeanLocalField (FiniteCompletion E w) :=
      (CompletionPadic.topologicalData w).localField
    IsNormalizedAbs (CompletionPadic.topologicalData w).residueCardinality
      (CompletionPadic.topologicalData w).normalizedAbs := by
  intro a ha
  rw [PadicField.TopologicalData.normalizedAbs_of_ne_zero _ ha]
  congr 1
  simp only [PadicField.TopologicalData.ord, neg_neg]
  rfl

end Absolute

section PlaceInclusion

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

/-- A point of `G(F_v)` at a finite place, included in `G(𝔸_F)`, is the inclusion of its finite
adelic part. -/
theorem ofPlace_inr_eq_ofFinite_finite (v : Langlands.Global.FinitePlace F)
    (b : PlaceGroupPoints F G (.inr v)) :
    AdelicGroupPoints.ofPlace F G (.inr v) b =
      AdelicGroupPoints.ofFinite F G (AdelicGroupPoints.finite F G
        (AdelicGroupPoints.ofPlace F G (.inr v) b)) := by
  refine (AdelicGroupPoints.ofFinite_finite_of_atPlace_inl fun u => ?_).symm
  exact AdelicGroupPoints.atPlace_ofPlace_of_ne F G _ _ (by simp) b

/-- The preimage in `G(F_v)` of an open subgroup of `G(𝔸_f)` is an open subgroup. -/
theorem exists_open_ofPlace_inr_finite_mem (v : Langlands.Global.FinitePlace F)
    (W : Subgroup (FiniteAdelicGroupPoints F G)) (hW : IsOpen (W : Set (FiniteAdelicGroupPoints F G))) :
    ∃ U : Subgroup (PlaceGroupPoints F G (.inr v)), IsOpen (U : Set (PlaceGroupPoints F G (.inr v))) ∧
      ∀ b ∈ U, AdelicGroupPoints.finite F G (AdelicGroupPoints.ofPlace F G (.inr v) b) ∈ W := by
  let φ : PlaceGroupPoints F G (.inr v) →* FiniteAdelicGroupPoints F G :=
    (AdelicGroupPoints.finite F G : AdelicGroupPoints F G →* FiniteAdelicGroupPoints F G).comp
      (AdelicGroupPoints.ofPlace F G (.inr v))
  have hφ : Continuous φ :=
    (AdelicGroupPoints.finite F G).continuous.comp (AdelicGroupPoints.continuous_ofPlace F G _)
  exact ⟨W.comap φ, hW.preimage hφ, fun b hb => hb⟩

/-- For a connected reductive `G`, an irreducible closed invariant subspace of `L²([G])` has a
nonzero vector fixed by the right translations by an open subgroup of `G(F_v)` at a finite place
`v`. -/
theorem exists_placeFixed_of_irreducible [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (v : Langlands.Global.FinitePlace F)
    {T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))}
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) T) :
    ∃ x ∈ T, x ≠ 0 ∧ ∃ U : Subgroup (PlaceGroupPoints F G (.inr v)),
      IsOpen (U : Set (PlaceGroupPoints F G (.inr v))) ∧ ∀ b ∈ U,
        RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
          (AdelicGroupPoints.ofPlace F G (.inr v) b) x = x := by
  obtain ⟨W, hW, x, hxT, hx0, hx⟩ := Langlands.Global.exists_fixed_openSubgroup hG hT
  obtain ⟨U, hU, hUW⟩ := exists_open_ofPlace_inr_finite_mem v W hW
  refine ⟨x, hxT, hx0, U, hU, fun b hb => ?_⟩
  rw [ofPlace_inr_eq_ofFinite_finite v b]
  exact hx _ (hUW b hb)

end PlaceInclusion

section Setup

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]
  (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
  (w : Langlands.Global.FinitePlace E)

/-- The right action of `G'(E_w)` on `L²([G'])`, transported to `(E_w ⊗[E] A)ˣ` by the chart
`placeUnitChart w`. -/
def placeUnitRepresentation :
    Representation ℂ (FiniteCompletion E w ⊗[E] A)ˣ
      (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) :=
  (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG').comp
    ((AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
      (.inr w)).comp (placeUnitChart w).symm.toMonoidHom)

theorem placeUnitRepresentation_apply (u : (FiniteCompletion E w ⊗[E] A)ˣ) (x) :
    placeUnitRepresentation hG' w u x =
      RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
        (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
          (.inr w) ((placeUnitChart w).symm u)) x := rfl

theorem inner_placeUnitRepresentation (u : (FiniteCompletion E w ⊗[E] A)ˣ) (x y) :
    inner ℂ (placeUnitRepresentation hG' w u x) (placeUnitRepresentation hG' w u y) =
      inner ℂ x y := by
  rw [placeUnitRepresentation_apply, placeUnitRepresentation_apply]
  exact RestrictionSplitCentre.inner_canonicalL2RightAction hG' _ x y

/-- The chart `G'(E_w) ≃ (E_w ⊗[E] A)ˣ` is a homeomorphism for the module topology. -/
theorem placeUnitChart_homeomorph :
    letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
      moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
    Continuous (placeUnitChart (A := A) w) ∧ Continuous (placeUnitChart (A := A) w).symm := by
  let : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  have : IsModuleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) := ⟨rfl⟩
  let e := FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis E A)
    (R := FiniteCompletion E w)
  exact ⟨e.continuous_toFun, e.continuous_invFun⟩

end Setup

section Main

set_option maxHeartbeats 40000000 in
/-- **Conductor bounds and fixed vectors at a division place.** The conclusion of
`DivisionMemberGammaLevelStatement` holds at every finite place `w` at which `E_w ⊗[E] A` is a
division algebra. -/
theorem divisionMemberGammaLevel_of_division (E : Type) [Field E] [NumberField E] (r : ℕ)
    (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A]
    (hc : Algebra.IsCentral E A) (hr : Module.finrank E A = (r + 1) ^ 2)
    (hA : ∀ a : A, a ≠ 0 → IsUnit a)
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (w : Langlands.Global.FinitePlace E)
    (hdiv : ∀ a : FiniteCompletion E w ⊗[E] A, a ≠ 0 → IsUnit a)
    (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w)) :
    (∃ c : ℤ, ∀ (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) (gam : RatFunc ℂ),
        Langlands.Analysis.IsIrreducibleSubrepresentation
          (RestrictionSplitCentre.canonicalL2RightAction E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            centralSplitTorusCharacter hG') T →
        gam ≠ 0 → IsMemberGammaFactor hG' w ψ (r + 1) T gam →
        c ≤ orderAtZero gam) ∧
      ∀ N : ℤ, ∃ U : Subgroup (PlaceGroupPoints E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w)),
        IsOpen (U : Set (PlaceGroupPoints E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w))) ∧
        ∀ (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) (gam : RatFunc ℂ),
          Langlands.Analysis.IsIrreducibleSubrepresentation
            (RestrictionSplitCentre.canonicalL2RightAction E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
              centralSplitTorusCharacter hG') T →
          gam ≠ 0 → IsMemberGammaFactor hG' w ψ (r + 1) T gam → orderAtZero gam ≤ N →
          ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
            RestrictionSplitCentre.canonicalL2RightAction E
              (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
              centralSplitTorusCharacter hG'
              (AdelicGroupPoints.ofPlace E
                (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w) b) x = x := by
  classical
  -- the local field `F = E_w` and the division algebra `B = F ⊗[E] A`
  let : ValuativeRel (FiniteCompletion E w) := (CompletionPadic.topologicalData w).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E w) :=
    (CompletionPadic.topologicalData w).localField
  have : CharZero (FiniteCompletion E w) :=
    charZero_of_injective_algebraMap (algebraMap E (FiniteCompletion E w)).injective
  have hAnt : Nontrivial A := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have : Subsingleton A := subsingleton_of_zero_eq_one h
    have h0 : Module.finrank E A = 0 := Module.finrank_zero_of_subsingleton
    rw [hr] at h0
    simp at h0
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero
    (fun a => (em (a = 0)).elim Or.inr (fun h => Or.inl (hA a h)))
  have : Algebra.IsCentral E A := hc
  have : Algebra.IsCentral (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) :=
    CentralSimple.isCentral_baseChange E A (FiniteCompletion E w)
  have hrankB : Module.finrank (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) =
      (r + 1) ^ 2 := by
    rw [Module.finrank_baseChange, hr]
  have : Nontrivial (FiniteCompletion E w ⊗[E] A) := by
    apply Module.nontrivial_of_finrank_pos (R := FiniteCompletion E w)
    rw [hrankB]
    positivity
  let : DivisionRing (FiniteCompletion E w ⊗[E] A) := DivisionRing.ofIsUnitOrEqZero
    (fun a => (em (a = 0)).elim Or.inr (fun h => Or.inl (hdiv a h)))
  let : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  have : IsModuleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) := ⟨rfl⟩
  let : MeasurableSpace (FiniteCompletion E w ⊗[E] A) := borel _
  have : BorelSpace (FiniteCompletion E w ⊗[E] A) := ⟨rfl⟩
  have hdeg : CentralSimple.reducedDegree (FiniteCompletion E w)
      (FiniteCompletion E w ⊗[E] A) = r + 1 := by
    rw [CentralSimple.reducedDegree, hrankB, Nat.sqrt_eq']
  have hn2 : Module.finrank (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) =
      (CentralSimple.reducedDegree (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)) ^ 2 := by
    rw [hdeg, hrankB]
  -- the representation, the absolute value and the trivial lattice
  set π := placeUnitRepresentation hG' w with hπdef
  have hπ := inner_placeUnitRepresentation hG' w
  have hq := PadicField.TopologicalData.residueCardinality_gt_one (CompletionPadic.topologicalData w)
  have habs := isNormalizedAbs_topologicalData w
  obtain ⟨m₁, hm₁⟩ := exists_traceBicharacter_trivial (K := FiniteCompletion E w)
    (D := FiniteCompletion E w ⊗[E] A) ψ hn2
  obtain ⟨hch, hchs⟩ := placeUnitChart_homeomorph (A := A) w
  -- smooth vectors are the vectors fixed by a congruence subgroup
  have hS1 : ∀ z, IsPlaceSmooth hG' w z → ∃ k : ℕ,
      ∀ u ∈ unitLattice (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) k, π u z = z := by
    intro z hz
    obtain ⟨K, hK, hKz⟩ := hz
    have hopen : IsOpen ((placeUnitChart (A := A) w).symm ⁻¹' (K : Set _)) := hK.preimage hchs
    have hmem : (placeUnitChart (A := A) w).symm ⁻¹' (K : Set _) ∈
        𝓝 (1 : (FiniteCompletion E w ⊗[E] A)ˣ) :=
      hopen.mem_nhds (by simp [K.one_mem])
    obtain ⟨k, hk⟩ := exists_unitLattice_subset (K := FiniteCompletion E w) hmem
    exact ⟨k, fun u hu => hKz _ (hk hu)⟩
  have hS2 : ∀ z (k : ℕ),
      (∀ u ∈ unitLattice (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) k, π u z = z) →
      IsPlaceSmooth hG' w z := by
    intro z k hz
    refine ⟨(unitLattice (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) k).comap
      (placeUnitChart (A := A) w).toMonoidHom, (isOpen_unitLattice k).preimage hch,
      fun b hb => ?_⟩
    have h := hz (placeUnitChart (A := A) w b) hb
    rw [hπdef, placeUnitRepresentation_apply, MulEquiv.symm_apply_apply] at h
    exact h
  have hS3 : ∀ y z, placeCoefficient hG' w y z = unitCoefficient π y z := by
    intro y z
    funext x
    simp only [placeCoefficient, unitCoefficient, hπdef, placeUnitRepresentation_apply]
  have hS5 : ∀ T z, z ∈ T → IsPlaceSmooth hG' w z →
      unitCoefficient π z z ∈ memberCoefficients hG' w T :=
    fun T z hzT hz => ⟨z, hzT, z, hzT, hz, hz, (hS3 z z).symm⟩
  refine ⟨⟨1 - m₁, fun T gam hT hgam0 hmem => ?_⟩, fun N => ?_⟩
  · obtain ⟨z, hzT, hz0, hzs⟩ := exists_placeFixed_of_irreducible hG' w hT
    have hzs' : IsPlaceSmooth hG' w z := hzs
    obtain ⟨k, hk⟩ := hS1 z hzs'
    obtain ⟨meas, hmeasH, hgamma⟩ := hmem
    rw [← hdeg] at hgamma
    exact one_sub_le_orderAtZero π hq habs ψ hm₁ meas hz0 hk (hS5 T z hzT hzs') hgam0 hgamma
  · set ℓ : ℕ := (N + m₁).toNat with hℓ
    refine ⟨(unitLattice (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) ℓ).comap
      (placeUnitChart (A := A) w).toMonoidHom, (isOpen_unitLattice ℓ).preimage hch,
      fun T gam hT hgam0 hmem hN => ?_⟩
    by_contra hcon
    push Not at hcon
    have hno : ∀ x ∈ T,
        (∀ u ∈ unitLattice (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A) ℓ,
          π u x = x) → x = 0 := by
      intro x hxT hfix
      by_contra hx0
      obtain ⟨b, hb, hbx⟩ := hcon x hxT hx0
      apply hbx
      have h := hfix (placeUnitChart (A := A) w b) hb
      rw [hπdef, placeUnitRepresentation_apply, MulEquiv.symm_apply_apply] at h
      exact h
    obtain ⟨z, hzT, hz0, hzs⟩ := exists_placeFixed_of_irreducible hG' w hT
    have hzs' : IsPlaceSmooth hG' w z := hzs
    obtain ⟨k, hk⟩ := hS1 z hzs'
    obtain ⟨meas, hmeasH, hgamma⟩ := hmem
    rw [← hdeg] at hgamma
    have hTinv : ∀ g, ∀ x ∈ T, π g x ∈ T := fun g x hx => hT.2.2.1 _ x hx
    have h := le_orderAtZero_of_no_fixed π hq habs ψ hm₁ meas hπ hz0 hk (hS5 T z hzT hzs')
      hgam0 hgamma ℓ T hzT hTinv hno
    have hℓ' : (N + m₁ : ℤ) ≤ ℓ := Int.self_le_toNat _
    omega

end Main

end Langlands.Automorphic.DivisionHeckeClass
