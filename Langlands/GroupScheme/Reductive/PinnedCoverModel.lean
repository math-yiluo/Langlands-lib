import Langlands.GroupScheme.Reductive.PinnedSimplyConnectedCover
import Langlands.LinearAlgebra.SimplyConnectedRootDatumBase

/-! # The simply connected cover model of a pinned affine model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

open Langlands.LinearAlgebra

namespace AffinePinnedModel

open PinnedSimplyConnectedCover

variable (M : AffinePinnedModel.{u})

instance isReduced_rootDatum (M : AffinePinnedModel.{u}) : M.rootDatum.IsReduced :=
  M.fibrewiseRootDatum.isReduced

/-- Integral Chevalley data over `ℤ` whose root datum is equivalent to the simply connected
root datum of the model, with the same root index. -/
structure IntegralCoverData where
  /-- The integral Chevalley group. -/
  group : GroupScheme (Spec (CommRingCat.of (ULift.{u} ℤ)))
  reductive : IsReductive group
  /-- The coordinates of its split torus. -/
  coordinates : Type u
  [fintypeCoordinates : Fintype coordinates]
  /-- The split torus. -/
  inclusion : splitTorus (Spec (CommRingCat.of (ULift.{u} ℤ))) coordinates ⟶ group
  /-- The coordinate root datum. -/
  rootDatum : RootDatum M.rootIndex (coordinates → ℤ) (coordinates → ℤ)
  closed : IsClosedSubgroup inclusion
  /-- The identification with the simply connected root datum of the model. -/
  equiv : RootPairing.Equiv (SimplyConnectedRootDatum.rootDatum M.rootDatum) rootDatum
  field : ∀ (k : Type u) [Field k] [Algebra (ULift.{u} ℤ) k],
    IsMaximalTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) coordinates)
      (splitTorus.baseChangeHom (K := k) group coordinates inclusion)
  fibrewiseRootDatum : letI := reductive.isAffineHom
    IsFibrewiseRootDatumOf coordinates group inclusion rootDatum

attribute [instance] IntegralCoverData.fintypeCoordinates

theorem nonempty_integralCoverData : Nonempty M.IntegralCoverData := by
  have : M.rootDatum.IsReduced := M.fibrewiseRootDatum.isReduced
  obtain ⟨G₀, hG₀, I₀, _, i₀, Q, hi₀, ⟨e⟩, hfield₀, hQ₀⟩ :=
    chevalleyIntegralExistence M.rootIndex (Module.Dual ℤ (M.rootDatum.corootSpan ℤ))
      (M.rootDatum.corootSpan ℤ) (SimplyConnectedRootDatum.rootDatum M.rootDatum) inferInstance
  exact ⟨⟨G₀, hG₀, I₀, i₀, Q, hi₀, e, hfield₀, hQ₀⟩⟩

/-- A chosen integral Chevalley group with the simply connected root datum of the model. -/
def integralCoverData : M.IntegralCoverData :=
  Classical.choice M.nonempty_integralCoverData

namespace IntegralCoverData

variable {M} (D : M.IntegralCoverData)

instance : IsAffineHom D.group.X.hom := D.reductive.isAffineHom

theorem maximal : IsFibrewiseMaximalTorus
    (T := splitTorus.commGroupScheme (Spec (CommRingCat.of (ULift.{u} ℤ))) D.coordinates)
    D.inclusion :=
  isFibrewiseMaximalTorus_of_field D.coordinates D.group D.inclusion D.field

/-- The base of the integral root datum: the transport of the base of the model when the
coroots of the model have finite index, and some base otherwise. -/
def basis : D.rootDatum.Base := by
  classical
  exact if h : ∃ b : D.rootDatum.Base,
      b.support = M.basis.support.image D.equiv.indexEquiv then h.choose
    else
      haveI : D.rootDatum.IsReduced := D.fibrewiseRootDatum.isReduced
      RootDatumBase.base D.rootDatum

/-- When the coroots of the model have finite index, the simple roots of the integral root
datum are the transports of the simple roots of the model. -/
theorem basis_support [DecidableEq M.rootIndex]
    (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    D.basis.support = M.basis.support.image D.equiv.indexEquiv := by
  classical
  have h : ∃ b : D.rootDatum.Base,
      b.support = M.basis.support.image D.equiv.indexEquiv := by
    refine ⟨(SimplyConnectedRootDatum.base M.rootDatum M.basis hfin).map D.equiv, ?_⟩
    rw [RootPairing.Base.support_map_eq]
    rfl
  unfold basis
  split_ifs with h'
  · convert h'.choose_spec
  · exact absurd (by convert h) h'

/-- The integral pinned model of the chosen Chevalley data. -/
def model : AffinePinnedModel.{u} :=
  haveI : D.rootDatum.IsReduced := D.fibrewiseRootDatum.isReduced
  have hl := fun a => pidRootWeightSpace_nonempty_linearEquiv D.group D.reductive D.coordinates
    D.inclusion D.maximal D.rootDatum D.fibrewiseRootDatum a
  { ring := ULift.{u} ℤ
    group := D.group
    reductive := D.reductive
    coordinates := D.coordinates
    inclusion := D.inclusion
    closed := D.closed
    maximal := D.maximal
    rootIndex := M.rootIndex
    rootDatum := D.rootDatum
    fibrewiseRootDatum := D.fibrewiseRootDatum
    rootLines := hl
    basis := D.basis
    pinning := fun a => (Classical.choice (hl a)).symm }

end IntegralCoverData

/-- The structure map from the integers, as an algebra over `ULift ℤ`. -/
abbrev uliftIntAlgebra (R : Type u) [CommRing R] : Algebra (ULift.{u} ℤ) R :=
  ((Int.castRingHom R).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).toAlgebra

/-- **The simply connected cover model** of a pinned affine model: the scalar extension to the
coefficient ring of the model of an integral Chevalley group whose root datum is the simply
connected root datum of the model. -/
def scCover : AffinePinnedModel.{u} :=
  @scalarExtension M.integralCoverData.model M.ring _ (uliftIntAlgebra M.ring)

@[simp] theorem scCover_ring : M.scCover.ring = M.ring := rfl

@[simp] theorem scCover_rootIndex : M.scCover.rootIndex = M.rootIndex := rfl

theorem scCover_rootDatum : M.scCover.rootDatum = M.integralCoverData.rootDatum := rfl

/-- The identification of the root datum of the cover model with the simply connected root
datum of the model. -/
def scCoverEquiv :
    RootPairing.Equiv (SimplyConnectedRootDatum.rootDatum M.rootDatum) M.scCover.rootDatum :=
  M.integralCoverData.equiv

/-- The simple roots of the cover model are the transports of those of the model. -/
theorem scCover_basis_support [DecidableEq M.rootIndex]
    (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    M.scCover.basis.support = M.basis.support.image M.scCoverEquiv.indexEquiv :=
  M.integralCoverData.basis_support hfin

/-- The cover model has simply connected geometric fibres. -/
theorem scCover_isFibrewiseSimplyConnected : IsFibrewiseSimplyConnected M.scCover.group := by
  have hQtop : M.scCover.rootDatum.corootSpan ℤ = ⊤ :=
    SimplyConnectedRootDatum.corootSpan_eq_top_of_equiv M.scCoverEquiv
      (SimplyConnectedRootDatum.corootSpan_rootDatum M.rootDatum)
  exact M.scCover.isFibrewiseSimplyConnected_of_corootSpan_eq_top hQtop

/-- The pullback of characters along the torus map of the cover: restriction of a character
to the coroot lattice, transported to the coordinate lattice of the cover. -/
def scCoverWeightMap : (M.coordinates → ℤ) →ₗ[ℤ] (M.scCover.coordinates → ℤ) :=
  M.scCoverEquiv.weightMap ∘ₗ SimplyConnectedRootDatum.weightMap M.rootDatum

/-- The root-datum isogeny from the model to its cover, when the coroots have finite index. -/
def scCoverRootDatumIsogeny (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    RootDatumIsogeny 1 M.rootDatum M.scCover.rootDatum :=
  RootDatumIsogeny.ofHom (Or.inl rfl)
    (M.scCoverEquiv.toHom.comp (SimplyConnectedRootDatum.toRootDatum M.rootDatum))
    (M.scCoverEquiv.bijective_weightMap.injective.comp
      (SimplyConnectedRootDatum.injective_toRootDatum_weightMap M.rootDatum hfin))
    ((SimplyConnectedRootDatum.injective_toRootDatum_coweightMap M.rootDatum).comp
      M.scCoverEquiv.bijective_coweightMap.injective)

theorem scCoverRootDatumIsogeny_weightMap
    (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    (M.scCoverRootDatumIsogeny hfin).weightMap = M.scCoverWeightMap := rfl

theorem scCoverRootDatumIsogeny_isCentral
    (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    (M.scCoverRootDatumIsogeny hfin).IsCentral :=
  RootDatumIsogeny.ofHom_isCentral _ _ _ _

/-- The split isogeny theorem supplies a homomorphism from the cover model to the model
realizing the central root-datum isogeny. -/
theorem exists_scCoverHom (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    ∃ (φ : M.scCover.group ⟶ M.group)
      (τ : splitTorus M.base M.scCover.coordinates ⟶ splitTorus M.base M.coordinates),
      IsIsogeny φ ∧ M.scCover.inclusion ≫ φ = τ ≫ M.inclusion ∧
      ∀ (U : Over M.base) (x : U ⟶ (splitTorus M.base M.scCover.coordinates).X)
        (m : M.coordinates → ℤ),
        ∏ j, splitTorus.pointsEquiv M.coordinates U (x ≫ τ.hom.hom) j ^ m j =
          ∏ j, splitTorus.pointsEquiv M.scCover.coordinates U x j ^ M.scCoverWeightMap m j := by
  have : M.rootDatum.IsReduced := M.fibrewiseRootDatum.isReduced
  have : M.scCover.rootDatum.IsReduced := M.scCover.fibrewiseRootDatum.isReduced
  have hfc := M.scCoverRootDatumIsogeny_isCentral hfin
  obtain ⟨φ, τ, hisog, hsq, hτ⟩ := affineSplitIsogenyTheorem M.ring M.scCover.group M.group
    M.scCover.reductive M.reductive M.scCover.coordinates M.coordinates M.scCover.inclusion
    M.inclusion M.rootIndex M.rootIndex M.scCover.rootDatum M.rootDatum M.scCover.closed
    M.scCover.maximal M.scCover.fibrewiseRootDatum M.scCover.rootLines M.closed M.maximal
    M.fibrewiseRootDatum M.rootLines 1 (M.scCoverRootDatumIsogeny hfin)
    (fun j h => (h (hfc j)).elim)
  exact ⟨φ, τ, hisog, hsq, hτ⟩

open Classical in
/-- **The covering homomorphism** of the simply connected cover model. It is the isogeny of
`exists_scCoverHom` when the coroots of the model have finite index (in particular when some
geometric fibre is semisimple), and the trivial homomorphism otherwise. -/
def scCoverHom : M.scCover.group ⟶ M.group :=
  if h : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ) then
    (M.exists_scCoverHom h).choose
  else 0

/-- The torus map of the covering homomorphism. -/
def scCoverTorus (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    splitTorus M.base M.scCover.coordinates ⟶ splitTorus M.base M.coordinates :=
  (M.exists_scCoverHom hfin).choose_spec.choose

theorem scCoverHom_eq (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    M.scCoverHom = (M.exists_scCoverHom hfin).choose := by
  classical
  unfold scCoverHom
  simp only [hfin, ↓reduceDIte]

theorem scCoverHom_isIsogeny (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    IsIsogeny M.scCoverHom := by
  rw [M.scCoverHom_eq hfin]
  exact (M.exists_scCoverHom hfin).choose_spec.choose_spec.1

theorem scCoverHom_torus (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)) :
    M.scCover.inclusion ≫ M.scCoverHom = M.scCoverTorus hfin ≫ M.inclusion := by
  rw [M.scCoverHom_eq hfin]
  exact (M.exists_scCoverHom hfin).choose_spec.choose_spec.2.1

theorem scCoverTorus_characters
    (hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ))
    (U : Over M.base) (x : U ⟶ (splitTorus M.base M.scCover.coordinates).X)
    (m : M.coordinates → ℤ) :
    ∏ j, splitTorus.pointsEquiv M.coordinates U (x ≫ (M.scCoverTorus hfin).hom.hom) j ^ m j =
      ∏ j, splitTorus.pointsEquiv M.scCover.coordinates U x j ^ M.scCoverWeightMap m j :=
  (M.exists_scCoverHom hfin).choose_spec.choose_spec.2.2 U x m

/-- Semisimplicity of one geometric fibre gives finite index of the coroots. -/
theorem finite_corootSpan_quotient (hss : ∀ s, IsSemisimple (geometricFiber M.group s))
    (s : M.base) : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ) :=
  M.finite_corootSpan_quotient_of_isSemisimple s (hss s)

/-- **The covering homomorphism is a central isogeny** when every geometric fibre of the
model is semisimple. -/
theorem scCoverHom_isCentralIsogeny (hss : ∀ s, IsSemisimple (geometricFiber M.group s)) :
    IsCentralIsogeny M.scCoverHom := by
  classical
  by_cases hfin : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ)
  · have : M.rootDatum.IsReduced := M.fibrewiseRootDatum.isReduced
    have : M.scCover.rootDatum.IsReduced := M.scCover.fibrewiseRootDatum.isReduced
    have hisog := M.scCoverHom_isIsogeny hfin
    have : IsFinite M.scCoverHom.hom.hom.left := hisog.1
    have hlqf : LocallyQuasiFinite M.scCoverHom.hom.hom.left := by
      set_option synthInstance.maxHeartbeats 400000 in infer_instance
    have hsurj : Surjective M.scCoverHom.hom.hom.left := hisog.2.2
    refine (reductiveFibrewiseCentralIsogeny M.base M.scCover.group M.group M.scCover.reductive
      M.reductive M.scCoverHom hsurj).mpr fun t => ?_
    let k := M.base.residueField t
    let : Algebra M.ring k := (Spec.preimage (M.base.fromSpecResidueField t)).hom.toAlgebra
    have hb : algebraBaseMap M.ring k = M.base.fromSpecResidueField t := Spec.map_preimage _
    let : Algebra M.scCover.ring k := (inferInstance : Algebra M.ring k)
    have hk := isCentralIsogeny_baseChange_of_field M.scCover.reductive M.reductive
      M.scCover.maximal M.scCover.fibrewiseRootDatum M.maximal M.fibrewiseRootDatum hlqf hsurj
      (M.scCoverHom_torus hfin) (M.scCoverRootDatumIsogeny hfin)
      (M.scCoverRootDatumIsogeny_isCentral hfin) (M.scCoverTorus_characters hfin) k
    change IsCentralIsogeny ((baseChange (algebraBaseMap M.ring k)).map M.scCoverHom) at hk
    rw [hb] at hk
    exact ⟨hk.kernel_isFinite, hk.isCentral_kernelι⟩
  · have hempty : IsEmpty M.base :=
      ⟨fun s => hfin (M.finite_corootSpan_quotient hss s)⟩
    have hsurj : Surjective M.scCoverHom.hom.hom.left := by
      refine ⟨fun y => ?_⟩
      exact (hempty.false ((M.group.X.hom : M.group.X.left ⟶ M.base) y)).elim
    exact (reductiveFibrewiseCentralIsogeny M.base M.scCover.group M.group M.scCover.reductive
      M.reductive M.scCoverHom hsurj).mpr fun t => (hempty.false t).elim

end AffinePinnedModel

end Langlands.GroupScheme
