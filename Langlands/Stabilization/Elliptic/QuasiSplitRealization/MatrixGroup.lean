import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Reductive.SplitLeviGluingGeneratedDensity
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Reductive.AlgebraicallyClosedPseudoReductive
import Langlands.GroupScheme.Reductive.UnipotentRadicalMaximal
import Langlands.GroupScheme.Unipotent.RationalPointsProof
import Langlands.GroupScheme.FlagCoreTorus
import Langlands.Endoscopy.Generic.Semisimple

/-! # The complex group scheme of a matrix L-group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

local notation "RC" => CommRingCat.of ℂ
local notation "pt" => Over.mk (𝟙 (Spec RC))

section Locations

variable {n : ℕ}

/-- The prime of the matrix coordinate algebra at an invertible complex matrix. -/
def location (g : ComplexGL n) : PrimeSpectrum (CoordinateRing (Fin n) ℂ) :=
  PrimeSpectrum.comap (classify (R := ℂ) g).toRingHom (IsLocalRing.closedPoint ℂ)

theorem location_mem_basicOpen (g : ComplexGL n) (a : CoordinateRing (Fin n) ℂ) :
    location g ∈ PrimeSpectrum.basicOpen a ↔ classify g a ≠ 0 := by
  simp [location, PrimeSpectrum.mem_basicOpen, IsLocalRing.closedPoint,
    IsLocalRing.maximalIdeal_eq_bot]

theorem continuous_location : Continuous (location (n := n)) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨a, rfl⟩
  have heq : location ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum _)) =
      {g : ComplexGL n | classify g a ≠ 0} := by
    ext g
    exact location_mem_basicOpen g a
  rw [heq]
  exact isOpen_ne_fun (continuous_classify (Fin n) RC (CommAlgCat.of RC RC) a) continuous_const

theorem rational_location (g : ComplexGL n) :
    ((rationalPointsEquiv n RC).symm g).left (IsLocalRing.closedPoint ℂ) = location g := by
  let x := (affinePointsEquiv (Fin n) RC (CommAlgCat.of RC RC)).symm g
  have hx : (rationalPointsEquiv n RC).symm g = FlagCore.baseAffineTestIso.hom ≫ x := by
    apply (rationalPointsEquiv n RC).injective
    rw [MulEquiv.apply_symm_apply]
    let i : MatrixRepresentation (groupScheme (Fin n) RC) (Fin n) := 𝟙 _
    have hi : i.hom.hom = 𝟙 _ := rfl
    have hm := FlagCore.rationalMatrix_baseAffineTestIso i x
    rw [MatrixRepresentation.affineMatrix_apply, hi, Category.comp_id,
      MatrixRepresentation.rationalMatrix_apply, hi, Category.comp_id] at hm
    exact (hm.trans (MulEquiv.apply_symm_apply _ _)).symm
  rw [hx]
  dsimp only [x]
  rw [affinePointsEquiv_symm_apply]
  rfl

/-- Taking the underlying scheme points of a matrix subgroup. -/
theorem image_location (H : Subgroup (ComplexGL n)) :
    rationalPointImage (groupScheme (Fin n) RC)
      (H.comap (rationalPointsEquiv n RC).toMonoidHom : Set _) = location '' (H : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨rationalPointsEquiv n RC x, hx, ?_⟩
    rw [← rational_location, MulEquiv.symm_apply_apply]
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨(rationalPointsEquiv n RC).symm g, ?_, rational_location g⟩
    change rationalPointsEquiv n RC ((rationalPointsEquiv n RC).symm g) ∈ H
    rwa [MulEquiv.apply_symm_apply]

theorem eval_zero_of_mem_closure {H : Subgroup (ComplexGL n)} {g : ComplexGL n}
    (hg : location g ∈ closure (location '' (H : Set _)))
    (p : MvPolynomial (Fin n × Fin n) ℂ)
    (hp : ∀ y ∈ H, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) :
    MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p = 0 := by
  let a := MvPolynomial.aeval (fun ij : Fin n × Fin n => quotient (Fin n) ℂ
    (MvPolynomial.X (Coordinate.entry ij.1 ij.2))) p
  have ha (y : ComplexGL n) : classify y a =
      MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p := by
    dsimp only [a]
    rw [MvPolynomial.comp_aeval_apply]
    simp only [classify_entry, MvPolynomial.aeval_eq_eval]
  have hs : location (n := n) '' (H : Set _) ⊆ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (CoordinateRing (Fin n) ℂ)))ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ h
    exact ((location_mem_basicOpen _ _).mp h) ((ha y).trans (hp y hy))
  rw [← ha]
  exact not_ne_iff.mp fun h => closure_minimal hs (PrimeSpectrum.basicOpen a).isOpen.isClosed_compl
    hg ((location_mem_basicOpen _ _).mpr h)

end Locations

section Realization

variable {W : Type*} [Group W] (L : MatrixLGroup W)

/-- The Zariski closure of the kernel in the general linear group scheme. -/
def envelope : LeviGluing.RationalClosureEnvelope (groupScheme (Fin L.n) RC)
    (L.dual.comap (rationalPointsEquiv L.n RC).toMonoidHom) := by
  have : Smooth (groupScheme (Fin L.n) RC).X.hom := smoothStatement _ _
  exact LeviGluing.rationalClosureEnvelope _ _

theorem envelope_range : Set.range (envelope L).inclusion.hom.hom.left =
    closure (location '' (L.dual : Set _)) :=
  (envelope L).range_eq.trans (congrArg closure (image_location _))

theorem envelope_connected : ConnectedSpace (envelope L).group.X.left := by
  have : IsClosedImmersion (envelope L).inclusion.hom.hom.left := (envelope L).closed
  apply (envelope L).inclusion.hom.hom.left.isClosedEmbedding.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
  rw [← isConnected_iff_connectedSpace, envelope_range]
  have h : _root_.IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  exact (h.image location continuous_location.continuousOn).closure

/-- Algebraicity excludes any additional complex points of the envelope. -/
theorem envelope_matrices (ha : L.Algebraic) :
    (MatrixRepresentation.rationalMatrix (n := Fin L.n) (envelope L).inclusion).range = L.dual := by
  let ρ : MatrixRepresentation (envelope L).group (Fin L.n) := (envelope L).inclusion
  have he (x : pt ⟶ (envelope L).group.X) : ρ.rationalMatrix x =
      rationalPointsEquiv L.n RC (x ≫ ρ.hom.hom) := Units.ext rfl
  change ρ.rationalMatrix.range = _
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply ha
    apply eval_zero_of_mem_closure (H := L.dual)
    rw [he, ← rational_location, MulEquiv.symm_apply_apply, ← envelope_range]
    exact ⟨x.left (IsLocalRing.closedPoint ℂ), rfl⟩
  · intro g hg
    let x := (rationalPointsEquiv L.n RC).symm g
    have : IsReduced (pt).left := inferInstanceAs (IsReduced (Spec RC))
    have hx : Set.range x.left ⊆ Set.range (envelope L).inclusion.hom.hom.left := by
      rw [envelope_range]
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      rw [hz]
      exact subset_closure ⟨g, hg, (rational_location g).symm⟩
    obtain ⟨y, hy⟩ := LeviGluing.factorsThrough_of_range_subset (envelope L).closed x hx
    refine ⟨y, ?_⟩
    rw [he]
    exact (congrArg (rationalPointsEquiv L.n RC) hy).trans (MulEquiv.apply_symm_apply _ _)

/-- Over the complex numbers the condition on normal subgroups of matrices
annihilates the scheme-theoretic unipotent radical. -/
theorem radical_of_matrices {G : GroupScheme (Spec RC)} [IsAffineHom G.X.hom]
    (ρ : MatrixRepresentation G (Fin L.n)) (hρ : IsClosedSubgroup ρ)
    (hr : ρ.rationalMatrix.range = L.dual)
    (hu : ∀ N : Subgroup L.dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    HasTrivialUnipotentRadical G := by
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  let q := ρ.rationalMatrix.codRestrict L.dual fun x => hr ▸ (show ρ.rationalMatrix x ∈
    ρ.rationalMatrix.range from ⟨x, rfl⟩)
  have hq : Function.Surjective q := by
    intro y
    have hy : y.val ∈ ρ.rationalMatrix.range := (le_of_eq hr.symm) y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  intro U j hj hs _ hU hn
  let : Smooth U.X.hom := hs
  let : IsAffineHom U.X.hom := hj.isAffineHom
  let : IsReduced U.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ U.X.hom
  let N := (SubgroupFunctor.range j).carrier pt
  have hN : N.Normal := ⟨fun x hx g => hn _ g x trivial hx⟩
  have ht : N.map q = ⊥ := by
    apply hu _ (hN.map q hq)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have h := (perfectFieldUnipotentRationalPoints ℂ U).1 hU _ (ρ.restrict j) y
    rw [MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  refine le_antisymm ?_ (fun T => show (⊥ : Subgroup (T ⟶ G.X)) ≤ _ from bot_le)
  let i : Grp.trivial (Over (Spec RC)) ⟶ G := 0
  rw [← UnipotentRadicalExistence.range_trivial_eq_bot G i]
  apply SubgroupFunctor.range_le_of_algClosed_points
    (UnipotentRadicalExistence.trivial_isCandidate G).isClosedSubgroup
  intro x hx
  have hx' : q x ∈ N.map q := ⟨x, hx, rfl⟩
  rw [ht, Subgroup.mem_bot] at hx'
  have hxe : x = 1 := ρ.rationalMatrix_injective <| by
    rw [map_one]
    exact congrArg Subtype.val hx'
  rw [hxe]
  exact Subgroup.one_mem _

/-- Realize the kernel as the complex points of a connected reductive group
with a closed embedding in the prescribed matrix representation. -/
theorem exists_matrixGroup (ha : L.Algebraic)
    (hu : ∀ N : Subgroup L.dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    ∃ (G : GroupScheme (Spec RC)) (ρ : MatrixRepresentation G (Fin L.n)),
      IsConnectedReductive G ∧ IsClosedSubgroup ρ ∧ ρ.rationalMatrix.range = L.dual := by
  let ρ : MatrixRepresentation (envelope L).group (Fin L.n) := (envelope L).inclusion
  have : IsAffineHom (envelope L).group.X.hom := (envelope L).closed.isAffineHom
  refine ⟨_, ρ, IsPseudoReductive.isConnectedReductive_of_isAlgClosed ?_,
    (envelope L).closed, envelope_matrices L ha⟩
  exact ⟨(envelope L).smooth, inferInstance, envelope_connected L,
    radical_of_matrices L ρ (envelope L).closed (envelope_matrices L ha) hu⟩

end Realization

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
