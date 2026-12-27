import Langlands.Endoscopy.Rigid.Global.ReductiveCoefficients
import Langlands.Endoscopy.Rigid.Global.DivisorNorm
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof
import Langlands.GroupScheme.CentralIsogeny.PowerLift
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralIsogeny

/-! # Norm kernels for reductive pairs at finite levels -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [CharZero F] {X : ReductiveObject F}
  (hX : X.IsValid (AlgebraicClosure F))

local notation "K" => AlgebraicClosure F

theorem reductive_inner_injective : Function.Injective
    (fundamentalGroupMap F K _ _ hX.reductive hX.reductive_bar X.q) :=
  fundamentalGroupMap_injective_of_isCentralIsogeny F K _ _ _ _ _ hX.isCentralIsogeny_of_isAlgClosed

/-- A single nonzero integer takes the whole target fundamental group
into the image of the source. Lift a multiple of a maximal torus through
the central isogeny, then pass to cocharacters modulo the coroots. -/
theorem reductive_common_multiple : ∃ m : ℤ, m ≠ 0 ∧
    ∀ y, m • y ∈ (reductiveCoefficients hX).inner := by
  let a := chosenChoice F X.Gbar hX.reductive_bar
  have hq := hX.isCentralIsogeny_of_isAlgClosed
  obtain ⟨n, hn, hexp⟩ := hq.exists_pow_eq_one_kernel
  obtain ⟨f, hf⟩ := hq.exists_comp_eq_multiplication_comp a.inclusion hexp
  let m : ℤ := ↑(2 * n : ℕ)
  have he : multiplication a.torus.toGrp m = CommGroupScheme.groupHom (m • 𝟙 a.torus) := by
    apply Grp.hom_ext
    rw [multiplication_hom, ← Category.id_comp (CommGroupScheme.groupHom (m • 𝟙 a.torus)).hom.hom,
      comp_groupHom_zsmul]
    rfl
  refine ⟨m, by unfold m; positivity, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := LocalDuality.torusFundamentalMap_surjective F K a.torus a.isMaximal.1 _
    hX.reductive_bar a.inclusion LocalDuality.torusFundamental a.isMaximal y
  refine ⟨LocalDuality.torusFundamentalMap F K _ a.isMaximal.1 _ hX.reductive f x, ?_⟩
  change ReductiveLattice.fundamentalMap hX.reductive hX.reductive_bar X.q
    (LocalDuality.torusFundamentalMap F K _ a.isMaximal.1 _ hX.reductive f x) = _
  rw [ReductiveLattice.fromTorusLattice_comp, hf, he,
    ← ReductiveLattice.fromTorusLattice_comp a.isMaximal.1
      a.isMaximal.1.isConnectedReductive_of_fieldSplitting hX.reductive_bar,
    ReductiveLattice.fromTorusLattice_torus]
  change LocalDuality.torusFundamentalMap F K _ a.isMaximal.1 _ hX.reductive_bar a.inclusion
    (latticeMap ((↑(2 * n : ℕ) : ℤ) • 𝟙 a.torus) x) = _
  rw [latticeMap_mul, map_zsmul]

section Norm

variable {k : Type u} [Field k] [NumberField k] {Y : Type t} [AddCommGroup Y]
  (ιF : PlaceEmbeddings k (AlgebraicClosure k)) {i : Index k}
  {C : CocharacterData Gal(AlgebraicClosure k/k) Y} (hs : i.Splits C)

namespace Index

/-- The norm of a degree-zero class is well defined because every
augmentation relation has norm zero. -/
def classNorm : ↥(C.plus (i.placeSystem ιF).chosen) →ₗ[ℤ] (i.PlacesAbove ιF →₀ Y) :=
  ((C.relations _).liftQ (divisorNorm ιF i C) (hs.relations_le_ker_norm ιF)).comp
    (C.plus (i.placeSystem ιF).chosen).subtype

theorem classNorm_apply (f : i.PlacesAbove ιF →₀ Y) (hf : f ∈ C.numerator (i.placeSystem ιF).chosen) :
    classNorm ιF hs (C.divisorClass (i.placeSystem ιF).chosen f hf) = divisorNorm ιF i C f := rfl

theorem ker_classNorm_le_torsion (hm : ∀ y : Y, ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ C.inner) :
    LinearMap.ker (classNorm ιF hs) ≤ Submodule.torsion ℤ (C.plus (i.placeSystem ιF).chosen) := by
  intro x hx
  obtain ⟨f, hf, he⟩ := x.property
  have h : C.divisorClass (i.placeSystem ιF).chosen f hf = x := Subtype.ext he
  rw [← h] at hx ⊢
  exact torsion_of_norm_zero f hf hm (LinearMap.mem_ker.mp hx)

/-- At torsion-free coefficients one has the reverse inclusion. -/
theorem torsion_le_ker_classNorm [Module.IsTorsionFree ℤ Y] :
    Submodule.torsion ℤ (C.plus (i.placeSystem ιF).chosen) ≤ LinearMap.ker (classNorm ιF hs) := by
  intro x hx
  obtain ⟨f, hf, he⟩ := x.property
  have h : C.divisorClass (i.placeSystem ιF).chosen f hf = x := Subtype.ext he
  rw [← h] at hx ⊢
  exact LinearMap.mem_ker.mpr (hs.norm_zero_of_torsion f hf hx)

/-- The torsion part of the degree-zero quotient contains the reductive
norm kernel even in the presence of torsion in the fundamental group. -/
theorem reductive_ker_le_torsion {R : ReductiveObject k} (h : R.IsValid (AlgebraicClosure k))
    (hs : i.Splits (reductiveCoefficients h)) :
    LinearMap.ker (classNorm ιF hs) ≤
      Submodule.torsion ℤ ((reductiveCoefficients h).plus (i.placeSystem ιF).chosen) := by
  obtain ⟨m, hm, hy⟩ := reductive_common_multiple h
  exact ker_classNorm_le_torsion ιF hs fun y => ⟨m, hm, hy y⟩

end Index

end Norm

end Langlands.Endoscopy.Rigid.Global
