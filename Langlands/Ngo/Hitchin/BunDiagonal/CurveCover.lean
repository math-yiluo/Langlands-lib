import Langlands.AlgebraicGeometry.ConnectedLocallyNoetherianDomainStalksIntegralProof
import Langlands.AlgebraicGeometry.GlobalSectionsFiniteFamilyBasis
import Langlands.AlgebraicGeometry.Modules.FieldGlobalFunctionsAlgebra
import Langlands.AlgebraicGeometry.LangWeil.CurvePlaneZeroDimensional
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import Mathlib.RingTheory.Jacobson.Artinian

/-! # Integral charts and finite principal parts on a smooth proper curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry Scheme.TwoAffineOpenCover

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

/-- Coordinates over the field, retaining the structure map in the notation. -/
abbrev Coord (U : X.left.Opens) := Γ(X.left, U)

scoped instance coordAlgebra (U : X.left.Opens) : Algebra k (Coord X U) :=
  algebraOfHom X.hom U

abbrev restr {U V : X.left.Opens} (h : V ≤ U) : Coord X U →ₐ[k] Coord X V :=
  restrictAlgHom X.hom h

lemma restr_trans {U V W : X.left.Opens} (h : V ≤ U) (g : W ≤ V) (x : Coord X U) :
    restr X g (restr X h x) = restr X (g.trans h) x := by
  change (X.left.presheaf.map (homOfLE h).op ≫ X.left.presheaf.map (homOfLE g).op) x =
    X.left.presheaf.map (homOfLE (g.trans h)).op x
  rw [← Functor.map_comp]
  rfl

lemma restr_self {U : X.left.Opens} (x : Coord X U) : restr X le_rfl x = x := by
  change X.left.presheaf.map (𝟙 (op U)) x = x
  rw [X.left.presheaf.map_id]; rfl

/-- A cover with nonempty irreducible affine charts. Different charts can be disjoint. -/
structure Charts where
  I : Type u
  [finite : Finite I]
  U : I → X.left.Opens
  affine : ∀ i, IsAffineOpen (U i)
  irred : ∀ i, IsIrreducible (U i : Set X.left)
  cover : ∀ x : X.left, ∃ i, x ∈ U i

attribute [instance] Charts.finite

lemma reduced [SmoothOfRelativeDimension 1 X.hom] : IsReduced X.left := by
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field X.hom)
  exact isReduced_of_isReduced_stalk _

lemma charts_nonempty [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] :
    Nonempty (Charts X) := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field X.hom)
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have ht (x : X.left) : ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
      IsIrreducible (U : Set X.left) := by
    obtain ⟨V, hx, hv⟩ := exists_irreducible_open X.left x inferInstance inferInstance
    obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨U, hu, hx, ⟨x, hx⟩, hv.2.open_subset U.isOpen h⟩
  choose U hu hx hi using ht
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨⟨t, fun i => U i, fun i => hu i, fun i => hi i, fun x => ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

variable {X} {U V W : X.left.Opens}

lemma inter_nonempty (h : IsPreirreducible (U : Set X.left)) (hv : V ≤ U) (hw : W ≤ U)
    (v : (V : Set X.left).Nonempty) (w : (W : Set X.left).Nonempty) :
    (↑(V ⊓ W) : Set X.left).Nonempty := by
  obtain ⟨x, hx⟩ := v
  obtain ⟨y, hy⟩ := w
  obtain ⟨z, _, hz⟩ := h V W V.isOpen W.isOpen ⟨x, hv hx, hx⟩ ⟨y, hw hy, hy⟩
  exact ⟨z, hz⟩

variable (X)

lemma coord_domain [IsReduced X.left] {U : X.left.Opens} (hu : IsIrreducible (U : Set X.left)) :
    IsDomain (Coord X U) := by
  have : Nonempty U := Set.nonempty_coe_sort.mpr hu.1
  have : Nontrivial (Coord X U) := inferInstanceAs (Nontrivial Γ(X.left, U))
  have : NoZeroDivisors (Coord X U) := by
    refine ⟨fun {a b} e => ?_⟩
    rw [← basicOpen_eq_bot_iff, Scheme.basicOpen_mul] at e
    by_contra! h
    have v := inter_nonempty (X := X) hu.2 (X.left.basicOpen_le a) (X.left.basicOpen_le b)
      (by rw [← Opens.ne_bot_iff_nonempty, Ne, basicOpen_eq_bot_iff]; exact h.1)
      (by rw [← Opens.ne_bot_iff_nonempty, Ne, basicOpen_eq_bot_iff]; exact h.2)
    rw [e] at v
    exact v.ne_empty rfl
  exact NoZeroDivisors.to_isDomain _

lemma restr_injective [IsReduced X.left] {U V : X.left.Opens} (h : V ≤ U)
    (hu : IsPreirreducible (U : Set X.left)) (hv : (V : Set X.left).Nonempty) :
    Function.Injective (restr X h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change X.left.presheaf.map (homOfLE h).op x = 0 at hx
  rw [← basicOpen_eq_bot_iff, Scheme.basicOpen_res] at hx
  by_contra hn
  have v := inter_nonempty (X := X) hu h (X.left.basicOpen_le x) hv
    (by rw [← Opens.ne_bot_iff_nonempty, Ne, basicOpen_eq_bot_iff]; exact hn)
  rw [hx] at v
  exact v.ne_empty rfl

lemma finite_global [IsProper X.hom] : Module.Finite k (Coord X ⊤) := by
  have e : coordAlgebra X ⊤ = Modules.GlobalFunctionsAlgebra.algebra X.hom := by
    unfold coordAlgebra algebraOfHom
    rw [appLE_top_top]
    rfl
  unfold Coord
  rw [e]
  exact Modules.FieldGlobalFunctions.finite_algebra X.hom

lemma finite_principal [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {U : X.left.Opens} (hu : IsAffineOpen U) (hi : IsIrreducible (U : Set X.left))
    (d : Coord X U) (hd : d ≠ 0) : Module.Finite k (Coord X U ⧸ Ideal.span {d}) := by
  have := reduced X
  have := coord_domain X hi
  have : Nonempty X.left := ⟨hi.1.some⟩
  have : Algebra.FiniteType k (Coord X U) := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U le_top).hom.FiniteType
    exact RingHom.FiniteType.comp (X.hom.finiteType_appLE (isAffineOpen_top _) hu (by simp))
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have : Ring.KrullDimLE 1 (Coord X U) := by
    rw [Ring.krullDimLE_iff, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hu.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 X.hom).le
  have : (nilradical (Coord X U)).IsPrime := by
    rw [nilradical_eq_zero]
    change (⊥ : Ideal (Coord X U)).IsPrime
    infer_instance
  exact (Module.finite_iff_krullDimLE_zero k _).mpr
    (LangWeil.CurvePlane.krullDimLE_zero_quotient_span_singleton (by simpa using hd))

end Langlands.Ngo.Hitchin.BunDiagonal
