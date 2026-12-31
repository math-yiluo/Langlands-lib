import Langlands.Ngo.Hitchin.BunDiagonal.ProductChart
import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantSheaf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Reading sections in affine coordinates -/

noncomputable section
universe u
open TensorProduct CategoryTheory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

namespace Langlands.Ngo.Hitchin.BunDiagonal.Grid

variable {k R C D : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
  [CommRing D] [Algebra k D] {X : Over (Spec (.of k))}
  (G : Grid X R) (Y : Over G.Z) [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom]
  {U V : X.left.Opens}

abbrev toX := Y.hom ≫ G.g

/-- The ring of the preimage of the chart in the target of sections. -/
def chart (hu : IsAffineOpen U) : ChartRing k R where
  A := Coord X U
  B := SectionsOver (G.toX Y) U
  r := (Y.hom.app (G.g ⁻¹ᵁ U)).hom.comp (G.equiv hu).toRingHom
  fp := by
    have h := Y.hom.finitePresentation_appLE (hu.preimage G.g)
      ((hu.preimage G.g).preimage Y.hom) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h.comp (.of_bijective (G.equiv hu).bijective)

def transition (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U) :
    ChartRing.Transition (G.chart Y hu) (G.chart Y hv) where
  a := restr X h
  b := locRes (G.toX Y) h
  square := by
    obtain ⟨j, e⟩ := Langlands.AlgebraicGeometry.NormalizationModuli.isPushout_app
      (IsPullback.id_horiz Y.hom) (hu.preimage G.g) (hv.preimage G.g) (G.g.preimage_mono h)
    refine e.of_iso' (G.iso hu) (Iso.refl _) (G.iso hv) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]; rfl
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact G.equiv_res hu hv h x
    · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    · rw [Iso.refl_hom, Category.comp_id]; rfl

variable (A : Charts X)

abbrev charts (i : A.I) := G.chart Y (A.affine i)

def overlaps [X.left.IsSeparated] : ChartRing.Overlaps (G.charts Y A) where
  W i j := G.chart Y ((A.affine i).inf (A.affine j))
  left _ _ := G.transition Y _ _ inf_le_left
  right _ _ := G.transition Y _ _ inf_le_right

variable {G} {H : Grid X C} {K : Grid X D}

/-- A morphism of the product squares with specified map of parameter rings. -/
structure Change (H : Grid X C) (G : Grid X R) (c : R →ₐ[k] C) where
  u : H.Z ⟶ G.Z
  v : H.S ⟶ G.S
  eg : u ≫ G.g = H.g
  ef : u ≫ G.f = H.f ≫ v
  ev : CommRingCat.ofHom c.toRingHom ≫ H.e.hom = G.e.hom ≫ v.appTop

variable {Y} {s : H.Z ⟶ Y.left}

omit [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom] in
private lemma onChart_eq {l m : H.Z ⟶ G.Z} (e : l = m) (el : l ≫ G.g = H.g)
    (em : m ≫ G.g = H.g) (U : X.left.Opens) (b : SectionsOver G.g U) :
    onChart el U b = onChart em U b := by subst m; rfl

section
omit [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom]

abbrev read (e : s ≫ G.toX Y = H.g) (hu : IsAffineOpen U) :=
  (H.equiv hu).symm.toRingHom.comp (onChart e U)

lemma read_apply (e : s ≫ G.toX Y = H.g) (hu : IsAffineOpen U) (b : SectionsOver (G.toX Y) U) :
    H.equiv hu (read e hu b) = onChart e U b := (H.equiv hu).apply_symm_apply _

lemma read_res (e : s ≫ G.toX Y = H.g) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (h : V ≤ U) (b : SectionsOver (G.toX Y) U) :
    read e hv (locRes (G.toX Y) h b) = along C (restr X h) (read e hu b) := by
  apply (H.equiv hv).injective
  rw [read_apply, ← H.equiv_res hu hv, read_apply, onChart_res]

def projection (e : s ≫ G.toX Y = H.g) (p : C →ₗ[k] k) : Projection (G.toX Y) where
  get _ hu b := probe p (read e hu b)
  scalar U hu a b := by
    have h : read e hu ((G.toX Y).app U a) = 1 ⊗ₜ[k] a := by
      apply (H.equiv hu).injective
      rw [read_apply, onChart_app, H.equiv_right]
    rw [map_mul, h, probe_mul]
  natural hu hv h b := by rw [read_res e hu hv, along, probe_map]

lemma read_change (e : s ≫ G.toX Y = H.g) {φ : C →ₐ[k] D} (a : Change K H φ)
    (hu : IsAffineOpen U) (b : SectionsOver (G.toX Y) U) :
    read (show (a.u ≫ s) ≫ G.toX Y = K.g by rw [Category.assoc, e, a.eg]) hu b =
      push (Coord X U) φ (read e hu b) := by
  apply (K.equiv hu).injective
  rw [read_apply, ← H.equiv_push K hu φ a.eg a.ef a.ev, read_apply, onChart_comp]

end

namespace Change
variable {c : R →ₐ[k] C} (a : Change H G c) (hs : s ≫ Y.hom = a.u)

omit [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom] in
include hs in
lemma toX_eq : s ≫ G.toX Y = H.g := by rw [toX, ← Category.assoc, hs, a.eg]

def point (hs : s ≫ Y.hom = a.u) (hu : IsAffineOpen U) : (G.chart Y hu).Point c where
  val := read (a.toX_eq hs) hu
  «over» x := by
    apply (H.equiv hu).injective
    change H.equiv hu (read (a.toX_eq hs) hu (Y.hom.app (G.g ⁻¹ᵁ U) (G.equiv hu x))) =
      H.equiv hu (push (Coord X U) c x)
    rw [read_apply, ← G.equiv_push H hu c a.eg a.ef a.ev]
    have e : onChart (show Y.hom ≫ G.g = G.toX Y from rfl) U = (Y.hom.app (G.g ⁻¹ᵁ U)).hom := by
      exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app (f := Y.hom) (U := G.g ⁻¹ᵁ U))
    change onChart (a.toX_eq hs) U ((Y.hom.app (G.g ⁻¹ᵁ U)).hom (G.equiv hu x)) = _
    rw [← e]
    exact (onChart_comp (show Y.hom ≫ G.g = G.toX Y from rfl) (a.toX_eq hs) U _).trans
      (onChart_eq hs _ a.eg U _)

include hs in
lemma compatible [X.left.IsSeparated] :
    (G.overlaps Y A).Matches (fun i => a.point hs (A.affine i)) := by
  intro i j b
  let h := (A.affine i).inf (A.affine j)
  exact (((G.overlaps Y A).left i j).res_unique (a.point hs (A.affine i)) (a.point hs h)
    (read_res (a.toX_eq hs) (A.affine i) h inf_le_left) b).trans
    (((G.overlaps Y A).right i j).res_unique (a.point hs (A.affine j)) (a.point hs h)
      (read_res (a.toX_eq hs) (A.affine j) h inf_le_right) b).symm

end Change
end Langlands.Ngo.Hitchin.BunDiagonal.Grid
