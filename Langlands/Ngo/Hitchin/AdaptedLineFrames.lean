import Langlands.Ngo.Hitchin.TwistedTorusEvaluation
import Langlands.Ngo.Hitchin.CameralWeightFibre
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import WeilConjectures.Mathlib.Topology.KrullDimension
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian

/-! # Adapted line frames on a curve -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AdaptedFrames

section Isolated

variable {B : Scheme.{u}} {X : Over B} {C : Over X.left} {A : Over B}
  {rs : C.left.Opens} {a : Parameter X C A} (D : LineBundle X.left)

/-- An adapted family when every non-regular point has an open neighbourhood
containing no other non-regular point: around each non-regular point, the
intersection of such a neighbourhood with a trivializing open of `D`, with the
frame restricted from `localFrame`. -/
def ofIsolated
    (h : ∀ y, y ∉ regularOpen X rs a → ∃ O : (family X A).left.Opens, y ∈ O ∧
      ∀ z ∈ O, z ∉ regularOpen X rs a → z = y) :
    AdaptedFrames rs a D where
  index := {y : (family X A).left // y ∉ regularOpen X rs a}
  W i := (h i.1 i.2).choose ⊓ (family X A).hom ⁻¹ᵁ D.trivializingOpen ((family X A).hom i.1)
  frame i := rangeFrame D ((family X A).hom i.1)
    (range_ι_comp_subset _ (family X A).hom _ fun _ hx => hx.2)
  cover y hy := ⟨⟨y, hy⟩, (h y hy).choose_spec.1, D.mem_trivializingOpen _⟩
  disjoint i j hij z hz := by
    by_contra hz'
    exact hij (Subtype.ext (((h i.1 i.2).choose_spec.2 z hz.1.1 hz').symm.trans
      ((h j.1 j.2).choose_spec.2 z hz.2.1 hz')))

end Isolated

section Curve

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k)))
  (t : Spec (.of Ω) ⟶ Spec (.of k))

/-- On the geometric curve of a smooth geometrically connected curve, each
non-regular point of a parameter with nonempty regular open has an open
neighbourhood containing no other non-regular point. -/
theorem isolated_of_curve [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom]
    [GeometricallyConnected X.hom] {C : Over X.left} (rs : C.left.Opens)
    (a : Parameter X C (Over.mk t))
    (hne : (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty) :
    ∀ y, y ∉ regularOpen X rs a → ∃ O : (family X (Over.mk t)).left.Opens, y ∈ O ∧
      ∀ z ∈ O, z ∉ regularOpen X rs a → z = y := by
  let p : (family X (Over.mk t)).left ⟶ Spec (.of Ω) := projection X (Over.mk t)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyIntegral X.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral (family X (Over.mk t)).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsNoetherian (family X (Over.mk t)).left := isNoetherian_of_locallyOfFiniteType p
  have hdim : topologicalKrullDim (family X (Over.mk t)).left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1
  let V := regularOpen X rs a
  have hfin := V.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hne
  have hcl : ∀ z ∈ (V : Set (family X (Over.mk t)).left)ᶜ,
      IsClosed ({z} : Set (family X (Over.mk t)).left) :=
    fun z hz => V.isOpen.isClosed_singleton_of_mem_compl hdim hne hz
  intro y _
  let F : Set (family X (Over.mk t)).left := (V : Set (family X (Over.mk t)).left)ᶜ \ {y}
  have hF : IsClosed F := by
    rw [← Set.biUnion_of_singleton F]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun z hz => hcl z hz.1
  refine ⟨⟨Fᶜ, hF.isOpen_compl⟩, fun hyF => hyF.2 rfl, fun z hz hz' => ?_⟩
  by_contra hzy
  exact hz ⟨hz', hzy⟩

/-- On the geometric curve of a smooth geometrically connected curve, every
parameter with nonempty regular open has an adapted family of line frames. -/
theorem nonempty_of_curve [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom]
    [GeometricallyConnected X.hom] {C : Over X.left} (rs : C.left.Opens)
    (a : Parameter X C (Over.mk t)) (D : LineBundle X.left)
    (hne : (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty) :
    Nonempty (AdaptedFrames rs a D) :=
  ⟨ofIsolated D (isolated_of_curve X t rs a hne)⟩

end Curve

end AdaptedFrames

namespace FramedFibre

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {A : Over (Spec (.of k))}
  {C : Over X.left}

/-- The specialization of the regular parameter to a field-valued point has a
nonempty regular open. -/
theorem regularOpen_special_nonempty [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A)
    (b : Spec (.of Ω) ⟶ (regularBase X rs a).left) :
    (regularOpen X rs (special rs a b) : Set (family X (Over.mk (b ≫ (regularBase X rs a).hom))).left).Nonempty := by
  have h := genericallyRegular_pullback X rs (regularParameter X rs a)
    (Over.homMk b rfl : Over.mk (b ≫ (regularBase X rs a).hom) ⟶ regularBase X rs a)
  rw [genericallyRegular_regularParameter] at h
  obtain ⟨s⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  have hs : s ∈ genericallyRegular X rs (special rs a b) := by
    change s ∈ genericallyRegular X rs ((Over.pullback X.hom).map
      (Over.homMk b rfl : Over.mk (b ≫ (regularBase X rs a).hom) ⟶ regularBase X rs a) ≫
        regularParameter X rs a)
    rw [h]
    trivial
  obtain ⟨y, hy, -⟩ := hs
  exact ⟨y, hy⟩

end FramedFibre

end Langlands.Ngo.Hitchin
