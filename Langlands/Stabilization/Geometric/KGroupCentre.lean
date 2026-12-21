import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.Stabilization.Geometric.MultipleHom
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # The centre of a K-group and its rational elements bounded outside a finite set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

section Centre

variable {F : Type u} [Field F] [CharZero F]

/-- The centre of a multiple group: one commutative group scheme over the base,
embedded as the centre of every component, compatibly with the frames. -/
structure Centre (G : MultipleGroup F) where
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  embed : ∀ i, Z.toGrp ⟶ (G.component i).G
  closed : ∀ i, IsClosedSubgroup (embed i)
  represents : ∀ i, (Langlands.GroupScheme.center (G.component i).G).IsRepresentedBy (embed i)
  compatible : ∀ h ∈ G.frames, ∀ i j {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ barSpec F) (z : T ⟶ Z.toGrp.X),
    (h.ψ i j).toFun a (z ≫ (embed j).hom.hom) = z ≫ (embed i).hom.hom

namespace Centre

variable {G : MultipleGroup F} (C : Centre G)

/-- The embedding of the centre on rational points of one component. -/
def onPoints (i : G.Index) : rationalPoints C.Z.toGrp →* (G.component i).points :=
  rationalPoints.map (C.embed i)

/-- The image of a rational point of the centre commutes with every rational point. -/
theorem commute_onPoints (i : G.Index) (z : rationalPoints C.Z.toGrp)
    (y : (G.component i).points) : Commute (C.onPoints i z) y := by
  have hmem : C.onPoints i z ∈
      (Langlands.GroupScheme.center (G.component i).G).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [← (C.represents i).2]
    exact ⟨z, rfl⟩
  have h := hmem (Over.mk (𝟙 (Spec (CommRingCat.of F)))) (𝟙 _) y
  rwa [Category.id_comp] at h

end Centre

end Centre

section Bounded

open scoped Pointwise

variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]

/-- A rational point of a component over a topological field is bounded if all of its
integral powers lie in one compact set of the point topology. -/
def Component.IsBoundedPoint (C : Component K) (x : C.points) : Prop :=
  letI := C.pointTopology
  ∃ s : Set C.points, IsCompact s ∧ ∀ n : ℤ, x ^ n ∈ s

/-- Over a topological ring the point topology of a component is a group topology. -/
theorem Component.isTopologicalGroup_points [IsTopologicalRing K] (C : Component K) :
    letI := C.pointTopology
    IsTopologicalGroup C.points := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  have : Smooth C.G.X.hom := C.reductive.smooth
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup K C.G

namespace Component.IsBoundedPoint

variable {C : Component K}

theorem one : C.IsBoundedPoint 1 := by
  let := C.pointTopology
  exact ⟨{1}, isCompact_singleton, fun n => by simp⟩

theorem inv {x : C.points} (hx : C.IsBoundedPoint x) : C.IsBoundedPoint x⁻¹ := by
  let := C.pointTopology
  obtain ⟨s, hs, hpow⟩ := hx
  exact ⟨s, hs, fun n => by rw [inv_zpow']; exact hpow (-n)⟩

theorem mul_of_commute [IsTopologicalRing K] {x y : C.points} (hxy : Commute x y)
    (hx : C.IsBoundedPoint x) (hy : C.IsBoundedPoint y) : C.IsBoundedPoint (x * y) := by
  let := C.pointTopology
  have := C.isTopologicalGroup_points
  obtain ⟨s, hs, hspow⟩ := hx
  obtain ⟨t, ht, htpow⟩ := hy
  exact ⟨s * t, hs.mul ht, fun n => by
    rw [hxy.mul_zpow]
    exact Set.mul_mem_mul (hspow n) (htpow n)⟩

end Component.IsBoundedPoint

end Bounded

section Places

variable (F : Type u) [Field F] [NumberField F]

instance AtPlace.isTopologicalRing : (v : Place F) → IsTopologicalRing (AtPlace F v)
  | .inl w => inferInstanceAs (IsTopologicalRing w.Completion)
  | .inr v => inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))

end Places

section Global

variable {F : Type u} [Field F] [NumberField F]

/-- The centre of a global K-group together with its local models, compatibly with
the localization of every component. -/
structure GlobalCentre (G : GlobalKGroup F) extends Centre G.toMultipleGroup where
  localCentre : ∀ v, Centre (G.localGroup v).toMultipleGroup
  identify : ∀ v, (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj Z.toGrp ≅
    (localCentre v).Z.toGrp
  localizes : ∀ v i, (identify v).hom ≫ (localCentre v).embed ((G.localization v).index i) =
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map (embed i) ≫
      ((G.localization v).component i).iso.hom

namespace GlobalCentre

variable {G : GlobalKGroup F} (C : GlobalCentre G)

/-- Rational points of the local model of the centre at a place. -/
abbrev LocalPoints (v : Place F) := rationalPoints (C.localCentre v).Z.toGrp

/-- A rational point of the centre viewed in the local model at `v`. -/
def rationalAt (v : Place F) : rationalPoints C.Z.toGrp →* C.LocalPoints v :=
  (rationalPoints.map (C.identify v).hom).comp
    (GaloisPointComparison.rationalExtend F (AtPlace F v) C.Z.toGrp)

/-- The image of a rational central element in one local component at `v`. -/
def atComponent (v : Place F) (j : (G.localGroup v).Index) :
    rationalPoints C.Z.toGrp →* ((G.localGroup v).component j).points :=
  ((C.localCentre v).onPoints j).comp (C.rationalAt v)

/-- Arthur's `Z(G)_{V,o}`: rational central elements whose image at every place outside
`V` is bounded in every local component. -/
def boundedOutside (V : Finset (Place F)) : Subgroup (rationalPoints C.Z.toGrp) where
  carrier := {z | ∀ v : Place F, v ∉ V → ∀ j : (G.localGroup v).Index,
    ((G.localGroup v).component j).IsBoundedPoint (C.atComponent v j z)}
  one_mem' := by
    intro v _ j
    rw [map_one]
    exact Component.IsBoundedPoint.one
  mul_mem' := by
    intro z w hz hw v hv j
    rw [map_mul]
    have hc : Commute (C.atComponent v j z) (C.atComponent v j w) :=
      (C.localCentre v).commute_onPoints j _ _
    exact Component.IsBoundedPoint.mul_of_commute hc (hz v hv j) (hw v hv j)
  inv_mem' := by
    intro z hz v hv j
    rw [map_inv]
    exact (hz v hv j).inv

/-- A rational central element on the tuple of components indexed by `j` over `V`. -/
def atIndices (V : Finset (Place F)) (j : G.Indices V) :
    rationalPoints C.Z.toGrp →* G.ComponentPoints V j :=
  MonoidHom.pi fun v : V => C.atComponent v.val (j v)

/-- Left translation of `G_V` by a rational central element, preserving the component. -/
def translatePoint (V : Finset (Place F)) (z : rationalPoints C.Z.toGrp) (x : G.Points V) :
    G.Points V :=
  ⟨x.1, C.atIndices V x.1 z * x.2⟩

theorem translatePoint_one (V : Finset (Place F)) (x : G.Points V) :
    C.translatePoint V 1 x = x := by
  simp [translatePoint]

theorem translatePoint_mul (V : Finset (Place F)) (z w : rationalPoints C.Z.toGrp)
    (x : G.Points V) :
    C.translatePoint V (z * w) x = C.translatePoint V z (C.translatePoint V w x) := by
  change (⟨x.1, C.atIndices V x.1 (z * w) * x.2⟩ : G.Points V) =
    ⟨x.1, C.atIndices V x.1 z * (C.atIndices V x.1 w * x.2)⟩
  rw [map_mul, mul_assoc]

/-- Arthur's translate `f_z(x) = f(zx)` of a function on `G_V`. -/
def translate {E : Type*} (V : Finset (Place F)) (z : rationalPoints C.Z.toGrp)
    (f : G.Points V → E) : G.Points V → E :=
  fun x => f (C.translatePoint V z x)

theorem translate_one {E : Type*} (V : Finset (Place F)) (f : G.Points V → E) :
    C.translate V 1 f = f := by
  funext x
  simp [translate, translatePoint_one]

theorem translate_mul {E : Type*} (V : Finset (Place F)) (z w : rationalPoints C.Z.toGrp)
    (f : G.Points V → E) :
    C.translate V (z * w) f = C.translate V w (C.translate V z f) := by
  funext x
  simp [translate, translatePoint_mul]

end GlobalCentre

end Global

end Langlands.Stabilization.Geometric
