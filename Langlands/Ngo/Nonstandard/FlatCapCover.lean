import Langlands.Ngo.Nonstandard.StableCapChart
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Support covers from flat neighborhoods of points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type u} [Field E] {U X : Scheme.{u}}

/-- A point on a flat chart of finite type over the auxiliary field. -/
structure FlatNeighborhood (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] {X : Scheme.{u}} (x : X) where
  Y : Scheme.{u}
  a : Y ⟶ Spec (.of E)
  [lft : LocallyOfFiniteType a]
  [qc : QuasiCompact a]
  p : Y ⟶ X
  [flat : Flat p]
  hp : PreservesHeart ℓ p
  y : Y
  above : p y = x

namespace FlatNeighborhood
attribute [local instance] lft qc flat

/-- A flat chart over an irreducible base meets every nonempty open. -/
theorem meets [IrreducibleSpace X] {x : X} (N : FlatNeighborhood ℓ E x)
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] : Nonempty (N.p ⁻¹ᵁ j.opensRange).toScheme := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hη : genericPoint X ∈ j.opensRange :=
    (genericPoint_specializes (j u)).mem_open j.opensRange.isOpen ⟨u, rfl⟩
  obtain ⟨z, _, hz⟩ := Flat.generalizingMap N.p (genericPoint_specializes (N.p N.y))
  exact ⟨⟨z, show N.p z ∈ j.opensRange from hz.symm ▸ hη⟩⟩

variable [IrreducibleSpace X] (N : ∀ x : X, FlatNeighborhood ℓ E x)
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]

/-- Use the charts themselves as ambient schemes, and the inverse images
of the transverse open as test opens. -/
def cover : SupportCover.{u,u} ℓ E j where
  ι := X
  Z x := (N x).Y
  Y x := (N x).Y
  V x := ((N x).p ⁻¹ᵁ j.opensRange).toScheme
  b x := (N x).a
  g _ := 𝟙 _
  p x := (N x).p
  hp x := (N x).hp
  r x := ((N x).p ⁻¹ᵁ j.opensRange).ι
  testNonempty x := (N x).meets j
  cover x := ⟨x, (N x).y, (N x).above⟩
  maps _ v := v.property

theorem dense (x : (cover N j).ι) : DenseRange ((cover N j).g x).base := by
  exact denseRange_id

end FlatNeighborhood

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- A pair of cap charts over each point suffices. The transverse open
and the two lisse families are fixed before choosing the neighborhoods. -/
theorem HasTransverseCapCharts.of_flat [IrreducibleSpace Z.left] {C F : Db ℓ Z.left}
    (j : U ⟶ Z.left) [IsOpenImmersion j] [IrreducibleSpace U] [IsAffine U] (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ Z.hom)]
    (lc : LisseCohomology ℓ ((pull ℓ j).obj C)) (lf : LisseCohomology ℓ ((pull ℓ j).obj F))
    (transverse : letI : Smooth (j ≫ Z.hom) := SmoothOfRelativeDimension.smooth d _
                  letI : QuasiCompact (j ≫ Z.hom) :=
                    HasAffineProperty.iff_of_isAffine.mpr (inferInstanceAs (CompactSpace U))
                  ∀ y, TransverseAt (j ≫ Z.hom) y (smoothMonodromy (j ≫ Z.hom) ℓ)
                    (ordinaryLisse _ lc) (ordinaryLisse _ lf))
    (base : IsFiniteOrGeometric E) (different : ringChar E ≠ ℓ)
    (test : ∀ x : Z.left, ∃ N : FlatNeighborhood ℓ E x,
      HasStableCapChart.{u,v} (fun n => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom C n)) ∧
      HasStableCapChart.{u,v} (fun n => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom F n))) :
    HasTransverseCapCharts.{u,v,u} Z C F := by
  choose N hN using test
  exact ⟨U, j, inferInstance, inferInstance, inferInstance, d, inferInstance, E, inferInstance,
    base, different, FlatNeighborhood.cover N j, FlatNeighborhood.dense N j,
    fun x => (hN x).1, fun x => (hN x).2, lc, lf, transverse⟩

end Langlands.Ngo.Nonstandard
