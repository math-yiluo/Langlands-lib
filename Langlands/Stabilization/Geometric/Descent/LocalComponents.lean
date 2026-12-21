import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.Stabilization.Geometric.Descent.LocalClassFibre

/-! # Local component groups in the quotient by the central datum -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : Q.Indices S} (x : Q.ComponentPoints S j)

/-- Sections of the full centralizer at every place in the given set. -/
abbrev LocalCentralizerPoints :=
  ∀ v : S, rationalPoints (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).group

/-- Local rational orbit group, a product of quotients of point groups. -/
abbrev LocalRationalComponents := ∀ v : S, RationalComponents ((Q.localGroup v.val).component (j v)).reductive (x v)

/-- Local stable orbit group, a product of point groups of scheme quotients. -/
abbrev LocalStableComponents := ∀ v : S, StableComponents ((Q.localGroup v.val).component (j v)).reductive (x v)

theorem finite_localRationalComponents : Finite (LocalRationalComponents x) := inferInstance

theorem finite_localStableComponents : Finite (LocalStableComponents x) := inferInstance

theorem card_localRationalComponents : Nat.card (LocalRationalComponents x) =
    ∏ v : S, Nat.card (RationalComponents ((Q.localGroup v.val).component (j v)).reductive (x v)) := Nat.card_pi

theorem card_localStableComponents : Nat.card (LocalStableComponents x) =
    ∏ v : S, Nat.card (StableComponents ((Q.localGroup v.val).component (j v)).reductive (x v)) := Nat.card_pi

/-- Embed the full centralizer into the group of points of the chosen components. -/
def localCentralizerInclusion : LocalCentralizerPoints x →* Q.ComponentPoints S j where
  toFun g v := rationalPoints.map
    (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).hom (g v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem localCentralizerInclusion_injective : Function.Injective (localCentralizerInclusion x) := by
  intro a b h
  funext v
  let C := fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)
  let := C.closed.mono_overHom
  exact (cancel_mono C.hom.hom.hom).mp (congrFun h v)

private theorem mem_centralizer_range {K : Type u} [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (h : IsConnectedReductive H)
    (a b : rationalPoints H) :
    b ∈ (rationalPoints.map (fullCentralizer h a).hom).range ↔ Commute a b := by
  change b ∈ (SubgroupFunctor.range (fullCentralizer h a).hom).carrier (𝟙_ _) ↔ _
  have hu : toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
  rw [(fullCentralizer h a).represents.2, mem_pointCentralizer, hu, Category.id_comp]
  exact eq_comm

theorem mem_range_localCentralizerInclusion (g : Q.ComponentPoints S j) :
    g ∈ (localCentralizerInclusion x).range ↔ Commute x g := by
  change (∃ c, localCentralizerInclusion x c = g) ↔ x * g = g * x
  rw [funext_iff (f := x * g)]
  constructor
  · rintro ⟨c, rfl⟩ v
    exact (mem_centralizer_range ((Q.localGroup v.val).component (j v)).reductive
      (x v) _).mp ⟨c v, rfl⟩
  · intro h
    choose c hc using fun v : S =>
      (mem_centralizer_range ((Q.localGroup v.val).component (j v)).reductive
        (x v) (g v)).mpr (h v)
    exact ⟨c, funext hc⟩

/-- Pass to the components represented by the given local sections. -/
def localComponentProjection : LocalCentralizerPoints x →* LocalRationalComponents x where
  toFun g v := rationalComponentProjection (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).group (g v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem localComponentProjection_surjective : Function.Surjective (localComponentProjection x) := by
  intro c
  choose g hg using fun v : S =>
    rationalComponentProjection_surjective (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).group (c v)
  exact ⟨g, funext hg⟩

theorem mem_ker_localComponentProjection (g : LocalCentralizerPoints x) :
    g ∈ (localComponentProjection x).ker ↔
      ∀ v : S, g v ∈ rationalIdentitySubgroup (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).group := by
  rw [MonoidHom.mem_ker, funext_iff]
  apply forall_congr'
  intro v
  rw [← ker_rationalComponentProjection, MonoidHom.mem_ker]
  rfl

/-- Regard each represented component as a local point of the component scheme. -/
def localComponentMap : LocalRationalComponents x →* LocalStableComponents x where
  toFun c v := componentMap ((Q.localGroup v.val).component (j v)).reductive (x v) (c v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem localComponentMap_injective : Function.Injective (localComponentMap x) := by
  intro a b h
  exact funext fun v => componentMap_injective ((Q.localGroup v.val).component (j v)).reductive (x v) (congrFun h v)

/-- A stable component is in the image exactly when each coordinate has a local lift. -/
theorem mem_range_localComponentMap (c : LocalStableComponents x) :
    c ∈ (localComponentMap x).range ↔
      ∀ v : S, c v ∈ (rationalPoints.map
        (Components.model (fullCentralizer ((Q.localGroup v.val).component (j v)).reductive (x v)).group).proj).range := by
  constructor
  · rintro ⟨a, rfl⟩ v
    obtain ⟨g, rfl⟩ := localComponentProjection_surjective x a
    exact ⟨g v, rfl⟩
  · intro h
    choose g hg using h
    exact ⟨localComponentProjection x g, funext hg⟩

end Langlands.Stabilization.Geometric.Descent
