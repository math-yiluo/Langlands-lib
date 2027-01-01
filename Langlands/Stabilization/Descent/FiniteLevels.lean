import Langlands.Stabilization.Descent.RestrictedPoints
import Langlands.Global.AdelicL2CommonLevel

/-! # Adelic levels from compact open subgroups at the finite places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent.Levels

open Global Global.AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left]

/-- An open subgroup of the finite adelic group projects to an open subgroup
at each finite place. -/
theorem isOpen_image (C : OpenSubgroup (FiniteAdelicGroupPoints F G)) (v : FinitePlace F) :
    IsOpen (finiteLocalImage C.toSubgroup v : Set (PlaceGroupPoints F G (.inr v))) := by
  let f := (finite F G).comp (ofPlaceContinuous F G (.inr v))
  have h : ∀ᶠ x in 𝓝 1, f x ∈ C := (C.isOpen.preimage f.continuous).mem_nhds
    (show f 1 ∈ C by rw [map_one]; exact C.one_mem)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [h] with x hx
  refine ⟨f x, hx, ?_⟩
  change atPlace F G (.inr v) (ofFinite F G (finite F G (ofPlace F G (.inr v) x))) = x
  rw [ofFinite_finite_of_atPlace_inl (g := ofPlace F G (.inr v) x)
    (fun w => atPlace_ofPlace_of_ne F G (.inr v) (.inl w) (by simp) x),
    atPlace_ofPlace_same]

/-- Use the projections of a finite adelic compact open subgroup and the full
local groups at the archimedean places. -/
def ofCompactOpen (C : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (hc : IsCompact (C : Set (FiniteAdelicGroupPoints F G))) : Levels F G where
  localGroup i := match i with
    | .inl _ => ⊤
    | .inr v => finiteLocalImage C.toSubgroup v
  isOpen := by
    rintro (w | v)
    · exact isOpen_univ
    exact isOpen_image C v
  integral := isUniformlyIntegral_of_le_finiteLocalImage hc (fun _ => le_rfl)
  neighbourhood := by
    have h : ∀ᶠ x in 𝓝 1, finite F G x ∈ C := (C.isOpen.preimage (finite F G).continuous).mem_nhds
      (show finite F G 1 ∈ C by rw [map_one]; exact C.one_mem)
    filter_upwards [h] with x hx i
    cases i with
    | inl w => exact Subgroup.mem_top _
    | inr v =>
      refine ⟨finite F G x, hx, ?_⟩
      change atFinitePlace F G v (ofFinite F G (finite F G x)) = atFinitePlace F G v x
      rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]

/-- A choice of levels for each affine group of finite type. -/
def standard (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] :
    Levels F G :=
  ofCompactOpen (FiniteAdelicGroupPoints.compactOpenSubgroup F G)
    (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G)

variable (L : Levels F G)

/-- Every adelic neighbourhood contains all the single-place images of the
reference subgroups at almost all places. -/
theorem eventually_ofPlace {U : Set (AdelicGroupPoints F G)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ i in cofinite, ∀ x ∈ L.localGroup i, ofPlace F G i x ∈ U := by
  classical
  let p := L.integral.compactProductLift
  have hp : p.lift 1 = 1 := by
    apply ext_atPlace F G
    intro i
    refine (p.eval_lift 1 i).trans ?_
    rw [map_one]
    rfl
  have h : p.lift ⁻¹' U ∈ 𝓝 1 := p.continuous_lift.continuousAt.preimage_mem_nhds (hp.symm ▸ hu)
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨s, V, hV, hs⟩ := h
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi x hx
  let y := Pi.mulSingle (M := fun j => L.localGroup j) i ⟨x, hx⟩
  have hy : y ∈ Set.pi (s : Set (Place F)) V := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    rw [show y j = 1 from Pi.mulSingle_eq_of_ne hji _]
    exact mem_of_mem_nhds (hV j)
  have he : p.lift y = ofPlace F G i x := by
    apply ext_atPlace F G
    intro j
    refine (p.eval_lift y j).trans ?_
    by_cases hji : j = i
    · subst j
      rw [atPlace_ofPlace_same, show y i = ⟨x, hx⟩ from Pi.mulSingle_eq_same _ _]
    rw [atPlace_ofPlace_of_ne F G i j hji, show y j = 1 from Pi.mulSingle_eq_of_ne hji _]
    rfl
  rw [← he]
  exact hs hy

/-- The almost-everywhere subgroup is independent of the choice of levels. -/
theorem eventually_eq (M : Levels F G) : ∀ᶠ i in cofinite, L.localGroup i = M.localGroup i := by
  have h (A B : Levels F G) : ∀ᶠ i in cofinite, A.localGroup i ≤ B.localGroup i := by
    filter_upwards [A.eventually_ofPlace (U := {x | ∀ j, atPlace F G j x ∈ B.localGroup j})
      B.neighbourhood] with i hi x hx
    have hx' : atPlace F G i (ofPlace F G i x) ∈ B.localGroup i := hi x hx i
    rwa [atPlace_ofPlace_same] at hx'
  filter_upwards [h L M, h M L] with i hi hi' using le_antisymm hi hi'

end Langlands.Stabilization.Descent.Levels
