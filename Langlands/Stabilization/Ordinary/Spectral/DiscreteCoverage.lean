import Langlands.Stabilization.Ordinary.Spectral.SphericalLevel
import Langlands.TraceFormula.Ordinary.DiscreteAt
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! Simultaneous level coverage in the ordinary discrete trace. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType

local instance componentAffineHom (C : Component F) : IsAffineHom C.G.X.hom :=
  C.reductive.isAffineHom

variable (D : DiscreteSystem.{w} G)

theorem split (i : G.Index) (V : Finset (Place F)) (x : AdelicGroupPoints F (G.component i).G)
    (hx : x ∈ (D.component i).A.Z) :
    ofPlaces F (G.component i).G V (atPlaces F (G.component i).G V x) ∈ (D.component i).A.Z := by
  have h := D.Z.induced.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine D.Z.Z.toGrp.X.left := isAffine_of_isAffineHom D.Z.Z.toGrp.X.hom
  rw [D.image] at hx ⊢
  exact ofPlaces_atPlaces_mem_map V (D.Z.embed i) hx

theorem closed (i : G.Index) :
    IsClosed (domain (D.component i).A.Z : Set (AdelicGroupPoints F (G.component i).G)) := by
  rw [D.image]
  exact isClosed_domain_map D.Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (D.Z.embed i)

variable {D} (L : D.Level)

theorem test_outside (i : G.Index) : (L.test i).K =
    outsideLevel (SphericalLevel.finiteUnit (L.levels i)) (L.test i).V := by
  have ha : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ (L.test i).V := by
    rw [L.places]
    exact L.arch
  rw [SphericalLevel.eq_outsideLevel_iff _ ha, L.outside]
  have he : (L.test i).V.toRight = L.finite := by
    rw [L.places]
    exact Finset.ext fun v => Finset.mem_toRight.trans (L.finite_spec v).symm
  rw [he]

/-- The prescribed spherical and torus levels are unchanged, but more
places may be displayed in the projected tests. -/
structure Refines (L M : D.Level) : Prop where
  le : L.V ⊆ M.V
  levels : M.levels = L.levels
  torus : M.torus = L.torus

namespace Refines

variable {L M : D.Level} (h : Refines L M)

include h in
theorem component (i : G.Index) : Enlarges (L.test i) (M.test i) := by
  apply SphericalLevel.enlarges (L.levels i) _ _ _ _ (test_outside L i)
  · rw [← h.levels]
    exact test_outside M i
  · rw [L.places]
    exact L.arch
  · rw [L.places, M.places]
    exact h.le

/-- Simultaneous enlargement by the prescribed units in each component. -/
def enlarge : L.Tests →ₗ[ℂ] M.Tests :=
  LinearMap.piMap fun i => (h.component i).enlarge (closed D i)

@[simp] theorem adelic_enlarge (f : L.Tests) (i : G.Index) :
    (M.test i).adelic (h.enlarge f i) = (L.test i).adelic (f i) :=
  (h.component i).adelic_enlarge (closed D i) _

@[simp] theorem lift_enlarge (f : L.Tests) (i : G.Index) :
    (M.test i).lift (h.enlarge f i) = (L.test i).lift (f i) :=
  (h.component i).lift_enlarge (closed D i) _

@[simp] theorem discreteAt_enlarge (t : ℝ) (f : L.Tests) :
    discreteAt D M t (h.enlarge f) = discreteAt D L t f :=
  discreteAt_compare D M t L fun i => congrArg Subtype.val (h.adelic_enlarge f i)

@[simp] theorem value_enlarge (π : DiscreteClass G) (f : L.Tests) :
    M.value π (h.enlarge f) = L.value π f := by
  unfold DiscreteSystem.Level.value
  rw [h.lift_enlarge]

end Refines

/-- Every tuple of norm-one tests has a simultaneous projected presentation
at each sufficiently large set of places, keeping all the original levels. -/
theorem eventually_discreteLevel (g : ∀ i, (D.component i).A.D.normOne) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ M : D.Level, M.V = V ∧ Refines L M ∧
      ∃ f : M.Tests, ∀ i, (D.component i).A.project (g i) = ((M.test i).adelic (f i)).val := by
  have : Finite G.Index := G.finite
  have he : ∀ᶠ V : Finset (Place F) in atTop, ∀ i : G.Index,
      ∃ N : (D.component i).A.Level, N.V = V ∧
        N.K = outsideLevel (SphericalLevel.finiteUnit (L.levels i)) N.V ∧
        ∃ f : N.space, (D.component i).A.project (g i) = (N.adelic f).val :=
    eventually_all.mpr fun i => eventually_adelic _ (SphericalLevel.compact_finiteUnit _)
      (split D i) (closed D i) (g i)
  filter_upwards [he, eventually_ge_atTop L.V] with V hV hv
  choose N hN hK h using hV
  choose f hf using h
  have ha (i : G.Index) (v : NumberField.InfinitePlace F) : Sum.inl v ∈ (N i).V := by
    rw [hN]
    exact hv (L.arch v)
  have hm (v : FinitePlace F) (h : v ∉ V.toRight) : v ∉ L.finite :=
    fun h' => h (Finset.mem_toRight.mpr (hv ((L.finite_spec v).mp h')))
  let M : D.Level := {
    V := V
    arch := fun v => hv (L.arch v)
    finite := V.toRight
    finite_spec := fun _ => Finset.mem_toRight
    test := N
    places := hN
    levels := L.levels
    outside := fun i => by
      rw [hK, SphericalLevel.map_outsideLevel _ (ha i), hN]
    hyperspecial := fun i v h => L.hyperspecial i v (hm v h)
    torus := L.torus
    torus_hyperspecial := fun v h => L.torus_hyperspecial v (hm v h)
    unramified := fun v h => L.unramified v (hm v h) }
  exact ⟨M, rfl, ⟨hv, rfl, rfl⟩, f, hf⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage
