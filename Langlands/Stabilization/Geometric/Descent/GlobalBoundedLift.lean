import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Stabilization.Geometric.Descent.BoundedLift
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient
import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.Stabilization.Geometric.GlobalMaps

/-! # Bounded lifts in all components of a global central extension -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme Global Global.AdelicGroupPoints Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) {i : G.Index} {K : Levels (G.component i).G}
    {S : Finset (Place F)} {s : (G.component i).points}

/-- A bounded rational lift of a given quotient point, using the local
components of the global group to test boundedness. -/
def BoundedLift (S : Finset (Place F)) (i : G.Index)
    (x : (Q.component (q.index i)).points) (s : (G.component i).points) : Prop :=
  rationalPoints.map (q.map i) s = x ∧ G.BoundedOutside S i s

theorem localSection_mem_quotientLevels
    (hint : ∀ᶠ v in cofinite, G.integralLevels i v ≤ K v)
    (x : (Q.component (q.index i)).points) :
    ∀ᶠ v in cofinite, localSection x v ∈ quotientLevels (q.map i) K v := by
  obtain ⟨y, rfl⟩ := (q.toCentralExtension.componentQuotient i).surjective x
  filter_upwards [hint, G.localSection_mem_integralLevels i y] with v h hmem
  rw [localSection_map]
  exact Subgroup.mem_map_of_mem _ (h hmem)

theorem weight_eq_of_boundedLift (hc : RationalComponentRatioStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hint : ∀ᶠ v in cofinite, G.integralLevels i v ≤ K v)
    {x : (Q.component (q.index i)).points} (hs : q.BoundedLift S i x s) :
    invariantWeight (G.component i).reductive S K s =
      invariantWeight (Q.component (q.index i)).reductive S (quotientLevels (q.map i) K) x := by
  obtain ⟨rfl, hb⟩ := hs
  exact (q.toCentralExtension.componentQuotient i).invariantWeight_eq_of_bounded hc hS hK
    ((G.boundedOutside_iff i).mp hb) (q.localSection_mem_quotientLevels hint _)

/-- A common threshold for all components, level families and rational points.
Only the induced kernel enters the choice of the threshold. -/
theorem eventually_boundedLift (hcl : InducedClassNumberStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ (i : G.Index) (K : Levels (G.component i).G), HyperspecialOutside S K →
        (∀ᶠ v in cofinite, G.integralLevels i v ≤ K v) →
        ∀ x : (Q.component (q.index i)).points,
          invariantWeight (Q.component (q.index i)).reductive S (quotientLevels (q.map i) K) x ≠ 0 →
          ∃ s, q.BoundedLift S i x s := by
  filter_upwards [eventually_trivialOutsideClasses hcl q.kernel.induced] with S h
  intro hS i K hK hint x hx
  let := (G.component i).reductive.isAffineHom
  have : IsAffine (G.component i).G.X.left := isAffine_of_isAffineHom (G.component i).G.X.hom
  have hmem (y : (G.component i).points) : ∀ᶠ v in cofinite, localSection y v ∈ K v := by
    filter_upwards [hint, G.localSection_mem_integralLevels i y] with v hv hy
    exact hv hy
  obtain ⟨s, he, hb⟩ := (q.toCentralExtension.componentQuotient i).exists_boundedLift_of_weight_ne_zero
    hS hK (h hS _ _ (q.kernel.central i) K hK) hmem hx
  exact ⟨s, he, (G.boundedOutside_iff i).mpr hb⟩

theorem eventually_weight_ne_zero_iff (hcl : InducedClassNumberStatement.{u})
    (hc : RationalComponentRatioStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop, (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
      ∀ (i : G.Index) (K : Levels (G.component i).G), HyperspecialOutside S K →
        (∀ᶠ v in cofinite, G.integralLevels i v ≤ K v) →
        ∀ x : (Q.component (q.index i)).points,
          invariantWeight (Q.component (q.index i)).reductive S (quotientLevels (q.map i) K) x ≠ 0 ↔
            ∃ s, q.BoundedLift S i x s ∧ IsElliptic (G.component i).reductive s ∧
              ∃ g, ConjugatesOutside S K s g := by
  filter_upwards [q.eventually_boundedLift hcl] with S h
  intro hS i K hK hint x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := h hS i K hK hint x hx
    rw [← q.weight_eq_of_boundedLift hc hS hK hint hs, invariantWeight_ne_zero_iff] at hx
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, he, hg⟩
    rw [← q.weight_eq_of_boundedLift hc hS hK hint hs, invariantWeight_ne_zero_iff]
    exact ⟨he, hg⟩

end GlobalCentralExtension

end Langlands.Stabilization.Geometric
