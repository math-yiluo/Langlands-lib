import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.AdmissibleTests
import Langlands.Stabilization.Geometric.WeylBaseChange

/-! # The polynomial and admissibility of a rational orbital distribution -/

noncomputable section

universe u

open CategoryTheory _root_.AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

theorem weylPolynomial_mul_central {k : Type u} [Field k]
    {Q : GroupScheme (Spec (CommRingCat.of k))} (hQ : IsConnectedReductive Q)
    {z : rationalPoints Q} (hz : z ∈ (center Q).carrier (Over.mk (𝟙 _))) (x : rationalPoints Q) :
    weylPolynomial hQ (z * x) = weylPolynomial hQ x := by
  let := hQ.isAffineHom
  let := hQ.smooth
  have ha : adjoint Q k (toUnit _ ≫ z) = 1 := by
    apply LinearMap.ext
    intro y
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [adjoint_val]
    have hc : Commute (Lie.constant Q (toUnit _ ≫ z)) y.toMul.val :=
      commute_of_mem_center ((center Q).comp_mem _ ((center Q).comp_mem (toUnit _) hz)) _
    rw [hc.eq, mul_inv_cancel_right]
    rfl
  have he : adjoint Q k (toUnit _ ≫ (z * x)) = adjoint Q k (toUnit _ ≫ x) := by
    rw [MonObj.comp_mul, map_mul, ha, one_mul]
  unfold weylPolynomial
  rw [he]

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

theorem GlobalCentralTorus.weylTuple_of_mem_orbit
    {H : ∀ j : G.Indices S, Subgroup (G.ComponentPoints S j)}
    {j : G.Indices S} {x : G.ComponentPoints S j} {p : G.Points S}
    (hp : p ∈ Z.orbit H j x) : G.weylTuple S p = G.weylTuple S ⟨j, x⟩ := by
  obtain ⟨z, h, rfl⟩ := hp
  funext v
  let C := (G.localGroup v.val).component (j v)
  have hz : Z.embedAt S j z v ∈ (center C.G).carrier (Over.mk (𝟙 _)) :=
    (Z.localTorus v.val).central (j v) _ (z v)
  change (weylPolynomial C.reductive (Z.embedAt S j z v * (h.val v * x v * (h.val v)⁻¹))).map _ =
    (weylPolynomial C.reductive (x v)).map _
  rw [weylPolynomial_mul_central _ hz, weylPolynomial_conj]

theorem GlobalCentralTorus.weylTuple_image_orbit (Z : GlobalCentralTorus G)
    (H : ∀ j : G.Indices S, Subgroup (G.ComponentPoints S j))
    (j : G.Indices S) (x : G.ComponentPoints S j) :
    G.weylTuple S '' Z.orbit H j x = {G.weylTuple S ⟨j, x⟩} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact weylTuple_of_mem_orbit hp
  · exact Set.singleton_subset_iff.mpr ⟨_, Z.mem_orbit H j x, rfl⟩

theorem GlobalKGroup.weylTuple_rationalAt (G : GlobalKGroup F) (S : Finset (Place F))
    (i : G.Index) (x : (G.component i).points) :
    G.weylTuple S ⟨G.indices S i, G.rationalAt S i x⟩ =
      localizePolynomial F S (weylPolynomial (G.component i).reductive x) := by
  funext v
  let l := (G.localization v.val).component i
  let D := (G.localGroup v.val).component ((G.localization v.val).index i)
  change (weylPolynomial D.reductive (l.onPoints x)).map (AtPlace.equiv F v.val).toRingHom = _
  have h : weylPolynomial D.reductive (l.onPoints x) =
      (weylPolynomial (G.component i).reductive x).map (algebraMap F (AtPlace F v.val)) :=
    weylPolynomial_localize (G.component i).reductive D.reductive l.iso x
  rw [h, Polynomial.map_map]
  have he : (AtPlace.equiv F v.val).toRingHom.comp (algebraMap F (AtPlace F v.val)) =
      algebraMap F (placeCompletion F v.val) := RingHom.ext (AtPlace.equiv F v.val).commutes
  rw [he]
  rfl

namespace Descent.RationalOrbit

variable (a : RationalOrbit ζ S) {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

/-- The global polynomial of the semisimple representative. -/
def polynomial : Polynomial F := weylPolynomial (G.component a.i).reductive a.s

theorem weylTuple_image_semisimple :
    G.weylTuple S '' (D.semisimple (D.orbital a.orbitalClass)).val =
      {localizePolynomial F S a.polynomial} := by
  rw [a.semisimple_orbital D]
  change G.weylTuple S '' Z.orbit (Z.domain S) (G.indices S a.i) (G.rationalAt S a.i a.s) = _
  rw [Z.weylTuple_image_orbit, G.weylTuple_rationalAt]
  rfl

theorem admissibleΓ_iff : D.admissibleΓ (D.orbital a.orbitalClass) ↔
    Admissible F S {localizePolynomial F S a.polynomial} := by
  unfold DistributionBasis.admissibleΓ GlobalKGroup.AdmissibleSet
  rw [a.weylTuple_image_semisimple D]

theorem admissibleΓ_iff_unit : D.admissibleΓ (D.orbital a.orbitalClass) ↔
    (IntegralOutside F S a.polynomial →
      UnitOutside F S (weylDiscriminant (G.component a.i).reductive a.s)) := by
  rw [a.admissibleΓ_iff D, admissible_singleton_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨a.arch, (weylPolynomial_monic _ _).ne_zero, h⟩⟩

end Descent.RationalOrbit
end Langlands.Stabilization.Geometric
