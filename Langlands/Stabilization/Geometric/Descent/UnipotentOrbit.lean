import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # Rational unipotent orbits with central character -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Polynomial

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

section Field

variable {k : Type u} [Field k] {Q : GroupScheme (Spec (CommRingCat.of k))}

private theorem charpoly_zero_trailing (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] :
    (LinearMap.charpoly (0 : Module.End k V)).trailingCoeff = 1 := by
  rw [LinearMap.charpoly_zero, trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]

theorem weylDiscriminant_one (hQ : IsConnectedReductive Q) : weylDiscriminant hQ 1 = 1 := by
  let := hQ.isAffineHom
  let := hQ.smooth
  have he : adjoint Q k (toUnit _ ≫ (1 : rationalPoints Q)) = 1 := by
    rw [MonObj.comp_one, map_one]
  unfold weylDiscriminant weylPolynomial
  rw [he]
  dsimp only
  rw [sub_self]
  exact charpoly_zero_trailing k (Additive (lieKernel Q k))

theorem Component.Unipotent.hasSemisimplePart_one [CharZero k] {C : Component k} {x : C.points}
    (hx : C.Unipotent x) : C.HasSemisimplePart x 1 := by
  refine ⟨?_, x, hx, Commute.one_left x, (one_mul x).symm⟩
  intro n ρ
  unfold Lie.IsGeometricallySemisimpleMatrix
  rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.map_one, Matrix.toLin'_one]
  · exact Module.End.isSemisimple_id
  · exact map_zero _
  · exact map_one _

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

theorem GlobalCentralTorus.embedAt_injective (Z : GlobalCentralTorus G)
    (S : Finset (Place F)) (j : G.Indices S) : Function.Injective (Z.embedAt S j) := by
  intro x y h
  funext v
  let f := (Z.localTorus v.val).embed (j v)
  let : Mono f.hom.hom := IsClosedSubgroup.mono_overHom ((Z.localTorus v.val).closed _)
  exact (cancel_mono f.hom.hom).mp (congrFun h v)

theorem GlobalKGroup.boundedOutside_one (G : GlobalKGroup F) (i : G.Index)
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S) : G.BoundedOutside S i 1 := by
  rintro (w | v) hv
  · exact (hv (hS w)).elim
  · refine ⟨G.integral v _, (G.compactOpen v _).1, ?_⟩
    rw [map_one]
    exact Subgroup.one_mem _

namespace Descent.RationalOrbit

/-- Rational unipotent element giving an orbital class for any central character. -/
def ofUnipotent (ζ : Z.Character) (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x)
    (hl : ∀ v : S, ((G.localGroup v.val).component (G.indices S i v)).Unipotent
      (G.rationalAt S i x v)) (hb : G.BoundedOutside S i x) : RationalOrbit ζ S where
  arch := hS
  i := i
  x := x
  s := 1
  jordan := hx.hasSemisimplePart_one
  atPlaces v := by
    rw [map_one]
    exact (hl v).hasSemisimplePart_one
  bounded := hb
  boundedSS := G.boundedOutside_one i hS
  stabilizer := by
    rintro z ⟨h, hz⟩
    rw [map_one, mul_one, map_one] at hz
    have he : z = 1 := Z.embedAt_injective S (G.indices S i) (hz.trans (map_one _).symm)
    rw [he, map_one]

variable (a : RationalOrbit ζ S) {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

theorem admissibleΓ_of_one (hs : a.s = 1) : D.admissibleΓ (D.orbital a.orbitalClass) := by
  apply (a.admissibleΓ_iff_unit D).mpr
  intro _ v _
  rw [hs, weylDiscriminant_one, map_one]

/-- The unipotent distribution in the normalization of the supplied orbital basis. -/
def unipotentDistribution (hs : a.s = 1) : D.Dunip :=
  ⟨D.invariant (D.orbital a.orbitalClass), D.invariant_mem_Dunip (a.mem_Γunip_of_one D hs)⟩

theorem unipotentDistribution_ne_zero (hs : a.s = 1) : a.unipotentDistribution D hs ≠ 0 := by
  intro he
  exact D.invariant_ne_zero _ (congrArg Subtype.val he)

theorem unipotentDistribution_eq (hs : a.s = 1) :
    (a.unipotentDistribution D hs).val =
      D.invariantUnip ⟨D.orbital a.orbitalClass, a.mem_Γunip_of_one D hs⟩ := rfl

end Descent.RationalOrbit
end Langlands.Stabilization.Geometric
