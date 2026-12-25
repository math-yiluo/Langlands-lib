import Langlands.Stabilization.Geometric.WeylConstancy
import Langlands.Stabilization.Geometric.WeylGeometryProof
import Langlands.Stabilization.Geometric.WeylBaseChange
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.LocalGroupIsoBorelRefinement

/-! # Comparison of the Weyl polynomials over a stable semisimple part -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

section Frame

variable {k : Type u} [Field k] [CharZero k]

set_option backward.isDefEq.respectTransparency false in
private theorem extend_cover (C : Component k) (x : C.points) :
    let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
      Over.homMk (barSpec k).hom
    LocalGroupIso.coverPointsEquiv C.G (𝟙 (barSpec k))
      (rationalExtend k (AlgebraicClosure k) C.G x) = a ≫ x := by
  dsimp only
  apply Over.OverMorphism.ext
  rw [LocalGroupIso.coverPointsEquiv_left]
  exact rationalExtend_fst k (AlgebraicClosure k) C.G x

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem MultipleGroup.GeometricallyConjugate.weylPolynomial_eq
    {M : MultipleGroup k} {i j : M.Index}
    {x : (M.component i).points} {y : (M.component j).points}
    (h : M.GeometricallyConjugate (i := i) (j := j) x y) :
    weylPolynomial (M.component i).reductive x = weylPolynomial (M.component j).reductive y := by
  obtain ⟨f, hf, _⟩ := M.isClass
  let C := M.component i
  let D := M.component j
  let E := (f.ψ i j).toBaseChangeIso
  let X := rationalExtend k (AlgebraicClosure k) C.G x
  let Y := rationalExtend k (AlgebraicClosure k) D.G y
  let e : rationalPoints (baseChanged k (AlgebraicClosure k) C.G) ≃* (barSpec k ⟶ C.G.X) :=
    LocalGroupIso.coverPointsEquiv C.G (𝟙 (barSpec k))
  have hY : e (rationalPoints.map E.hom Y) =
      (f.ψ i j).toFun (𝟙 _) (LocalGroupIso.coverPointsEquiv D.G (𝟙 (barSpec k)) Y) := by
    have he := (f.ψ i j).toBaseChangeIso_coverPoints (𝟙 (barSpec k))
      (LocalGroupIso.coverPointsEquiv D.G (𝟙 (barSpec k)) Y)
    rw [MulEquiv.symm_apply_apply] at he
    exact he
  have hconj : IsConj (e X) (e (rationalPoints.map E.hom Y)) := by
    erw [hY, extend_cover C x, extend_cover D y]
    exact h f hf
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have heq : e.symm g * X * (e.symm g)⁻¹ = rationalPoints.map E.hom Y := by
    apply e.injective
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
    exact hg
  have hr : IsConnectedReductive (baseChanged k (AlgebraicClosure k) C.G) :=
    C.reductive.baseChange_toAlgebraicClosure
  apply Polynomial.map_injective (algebraMap k (AlgebraicClosure k))
    (algebraMap k (AlgebraicClosure k)).injective
  have hx : weylPolynomial hr X =
      (weylPolynomial C.reductive x).map (algebraMap k (AlgebraicClosure k)) :=
    weylPolynomial_localize C.reductive hr (Iso.refl _) x
  rw [← hx, ← weylPolynomial_localize D.reductive hr E y]
  change weylPolynomial hr X = weylPolynomial hr (rationalPoints.map E.hom Y)
  rw [← heq, weylPolynomial_conj]

end Frame

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

private theorem same_class {s : ζ.SS S} {x y : G.Points S}
    (hx : x ∈ s.val) (hy : y ∈ s.val) : G.weylTuple S x = G.weylTuple S y := by
  obtain ⟨j, z, he, _⟩ := s.property
  rw [he] at hx hy
  exact (GlobalCentralTorus.weylTuple_of_mem_orbit hx).trans
    (GlobalCentralTorus.weylTuple_of_mem_orbit hy).symm

private theorem same_part {s t : ζ.SS S} (h : t ∈ ζ.stablePart S s)
    {x y : G.Points S} (hx : x ∈ s.val) (hy : y ∈ t.val) :
    G.weylTuple S x = G.weylTuple S y := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine (same_class hx ha).trans (Eq.trans ?_ (same_class hb hy))
  funext v
  exact congrArg (fun p : Polynomial (AtPlace F v.val) => p.map (AtPlace.equiv F v.val).toRingHom)
    (hab v).weylPolynomial_eq

theorem GlobalCentralTorus.Character.weylConstant (ζ : Z.Character) (S : Finset (Place F)) :
    ζ.WeylConstant S := by
  rintro ⟨_, r, rfl⟩ s hs x hx y ⟨t, ht, c, hc, hy⟩
  -- `w` is the representative of the orbit of `y`, and `ws` is its semisimple part.
  obtain ⟨j, w, ws, rfl, he, hu⟩ := hc
  have hm : (⟨j, ws.val⟩ : G.Points S) ∈ t.val := by
    rw [he]
    exact Z.mem_orbit _ _ _
  obtain ⟨l, a, ha, _⟩ := r.property
  have ha' : (⟨l, a.val⟩ : G.Points S) ∈ r.val := by
    rw [ha]
    exact Z.mem_orbit _ _ _
  refine (same_part hs ha' hx).symm.trans ((same_part ht ha' hm).trans ?_)
  rw [GlobalCentralTorus.weylTuple_of_mem_orbit hy]
  funext v
  exact congrArg (fun p : Polynomial (AtPlace F v.val) => p.map (AtPlace.equiv F v.val).toRingHom)
    (((G.localGroup v.val).component (j v)).weylPolynomial_semisimplePart (hu v)).symm

theorem weylConstancy : WeylConstancyStatement.{u} := by
  constructor
  · intro _ _ _ _ _ _ _ _ h
    exact h.weylPolynomial_eq
  · intro _ _ _ _ _ χ S
    exact χ.weylConstant S

end Langlands.Stabilization.Geometric
