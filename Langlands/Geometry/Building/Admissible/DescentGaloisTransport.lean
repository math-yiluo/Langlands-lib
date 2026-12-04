import Langlands.Geometry.Building.ConjugateApartmentGaloisComparison
import Langlands.Geometry.Building.GaloisTranslationAction
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-!
# Coefficient transport of chart-torus squares

For homomorphisms `i : C → G`, `j : C' → H`, `f : G → H` of group schemes, points `g` of `G`
and `h` of `H`, and a homomorphism `φ : C → C'` of commutative group schemes, the *chart-torus
square* is the identity `i ≫ inn(g) ≫ f = φ ≫ j ≫ inn(h)`. It is the condition
`IsChartTorusMap` in the definition of admissible maps of buildings (KP Definition 14.0.1).

This file shows that chart-torus squares are preserved by transport along isomorphisms
(`IsChartSquare.transport`), by base change (`IsChartSquare.baseChange`), and by the canonical
descent identifications along a base endomorphism `a` with `a ≫ b = b`
(`IsChartSquare.baseChange_descent`, `IsChartSquare.baseChange_descent_of_eq`). For a field
extension `K/k`, `σ ∈ Aut_k(K)` and groups, tori and maps defined over `k`, the coefficient
conjugates `σ(g)`, `σ(h)` therefore make the square commute with the Galois transport
`galoisHomTransport σ φ` of `φ` (`IsChartSquare.galois`). Finally, the transported
homomorphism acts on real cocharacter spaces as the conjugate of `φ` by the Galois actions
(`cocharacterMapReal_galoisHomTransport`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

section Square

variable {B : Scheme.{u}} {C C' C₂ C₂' : CommGroupScheme B} {G H G₂ H₂ : GroupScheme B}

/-- The chart-torus square `i ≫ inn(g) ≫ f = φ ≫ j ≫ inn(h)`: conjugation by `g` followed by
`f` carries the subgroup `i` into the conjugate of the subgroup `j` by `h`, through `φ`. -/
def IsChartSquare (i : C.toGrp ⟶ G) (j : C'.toGrp ⟶ H) (f : G ⟶ H) (g : Over.mk (𝟙 B) ⟶ G.X)
    (h : Over.mk (𝟙 B) ⟶ H.X) (φ : C ⟶ C') : Prop :=
  i ≫ (G.innerIso g).hom ≫ f = CommGroupScheme.groupHom φ ≫ j ≫ (H.innerIso h).hom

/-- Chart-torus squares only depend on the points and the torus map through their values. -/
theorem IsChartSquare.of_eq {i : C.toGrp ⟶ G} {j : C'.toGrp ⟶ H} {f : G ⟶ H}
    {g g' : Over.mk (𝟙 B) ⟶ G.X} {h h' : Over.mk (𝟙 B) ⟶ H.X} {φ φ' : C ⟶ C'}
    (hs : IsChartSquare i j f g h φ) (hg : g' = g) (hh : h' = h) (hφ : φ' = φ) :
    IsChartSquare i j f g' h' φ' := by
  cases hg
  cases hh
  cases hφ
  exact hs

/-- Chart-torus squares are transported along isomorphisms of all four groups that are
compatible with the maps. -/
theorem IsChartSquare.transport {i : C.toGrp ⟶ G} {j : C'.toGrp ⟶ H} {f : G ⟶ H}
    {g : Over.mk (𝟙 B) ⟶ G.X} {h : Over.mk (𝟙 B) ⟶ H.X} {φ : C ⟶ C'}
    (hsq : IsChartSquare i j f g h φ)
    (i₂ : C₂.toGrp ⟶ G₂) (j₂ : C₂'.toGrp ⟶ H₂) (f₂ : G₂ ⟶ H₂)
    (e : C ≅ C₂) (e' : C' ≅ C₂') (FG : G ≅ G₂) (FH : H ≅ H₂)
    (hi : i ≫ FG.hom = CommGroupScheme.groupHom e.hom ≫ i₂)
    (hj : j ≫ FH.hom = CommGroupScheme.groupHom e'.hom ≫ j₂)
    (hf : f ≫ FH.hom = FG.hom ≫ f₂) :
    IsChartSquare i₂ j₂ f₂ (g ≫ FG.hom.hom.hom) (h ≫ FH.hom.hom.hom) (e.inv ≫ φ ≫ e'.hom) := by
  have hi₂ : i₂ = CommGroupScheme.groupHom e.inv ≫ i ≫ FG.hom := by
    rw [hi]
    change i₂ = CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ i₂
    rw [Iso.inv_hom_id]
    exact (Category.id_comp i₂).symm
  unfold IsChartSquare
  rw [hi₂]
  calc (CommGroupScheme.groupHom e.inv ≫ i ≫ FG.hom) ≫
        (G₂.innerIso (g ≫ FG.hom.hom.hom)).hom ≫ f₂
      = CommGroupScheme.groupHom e.inv ≫ i ≫ (G.innerIso g).hom ≫ FG.hom ≫ f₂ := by
        rw [Category.assoc, Category.assoc, reassoc_of% (innerIso_hom_comp FG.hom g)]
    _ = CommGroupScheme.groupHom e.inv ≫ (i ≫ (G.innerIso g).hom ≫ f) ≫ FH.hom := by
        rw [← hf]; simp only [Category.assoc]
    _ = CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom φ ≫ j ≫
          (H.innerIso h).hom ≫ FH.hom := by
        rw [hsq]; simp only [Category.assoc]
    _ = CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom φ ≫ (j ≫ FH.hom) ≫
          (H₂.innerIso (h ≫ FH.hom.hom.hom)).hom := by
        rw [innerIso_hom_comp FH.hom h]; simp only [Category.assoc]
    _ = _ := by
        rw [hj]; simp only [Category.assoc]; rfl

/-- Chart-torus squares are preserved by base change, with the pulled-back points. -/
theorem IsChartSquare.baseChange {S : Scheme.{u}} (c : S ⟶ B) {i : C.toGrp ⟶ G}
    {j : C'.toGrp ⟶ H} {f : G ⟶ H} {g : Over.mk (𝟙 B) ⟶ G.X} {h : Over.mk (𝟙 B) ⟶ H.X}
    {φ : C ⟶ C'} (hsq : IsChartSquare i j f g h φ) :
    IsChartSquare (C := (CommGroupScheme.baseChange c).obj C)
      (C' := (CommGroupScheme.baseChange c).obj C')
      ((GroupScheme.baseChange c).map i) ((GroupScheme.baseChange c).map j)
      ((GroupScheme.baseChange c).map f) (baseChangeBasePoint c G g)
      (baseChangeBasePoint c H h) ((CommGroupScheme.baseChange c).map φ) := by
  have h1 := congrArg (fun m => (GroupScheme.baseChange c).map m) hsq
  change _ = (GroupScheme.baseChange c).map (CommGroupScheme.groupHom φ) ≫ _
  simpa only [Functor.map_comp, baseChange_innerIso_hom] using h1

end Square

section Descent

variable {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
  {T T' : CommGroupScheme B} {G H : GroupScheme B}

/-- Chart-torus squares between base changes are preserved by the canonical descent
transport along a base endomorphism `a` over `B`. -/
theorem IsChartSquare.baseChange_descent (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ H) (f : G ⟶ H)
    {g : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X}
    {h : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj H).X}
    {φ : (CommGroupScheme.baseChange b).obj T ⟶ (CommGroupScheme.baseChange b).obj T'}
    (hsq : IsChartSquare (C := (CommGroupScheme.baseChange b).obj T)
      (C' := (CommGroupScheme.baseChange b).obj T') ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f) g h φ) :
    IsChartSquare (C := (CommGroupScheme.baseChange b).obj T)
      (C' := (CommGroupScheme.baseChange b).obj T') ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f)
      (baseChangeBasePoint a ((GroupScheme.baseChange b).obj G) g ≫
        (descentBaseChangeIso b a ha G).hom.hom.hom)
      (baseChangeBasePoint a ((GroupScheme.baseChange b).obj H) h ≫
        (descentBaseChangeIso b a ha H).hom.hom.hom)
      ((CommGroupScheme.descentBaseChangeIso b a ha T).inv ≫
        (CommGroupScheme.baseChange a).map φ ≫
        (CommGroupScheme.descentBaseChangeIso b a ha T').hom) :=
  (hsq.baseChange a).transport _ _ _
    (CommGroupScheme.descentBaseChangeIso b a ha T)
    (CommGroupScheme.descentBaseChangeIso b a ha T')
    (descentBaseChangeIso b a ha G) (descentBaseChangeIso b a ha H)
    (descentBaseChangeIso_naturality b a ha i) (descentBaseChangeIso_naturality b a ha j)
    (descentBaseChangeIso_naturality b a ha f)

/-- The descent transport of a chart-torus square, with identified target points. -/
theorem IsChartSquare.baseChange_descent_of_eq (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ H)
    (f : G ⟶ H)
    {g g' : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X}
    {h h' : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj H).X}
    {φ : (CommGroupScheme.baseChange b).obj T ⟶ (CommGroupScheme.baseChange b).obj T'}
    (hsq : IsChartSquare (C := (CommGroupScheme.baseChange b).obj T)
      (C' := (CommGroupScheme.baseChange b).obj T') ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f) g h φ)
    (hg : g' = baseChangeBasePoint a ((GroupScheme.baseChange b).obj G) g ≫
      (descentBaseChangeIso b a ha G).hom.hom.hom)
    (hh : h' = baseChangeBasePoint a ((GroupScheme.baseChange b).obj H) h ≫
      (descentBaseChangeIso b a ha H).hom.hom.hom) :
    IsChartSquare (C := (CommGroupScheme.baseChange b).obj T)
      (C' := (CommGroupScheme.baseChange b).obj T') ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f) g' h'
      ((CommGroupScheme.descentBaseChangeIso b a ha T).inv ≫
        (CommGroupScheme.baseChange a).map φ ≫
        (CommGroupScheme.descentBaseChangeIso b a ha T').hom) :=
  (hsq.baseChange_descent b a ha i j f).of_eq hg hh rfl

end Descent

section Galois

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T'_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T'

/-- The Galois transport of a homomorphism, written with the commutative-group descent
identifications. -/
theorem galoisHomTransport_eq_descent (σ : K ≃ₐ[k] K) (φ : T_K ⟶ T'_K) :
    galoisHomTransport σ φ =
      (CommGroupScheme.descentBaseChangeIso b (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) T).inv ≫
        (CommGroupScheme.baseChange (galoisBaseMap k K σ)).map φ ≫
        (CommGroupScheme.descentBaseChangeIso b (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) T').hom :=
  rfl

/-- **Coefficient transport of a chart-torus square.** If
`i_K ≫ inn(g) ≫ f_K = φ ≫ j_K ≫ inn(h)` for maps `i`, `j`, `f` defined over `k`, then the
same square commutes for the coefficient conjugates `σ(g)`, `σ(h)` and the Galois transport
`galoisHomTransport σ φ`. -/
theorem IsChartSquare.galois (σ : K ≃ₐ[k] K) (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ H)
    (f : G ⟶ H) {g : rationalPoints (baseChanged k K G)}
    {h : rationalPoints (baseChanged k K H)} {φ : T_K ⟶ T'_K}
    (hsq : IsChartSquare (C := T_K) (C' := T'_K) ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f) g h φ) :
    IsChartSquare (C := T_K) (C' := T'_K) ((GroupScheme.baseChange b).map i)
      ((GroupScheme.baseChange b).map j) ((GroupScheme.baseChange b).map f)
      (rationalConjugate k K G σ g) (rationalConjugate k K H σ h)
      (galoisHomTransport σ φ) :=
  hsq.baseChange_descent_of_eq b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) i j f
    (rationalConjugate_eq_baseChange_descent (G := G) k K σ g)
    (rationalConjugate_eq_baseChange_descent (G := H) k K σ h)

/-- Galois transport of homomorphisms is compatible with the Galois action on cocharacters. -/
theorem galoisRepresentation_comp_galoisHomTransport (σ : K ≃ₐ[k] K) (φ : T_K ⟶ T'_K)
    (ν : cocharacterLattice T_K) :
    cocharacterLattice.galoisRepresentation k K T σ ν ≫ galoisHomTransport σ φ =
      cocharacterLattice.galoisRepresentation k K T' σ (ν ≫ φ) := by
  change Additive.ofMul
      (transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) T.toGrp
          (CommGroupScheme.groupHom ν) ≫
        (descentBaseChangeIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) T.toGrp).inv ≫
        (GroupScheme.baseChange (galoisBaseMap k K σ)).map (CommGroupScheme.groupHom φ) ≫
        (descentBaseChangeIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) T'.toGrp).hom) =
    Additive.ofMul (transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
      T'.toGrp (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom φ))
  simp only [transportCocharacter, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

/-- On real cocharacter spaces, the Galois transport of `φ` is the conjugate of the map
induced by `φ` by the Galois actions. -/
theorem cocharacterMapReal_galoisHomTransport (σ : K ≃ₐ[k] K) (φ : T_K ⟶ T'_K)
    (v : V T_K) :
    cocharacterMapReal (galoisHomTransport σ φ) (galoisCocharacterAction k K T σ v) =
      galoisCocharacterAction k K T' σ (cocharacterMapReal φ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r ν =>
    rw [galoisCocharacterAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul,
      galoisCocharacterAction_tmul, galoisRepresentation_comp_galoisHomTransport]
  | add v w hv hw => simp only [map_add, hv, hw]

end Galois

end Langlands.Geometry.Building
