import Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import WeilConjectures.SixFunctors.NearbyCycles.Exchange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence

/-!
# Descent data of derived pullbacks at a point

Let `q : C ⟶ X` be fixed by an endomorphism `m` of `C` (`m ≫ q = q`), let `i : Z ⟶ C` with an
endomorphism `s` of `Z` such that `i ≫ m = s ≫ i`, and let `W₀` be a complex on `B` whose
pullback along `q` and `c : X ⟶ B` is trivialized by `t`. The composition isomorphism along
`m ≫ q = q` and the pullback comparison of the square `i ≫ m = s ≫ i` give an endomorphism of the
unit on `Z`: this is the shape of `specialBaseLineActionScalar` on the special fibre of a strict
chart. This module computes that endomorphism after pulling it back to a point `x` of `Z` over
which `s` lifts to an endomorphism `τ` (`x ≫ s = τ ≫ x`): it is the scalar
`pullbackTransportScalar` of `τ` on the pullback of `W₀` along the composite `a` of `x`, `i`,
`q`, `c`, for a suitable trivialization (`exists_point_actionScalar_core`). Combined with
`PointUnitScalarStatement`, a degree-zero scalar for every trivialization of that pullback then
gives the scalar on every stalk cohomology module of every complex
(`homology_point_descent_eq_smul`).

All identifications of composites of derived pullbacks are first proved in abstract categories
(section `Abstract`) and then instantiated; the pullback comparisons and unit comparisons enter as
variables under their defining equations, so that instantiations are syntactic matches.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

namespace UnramifiedStrictLine

section Abstract

variable {C : Type*} [Category C]

/-- Two factorizations of the same isomorphism have equal inverses. -/
theorem inv_comp_inv_eq {X Y Z W : C} (α : X ≅ Y) (β : Y ≅ Z) (γ : X ≅ W) (δ : W ≅ Z)
    (h : α.hom ≫ β.hom = γ.hom ≫ δ.hom) : β.inv ≫ α.inv = δ.inv ≫ γ.inv :=
  congrArg Iso.inv (Iso.ext h : α ≪≫ β = γ ≪≫ δ)

/-- Cancelling a composite `e₁ ≫ e₂ = 𝟙` between two factorizations. -/
theorem comp_eq_of_eq_comp {X Y Z W : C} {a : X ⟶ Z} {e₁ : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ W}
    {e₂ : Y ⟶ X} {d : X ⟶ W} (ha : a = e₁ ≫ b) (hb : b ≫ c = e₂ ≫ d) (he : e₁ ≫ e₂ = 𝟙 X) :
    a ≫ c = d := by
  rw [ha, Category.assoc, hb, ← Category.assoc, he, Category.id_comp]

/-- Moving a right inverse `a'` of `a` across an equation `k ≫ a = j`. -/
theorem eq_comp_of_comp_eq {X Y Z : C} {k : X ⟶ Y} {a : Y ⟶ Z} {a' : Z ⟶ Y} {j : X ⟶ Z}
    (e : k ≫ a = j) (h : a ≫ a' = 𝟙 Y) : k = j ≫ a' := by
  rw [← e, Category.assoc, h, Category.comp_id]

/-- Replacing a descent datum `k` by `(F.map a ≫ k') ≫ a'` inside the composite
`u ≫ F.map Ti ≫ k ≫ Th`. -/
theorem descent_transport (F : C ⥤ C) {U E E' : C} (u : U ⟶ F.obj U) (Ti : U ⟶ E)
    (Th : E ⟶ U) (k : F.obj E ⟶ E) (k' : F.obj E' ⟶ E') (a : E ⟶ E') (a' : E' ⟶ E)
    (key : k = (F.map a ≫ k') ≫ a') :
    u ≫ F.map Ti ≫ k ≫ Th = u ≫ F.map (Ti ≫ a) ≫ k' ≫ a' ≫ Th := by
  rw [key, F.map_comp]
  simp only [Category.assoc]

/-- The descent datum of a pullback, pulled back along a square: abstract form of
`pullbackSquareComparison_comp_compOfEq`. -/
theorem descent_square {D₀ D₁ D₂ : Type*} [Category D₀] [Category D₁] [Category D₂]
    (La : D₀ ⥤ D₁) (Ly : D₁ ⥤ D₂) (Lm : D₁ ⥤ D₁) (Lm' : D₂ ⥤ D₂) (Lm'y : D₁ ⥤ D₂)
    (Lya : D₀ ⥤ D₂) (Ψ : Ly ⋙ Lm' ≅ Lm ⋙ Ly) (c₁ : Lm'y ≅ Ly ⋙ Lm') (c₂ : Lm'y ≅ Lm ⋙ Ly)
    (c₃ : Lya ≅ La ⋙ Lm'y) (c₄ : Lya ≅ La ⋙ Ly) (c₅ : Lya ≅ Lya ⋙ Lm') (c₆ : La ≅ La ⋙ Lm)
    (V : D₀)
    (hψ : Ψ.hom.app (La.obj V) = c₁.inv.app (La.obj V) ≫ c₂.hom.app (La.obj V))
    (e₁ : c₁.inv.app (La.obj V) ≫ c₃.inv.app V = Lm'.map (c₄.inv.app V) ≫ c₅.inv.app V)
    (e₂ : c₃.hom.app V ≫ c₂.hom.app (La.obj V) = c₄.hom.app V ≫ Ly.map (c₆.hom.app V)) :
    Ψ.hom.app (La.obj V) ≫ Ly.map (c₆.inv.app V) =
      Lm'.map (c₄.inv.app V) ≫ c₅.inv.app V ≫ c₄.hom.app V := by
  have h₂ : c₂.hom.app (La.obj V) = c₃.inv.app V ≫ c₄.hom.app V ≫ Ly.map (c₆.hom.app V) := by
    rw [← e₂, Iso.inv_hom_id_app_assoc]
  rw [hψ, h₂, ← reassoc_of% e₁]
  simp only [Category.assoc, ← Ly.map_comp, Iso.hom_inv_id_app, Ly.map_id, Functor.comp_obj,
    Category.comp_id]

/-- The scalar of a descent datum pulled back to a point: abstract form of
`exists_rationalPoint_actionScalar`. -/
theorem descent_pullback {D E X Y : Type*} {_ : Category D} {_ : Category E} {_ : Category X}
    {_ : Category Y} (Lx : D ⥤ E) (Ls : D ⥤ D) (Lτ : E ⥤ E) (Li : X ⥤ D) (P : Y ⥤ X) (G : Y ⥤ D)
    (H : Y ⥤ E) (Ψ : Lx ⋙ Lτ ⟶ Ls ⋙ Lx) (α : G ≅ P ⋙ Li) (β : H ≅ G ⋙ Lx) (γ : G ≅ G ⋙ Ls)
    (δ : H ≅ H ⋙ Lτ) {UZ : D} {U₀ : X} {UP : E} (B : Y)
    (εx : UP ≅ Lx.obj UZ) (εs : UZ ≅ Ls.obj UZ) (ετ : UP ≅ Lτ.obj UP) (εi : UZ ≅ Li.obj U₀)
    (t : P.obj B ≅ U₀) (d : Ls.obj (Li.obj (P.obj B)) ⟶ Li.obj (P.obj B))
    (hd : d = Ls.map (α.inv.app B) ≫ γ.inv.app B ≫ α.hom.app B)
    (hk : Ψ.app (G.obj B) ≫ Lx.map (γ.inv.app B) =
      Lτ.map (β.inv.app B) ≫ δ.inv.app B ≫ β.hom.app B)
    (hu : εx.hom ≫ Lx.map εs.hom = ετ.hom ≫ Lτ.map εx.hom ≫ Ψ.app UZ) :
    εx.hom ≫ Lx.map (εs.hom ≫ Ls.map (εi.hom ≫ Li.map t.inv) ≫ d ≫ Li.map t.hom ≫ εi.inv) ≫
        εx.inv =
      ετ.hom ≫ Lτ.map (β.app B ≪≫ Lx.mapIso (α.app B) ≪≫ Lx.mapIso (Li.mapIso t ≪≫ εi.symm) ≪≫
          εx.symm).inv ≫ δ.inv.app B ≫
        (β.app B ≪≫ Lx.mapIso (α.app B) ≪≫ Lx.mapIso (Li.mapIso t ≪≫ εi.symm) ≪≫ εx.symm).hom := by
  subst hd
  have n₁ := Ψ.naturality (εi.hom ≫ Li.map t.inv)
  have n₂ := Ψ.naturality (α.inv.app B)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp, Category.assoc] at n₁ n₂
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Functor.map_comp, Functor.comp_obj,
    Category.assoc]
  rw [reassoc_of% hu, ← reassoc_of% n₁, ← reassoc_of% n₂, reassoc_of% hk]

/-- The unit comparisons along a square, given the formula of the comparison `ψ` on the unit
through the unit isomorphisms `Ux`, `Us`, `Uτ`. -/
theorem unit_square_iso {D E : Type*} {_ : Category D} {_ : Category E} (Lx : D ⥤ E)
    (Ls : D ⥤ D) (Lτ : E ⥤ E) {UZ : D} {UP : E} (Ux : Lx.obj UZ ≅ UP) (Us : Ls.obj UZ ≅ UZ)
    (Uτ : Lτ.obj UP ≅ UP) (ψ : Lτ.obj (Lx.obj UZ) ⟶ Lx.obj (Ls.obj UZ))
    (hψ : ψ = Lτ.map Ux.hom ≫ Uτ.hom ≫ Ux.inv ≫ Lx.map Us.inv) :
    Ux.symm.hom ≫ Lx.map Us.symm.hom = Uτ.symm.hom ≫ Lτ.map Ux.symm.hom ≫ ψ := by
  rw [hψ, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ← Lτ.map_comp_assoc, Iso.inv_hom_id,
    Lτ.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- If `Hq ≅ F ⋙ P` and `Hq ≅ K ⋙ G` with `G` monoidal, a trivialization of `K.obj W` gives
one of `P.obj (F.obj W)`. -/
theorem nonempty_iso_unit {E E' M N : Type*} [Category E] [Category E'] [Category M]
    [Category N] [MonoidalCategory E'] [MonoidalCategory N] (F : E ⥤ M) (P : M ⥤ N)
    (K : E ⥤ E') (G : E' ⥤ N) [G.Monoidal] (Hq : E ⥤ N) (α : Hq ≅ F ⋙ P) (β : Hq ≅ K ⋙ G)
    (W : E) (T : K.obj W ≅ 𝟙_ E') : Nonempty (P.obj (F.obj W) ≅ 𝟙_ N) :=
  ⟨(α.app W).symm ≪≫ β.app W ≪≫ G.mapIso T ≪≫ (Functor.Monoidal.εIso G).symm⟩

/-- A monoidal functor sends the right-unit conjugate `ρ⁻¹ ≫ X ◁ S ≫ ρ` of an endomorphism `S`
of the unit to the right-unit conjugate of `ε ≫ F.map S ≫ ε⁻¹`. -/
theorem map_rightUnitor_conj {D E : Type*} [Category D] [MonoidalCategory D] [Category E]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] (X : D) (S : 𝟙_ D ⟶ 𝟙_ D) :
    F.map ((ρ_ X).inv ≫ X ◁ S ≫ (ρ_ X).hom) =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ ((Functor.Monoidal.εIso F).hom ≫ F.map S ≫
        (Functor.Monoidal.εIso F).inv) ≫ (ρ_ (F.obj X)).hom := by
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.εIso_hom,
    Functor.Monoidal.εIso_inv, MonoidalCategory.whiskerLeft_comp]

end Abstract

section Coherence

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X))

/-- Associativity of the inverse composition isomorphisms of derived pullbacks. -/
theorem compOfEq_assoc_inv {A B C D : Scheme.{u}} {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ D}
    {pq : A ⟶ C} {qr : B ⟶ D} {pqr : A ⟶ D} (h₁ : p ≫ q = pq) (h₂ : q ≫ r = qr)
    (h₃ : pq ≫ r = pqr) (h₄ : p ≫ qr = pqr) (K : 𝔻(D)) :
    (leftDerivedUpperStarCompOfEq Λ h₁).inv.app (L((r)^*⟦Λ⟧).obj K) ≫
        (leftDerivedUpperStarCompOfEq Λ h₃).inv.app K =
      L((p)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h₂).inv.app K) ≫
        (leftDerivedUpperStarCompOfEq Λ h₄).inv.app K :=
  inv_comp_inv_eq ((leftDerivedUpperStarCompOfEq Λ h₃).app K)
    ((leftDerivedUpperStarCompOfEq Λ h₁).app (L((r)^*⟦Λ⟧).obj K))
    ((leftDerivedUpperStarCompOfEq Λ h₄).app K)
    (L((p)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarCompOfEq Λ h₂).app K))
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ h₁ h₂ h₃ h₄ K)

/-- The pullback comparison of a square `g' ≫ p = p' ≫ g` through the composition
isomorphisms of `p' ≫ g` and, along the square, of `g' ≫ p`. -/
theorem pullbackSquareComparison_hom_app_eq {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y}
    {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' p' p g) (K : 𝔻(Y)) :
    (pullbackSquareComparison Λ sq).hom.app K =
      (leftDerivedUpperStarComp Λ p' g).inv.app K ≫
        (leftDerivedUpperStarCompOfEq Λ sq.w).hom.app K :=
  (Iso.comp_inv_eq ((leftDerivedUpperStarCompOfEq Λ sq.w).app K)).mp
    (pullbackSquareComparison_hom_app_comp_compOfEq_inv Λ sq sq.w K)

section Transport

variable {A B : Scheme.{u}} {a : A ⟶ B} {m : A ⟶ A} (h : m ≫ a = a)

/-- Transport along a factorization of the base map: for `V = Lc^* V₀`, the descent datum of `a`
carried to the unit by `T` is that of `a ≫ c` carried to the unit by the composite of `T` with
the composition isomorphism, after any morphism `u` into `Lm^* 𝟙`. -/
theorem transport_comp {D : Scheme.{u}} {c : B ⟶ D} {ac : A ⟶ D}
    (hac : a ≫ c = ac) (h' : m ≫ ac = ac) {V₀ : 𝔻(D)} {U : 𝔻(A)} (w : U ⟶ L((m)^*⟦Λ⟧).obj U)
    (T : L((a)^*⟦Λ⟧).obj (L((c)^*⟦Λ⟧).obj V₀) ≅ U) :
    w ≫ L((m)^*⟦Λ⟧).map T.inv ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app _ ≫ T.hom =
      w ≫ L((m)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hac).app V₀ ≪≫ T).inv ≫
        (leftDerivedUpperStarCompOfEq Λ h').inv.app V₀ ≫
          ((leftDerivedUpperStarCompOfEq Λ hac).app V₀ ≪≫ T).hom :=
  descent_transport L((m)^*⟦Λ⟧) w T.inv T.hom _ _ _ _
    (eq_comp_of_comp_eq (compOfEq_assoc_inv Λ h hac hac h' V₀)
      ((leftDerivedUpperStarCompOfEq Λ hac).inv_hom_id_app V₀))

variable {A' : Scheme.{u}} {y : A' ⟶ A} {m' : A' ⟶ A'} (sq : CommSq y m' m y)
  {ya : A' ⟶ B} (hya : y ≫ a = ya) (h' : m' ≫ ya = ya) {V : 𝔻(B)}

/-- The descent datum of `a` pulled back along `y` is the descent datum of `y ≫ a`. -/
theorem pullbackSquareComparison_comp_compOfEq :
    (pullbackSquareComparison Λ sq).hom.app (L((a)^*⟦Λ⟧).obj V) ≫
        L((y)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h).inv.app V) =
      L((m')^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hya).inv.app V) ≫
        (leftDerivedUpperStarCompOfEq Λ h').inv.app V ≫
          (leftDerivedUpperStarCompOfEq Λ hya).hom.app V := by
  have h₃ : (m' ≫ y) ≫ a = ya := (Category.assoc _ _ _).trans ((congrArg (m' ≫ ·) hya).trans h')
  exact descent_square L((a)^*⟦Λ⟧) L((y)^*⟦Λ⟧) L((m)^*⟦Λ⟧) L((m')^*⟦Λ⟧) L((m' ≫ y)^*⟦Λ⟧)
    L((ya)^*⟦Λ⟧) (pullbackSquareComparison Λ sq)
    (leftDerivedUpperStarComp Λ m' y) (leftDerivedUpperStarCompOfEq Λ sq.w)
    (leftDerivedUpperStarCompOfEq Λ h₃) (leftDerivedUpperStarCompOfEq Λ hya)
    (leftDerivedUpperStarCompOfEq Λ h') (leftDerivedUpperStarCompOfEq Λ h) V
    (pullbackSquareComparison_hom_app_eq Λ sq _)
    (compOfEq_assoc_inv Λ (rfl : m' ≫ y = m' ≫ y) hya h₃ h' V)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ sq.w h h₃ hya V)

end Transport

section Point

variable {P Z C X B : Scheme.{u}} {x : P ⟶ Z} {τ : P ⟶ P} {s : Z ⟶ Z} {i : Z ⟶ C}
  {m : C ⟶ C} {q : C ⟶ X} {c : X ⟶ B} {a : P ⟶ B}

set_option maxHeartbeats 1000000 in
/-- The unit comparisons of the derived pullbacks along a square `x ≫ s = τ ≫ x`, with the
pullback comparison and the unit comparisons as variables under their defining equations. -/
theorem point_unit_square_core (sqx : CommSq x τ s x)
    (ψ : _) (hψ : ψ = pullbackSquareComparison Λ sqx)
    (εx : _) (hεx : εx = Functor.Monoidal.εIso L((x)^*⟦Λ⟧))
    (εs : _) (hεs : εs = Functor.Monoidal.εIso L((s)^*⟦Λ⟧))
    (ετ : _) (hετ : ετ = Functor.Monoidal.εIso L((τ)^*⟦Λ⟧)) :
    εx.hom ≫ L((x)^*⟦Λ⟧).map εs.hom = ετ.hom ≫ L((τ)^*⟦Λ⟧).map εx.hom ≫ ψ.hom.app _ := by
  obtain ⟨Ux, hUx⟩ : ∃ U, leftDerivedUpperStarUnitIso Λ x = U := ⟨_, rfl⟩
  obtain ⟨Us, hUs⟩ : ∃ U, leftDerivedUpperStarUnitIso Λ s = U := ⟨_, rfl⟩
  obtain ⟨Uτ, hUτ⟩ : ∃ U, leftDerivedUpperStarUnitIso Λ τ = U := ⟨_, rfl⟩
  have hψ' : ψ.hom.app _ =
      L((τ)^*⟦Λ⟧).map Ux.hom ≫ Uτ.hom ≫ Ux.inv ≫ L((x)^*⟦Λ⟧).map Us.inv := by
    subst hψ hUx hUs hUτ
    exact pullbackSquareComparison_hom_app_unit Λ sqx
  have ex : εx = Ux.symm := by subst hεx hUx; rfl
  have es : εs = Us.symm := by subst hεs hUs; rfl
  have eτ : ετ = Uτ.symm := by subst hετ hUτ; rfl
  subst ex es eτ
  exact unit_square_iso _ _ _ Ux Us Uτ _ hψ'

set_option maxHeartbeats 1000000 in
/-- The unit endomorphism of `Li^*` of a trivialized descent datum along `m`, pulled back to a
point `x` over which the square `x ≫ s = τ ≫ x` lifts `s`, is the scalar of `τ` for a suitable
trivialization of the pullback of `W₀` along the composite `a`; the unit comparisons and the
pullback comparison of the point square are variables under their defining equations. -/
theorem exists_point_actionScalar_core (sqi : CommSq i s m i) (hg : m ≫ q = q)
    (sqx : CommSq x τ s x) (hac : (x ≫ (i ≫ q)) ≫ c = a) (hτa : τ ≫ a = a) (W₀ : 𝔻(B))
    (t : L((q)^*⟦Λ⟧).obj (L((c)^*⟦Λ⟧).obj W₀) ≅ 𝟙_ _)
    (ψ : _) (hψ : ψ = pullbackSquareComparison Λ sqx)
    (εx : _) (hεx : εx = Functor.Monoidal.εIso L((x)^*⟦Λ⟧))
    (εs : _) (hεs : εs = Functor.Monoidal.εIso L((s)^*⟦Λ⟧))
    (ετ : _) (hετ : ετ = Functor.Monoidal.εIso L((τ)^*⟦Λ⟧))
    (εi : _) (_hεi : εi = Functor.Monoidal.εIso L((i)^*⟦Λ⟧)) :
    ∃ T : L((a)^*⟦Λ⟧).obj W₀ ≅ 𝟙_ _,
      εx.hom ≫ L((x)^*⟦Λ⟧).map
        (εs.hom ≫ L((s)^*⟦Λ⟧).map (εi.hom ≫ L((i)^*⟦Λ⟧).map t.inv) ≫
          ((pullbackSquareComparison Λ sqi).hom.app (L((q)^*⟦Λ⟧).obj (L((c)^*⟦Λ⟧).obj W₀)) ≫
            L((i)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hg).inv.app
              (L((c)^*⟦Λ⟧).obj W₀))) ≫
          L((i)^*⟦Λ⟧).map t.hom ≫ εi.inv) ≫ εx.inv =
      ετ.hom ≫ L((τ)^*⟦Λ⟧).map T.inv ≫ (leftDerivedUpperStarCompOfEq Λ hτa).inv.app W₀ ≫
        T.hom := by
  have hs : s ≫ (i ≫ q) = i ≫ q :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) sqi.w.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hg)))
  have hτ : τ ≫ (x ≫ (i ≫ q)) = x ≫ (i ≫ q) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i ≫ q)) sqx.w.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) hs)))
  have hu := point_unit_square_core Λ sqx ψ hψ εx hεx εs hεs ετ hετ
  have hk := pullbackSquareComparison_comp_compOfEq Λ hs sqx rfl hτ (V := L((c)^*⟦Λ⟧).obj W₀)
  rw [← hψ] at hk
  refine ⟨(leftDerivedUpperStarCompOfEq Λ hac).app W₀ ≪≫
    ((leftDerivedUpperStarCompOfEq Λ (rfl : x ≫ (i ≫ q) = _)).app (L((c)^*⟦Λ⟧).obj W₀) ≪≫
    L((x)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarCompOfEq Λ (rfl : i ≫ q = _)).app
      (L((c)^*⟦Λ⟧).obj W₀)) ≪≫
    L((x)^*⟦Λ⟧).mapIso (L((i)^*⟦Λ⟧).mapIso t ≪≫ εi.symm) ≪≫ εx.symm), ?_⟩
  refine Eq.trans ?_ (transport_comp Λ hτ hac hτa ετ.hom _)
  exact descent_pullback L((x)^*⟦Λ⟧) L((s)^*⟦Λ⟧) L((τ)^*⟦Λ⟧) L((i)^*⟦Λ⟧) L((q)^*⟦Λ⟧)
    L((i ≫ q)^*⟦Λ⟧) L((x ≫ (i ≫ q))^*⟦Λ⟧) ψ.hom
    (leftDerivedUpperStarCompOfEq Λ (rfl : i ≫ q = _))
    (leftDerivedUpperStarCompOfEq Λ (rfl : x ≫ (i ≫ q) = _))
    (leftDerivedUpperStarCompOfEq Λ hs) (leftDerivedUpperStarCompOfEq Λ hτ)
    (L((c)^*⟦Λ⟧).obj W₀) εx εs ετ εi t _
    (pullbackSquareComparison_comp_compOfEq Λ hg sqi rfl hs) hk hu

end Point

section PointCohomology

set_option maxHeartbeats 1000000 in
/-- **The descent endomorphism at a point acts on stalk cohomology by the residue scalar.** In the
situation of `exists_point_actionScalar_core`, with the point `x : Spec F ⟶ Z`: if the scalar
`pullbackTransportScalar` of `τ` multiplies the degree-zero stalk cohomology by `c₀` for every
trivialization of the pullback of `W₀` along `a`, then, given `PointUnitScalarStatement`, the
pullback along `x` of the right-unit conjugate on any complex `K` of the unit endomorphism of
`Li^*` multiplies every stalk cohomology module by `c₀`. The pullback comparison of the square
`i ≫ m = s ≫ i` and the composition isomorphism along `m ≫ q = q` enter as variables `ψi`, `cg`
under their defining equations. -/
theorem homology_point_descent_eq_smul {F : Type u} [CommRing F] {Z C X B : Scheme.{u}}
    {x : Spec (.of F) ⟶ Z} {τ : Spec (.of F) ⟶ Spec (.of F)} {s : Z ⟶ Z} {i : Z ⟶ C}
    {m : C ⟶ C} {q : C ⟶ X} {c : X ⟶ B} {a : Spec (.of F) ⟶ B} (sqi : CommSq i s m i)
    (hg : m ≫ q = q) (sqx : CommSq x τ s x) (hac : (x ≫ (i ≫ q)) ≫ c = a) (hτa : τ ≫ a = a)
    (W₀ : 𝔻(B)) (t : L((q)^*⟦Λ⟧).obj (L((c)^*⟦Λ⟧).obj W₀) ≅ 𝟙_ _)
    (ψi : L((i)^*⟦Λ⟧) ⋙ L((s)^*⟦Λ⟧) ≅ L((m)^*⟦Λ⟧) ⋙ L((i)^*⟦Λ⟧))
    (hψi : pullbackSquareComparison Λ sqi = ψi)
    (cg : L((q)^*⟦Λ⟧) ≅ L((q)^*⟦Λ⟧) ⋙ L((m)^*⟦Λ⟧))
    (hcg : leftDerivedUpperStarCompOfEq Λ hg = cg) (c₀ : MonObj.Γ Λ)
    (hUnit : PointUnitScalarStatement.{u})
    (hres : ∀ T : L((a)^*⟦Λ⟧).obj W₀ ≅ 𝟙_ _, ∀ w,
      ((DerivedCategory.homologyFunctor _ 0).map
        (pointComplexMap Λ (pullbackTransportScalar Λ hτa T))).hom w = c₀ • w)
    (K : 𝔻(Z)) (n : ℤ) :
    ∀ v, ((DerivedCategory.homologyFunctor _ n).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map ((ρ_ K).inv ≫ K ◁
        ((Functor.Monoidal.εIso L((s)^*⟦Λ⟧)).hom ≫
          L((s)^*⟦Λ⟧).map ((Functor.Monoidal.εIso L((i)^*⟦Λ⟧)).hom ≫
            L((i)^*⟦Λ⟧).map t.inv) ≫
          (ψi.hom.app (L((q)^*⟦Λ⟧).obj (L((c)^*⟦Λ⟧).obj W₀)) ≫
            L((i)^*⟦Λ⟧).map (cg.inv.app (L((c)^*⟦Λ⟧).obj W₀))) ≫
          L((i)^*⟦Λ⟧).map t.hom ≫ (Functor.Monoidal.εIso L((i)^*⟦Λ⟧)).inv :
          𝟙_ 𝔻(Z) ⟶ 𝟙_ _) ≫ (ρ_ K).hom)))).hom v = c₀ • v := by
  subst hψi hcg
  obtain ⟨T, hT⟩ := exists_point_actionScalar_core Λ sqi hg sqx hac hτa W₀ t _ rfl _ rfl _ rfl
    _ rfl _ rfl
  intro v
  refine Eq.trans ?_ (hUnit Λ F _ c₀ (hres T) (L((x)^*⟦Λ⟧).obj K) n v)
  exact congrArg
    (fun z => ((DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ z)).hom v)
    ((map_rightUnitor_conj L((x)^*⟦Λ⟧) K _).trans
      (congrArg (fun z => (ρ_ _).inv ≫ _ ◁ z ≫ (ρ_ _).hom) hT))

end PointCohomology

end Coherence

end UnramifiedStrictLine

end Langlands.Henniart.Laumon
