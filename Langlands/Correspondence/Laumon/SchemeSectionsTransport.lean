import Langlands.Correspondence.Laumon.SchemeSectionsHom
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import Langlands.Correspondence.Laumon.StrictTargetTraitUnit

/-!
# Transport of morphisms out of `Lπ^*(Λ[-n])` along morphisms over a base

Let `C` be a complex on a scheme `S`. For schemes `Y`, `Y'` over `S` with structure maps
`a : Y ⟶ S` and `a' : Y' ⟶ S`, and a morphism `φ : Y' ⟶ Y` with `φ ≫ a = a'`, the transport
`schemeSectionsTransport φ h` sends `w : Lπ^*(Λ[-n]) ⟶ La^* C` to its restriction along `φ`
followed by the composition isomorphism `Lφ^* La^* C ≅ La'^* C`. For an endomorphism `s` of `Y`
over `S` this is the canonical action of `s` on `Hⁿ(Y, La^* C)`.

Transport is functorial (`schemeSectionsTransport_transport`), so transport along `φ` intertwines
the canonical actions of endomorphisms `s` of `Y` and `s'` of `Y'` with `φ ≫ s = s' ≫ φ`
(`schemeSectionsTransport_comm`). It commutes with changing the base along `b : S ⟶ S₀`
(`schemeSectionsTransport_comp_compOfEq`), and the actions written with a pullback comparison
`Lg^* Lε^* ≅ Lε^* Ls^*` of a square `ε ≫ s = g ≫ ε`, followed by `Lε^*` of a canonical map
`Ls^* Lπ^* Q ⟶ Lπ^* Q`, are canonical actions on `L(ε ≫ π)^* Q`
(`schemeSectionsTransport_pullbackSquareComparison`). Along an isomorphism, transport is
bijective (`bijective_schemeSectionsTransport_of_isIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- Postcomposition with an isomorphism is bijective. -/
theorem bijective_comp_iso_hom {E : Type*} [Category E] {X A B : E} (e : A ≅ B) :
    Function.Bijective (fun v : X ⟶ A ↦ v ≫ e.hom) :=
  Function.bijective_iff_has_inverse.2 ⟨fun v ↦ v ≫ e.inv,
    fun v ↦ by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id],
    fun v ↦ by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

variable {Y Y' Y'' T S S₀ : Scheme.{u}}

/-- Restricting along `b` and then along `a` is restricting along `a ≫ b = ab`, followed by the
transported composition isomorphism. -/
theorem schemeSectionsRestrict_restrict_of_eq (a : Y'' ⟶ Y') (b : Y' ⟶ Y) {ab : Y'' ⟶ Y}
    (hab : a ≫ b = ab) (n : ℤ) {Q : DΛ[Λ, Y]} (w : schemeSectionsUnit Λ Y n ⟶ Q) :
    schemeSectionsRestrict Λ a n (schemeSectionsRestrict Λ b n w) =
      schemeSectionsRestrict Λ ab n w ≫ (leftDerivedUpperStarCompOfEq Λ hab).hom.app Q := by
  subst hab
  rw [schemeSectionsRestrict_restrict, leftDerivedUpperStarCompOfEq_hom_app_eq Λ rfl,
    eqToHom_refl, Category.id_comp]

/-- The transport along `φ : Y' ⟶ Y` with `φ ≫ a = a'`: restriction along `φ` followed by the
composition isomorphism `Lφ^* La^* C ≅ La'^* C`. -/
def schemeSectionsTransport (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S} (h : φ ≫ a = a') (n : ℤ)
    {C : DΛ[Λ, S]} (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsUnit Λ Y' n ⟶ L((a')^*⟦Λ⟧).obj C :=
  schemeSectionsRestrict Λ φ n w ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app C

/-- Transport along equal morphisms agrees. -/
theorem schemeSectionsTransport_congr {φ φ' : Y' ⟶ Y} (e : φ = φ') {a : Y ⟶ S} {a' : Y' ⟶ S}
    (h : φ ≫ a = a') (h' : φ' ≫ a = a') (n : ℤ) {C : DΛ[Λ, S]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h n w = schemeSectionsTransport Λ φ' h' n w := by
  subst e
  rfl

/-- **Functoriality of transport.** -/
theorem schemeSectionsTransport_transport (φ : Y'' ⟶ Y') (ψ : Y' ⟶ Y) {a : Y ⟶ S}
    {a' : Y' ⟶ S} {a'' : Y'' ⟶ S} (h : ψ ≫ a = a') (h' : φ ≫ a' = a'')
    (h'' : (φ ≫ ψ) ≫ a = a'') (n : ℤ) {C : DΛ[Λ, S]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h' n (schemeSectionsTransport Λ ψ h n w) =
      schemeSectionsTransport Λ (φ ≫ ψ) h'' n w := by
  rw [schemeSectionsTransport, schemeSectionsTransport, schemeSectionsTransport,
    schemeSectionsRestrict_comp, schemeSectionsRestrict_restrict_of_eq Λ φ ψ rfl n w,
    Category.assoc, Category.assoc,
    leftDerivedUpperStarCompOfEq_inv_app_assoc Λ rfl h h'' h' C]

/-- **Transport intertwines canonical actions.** For `φ : Y' ⟶ Y` over `S` and endomorphisms `s`
of `Y` and `s'` of `Y'` over `S` with `φ ≫ s = s' ≫ φ`, transport along `φ` carries the action of
`s` to the action of `s'`. -/
theorem schemeSectionsTransport_comm (φ : Y' ⟶ Y) {s : Y ⟶ Y} {s' : Y' ⟶ Y'}
    (hφ : φ ≫ s = s' ≫ φ) {a : Y ⟶ S} {a' : Y' ⟶ S} (h : φ ≫ a = a') (hs : s ≫ a = a)
    (hs' : s' ≫ a' = a') (n : ℤ) {C : DΛ[Λ, S]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h n (schemeSectionsTransport Λ s hs n w) =
      schemeSectionsTransport Λ s' hs' n (schemeSectionsTransport Λ φ h n w) := by
  rw [schemeSectionsTransport_transport Λ φ s hs h (by rw [Category.assoc, hs, h]),
    schemeSectionsTransport_transport Λ s' φ h hs' (by rw [Category.assoc, h, hs'])]
  exact schemeSectionsTransport_congr Λ hφ _ _ n w

/-- **Transport commutes with changing the base.** For `b : S ⟶ S₀` and a complex `C₀` on `S₀`,
transport of morphisms into `La^* Lb^* C₀` followed by the comparison with `L(a' ≫ b)^* C₀` is the
transport of the compared morphisms. -/
theorem schemeSectionsTransport_comp_compOfEq (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S}
    (h : φ ≫ a = a') (b : S ⟶ S₀) {ab : Y ⟶ S₀} {a'b : Y' ⟶ S₀} (hab : a ≫ b = ab)
    (ha'b : a' ≫ b = a'b) (h₂ : φ ≫ ab = a'b) (n : ℤ) {C₀ : DΛ[Λ, S₀]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj (L((b)^*⟦Λ⟧).obj C₀)) :
    schemeSectionsTransport Λ φ h n w ≫ (leftDerivedUpperStarCompOfEq Λ ha'b).inv.app C₀ =
      schemeSectionsTransport Λ φ h₂ n (w ≫ (leftDerivedUpperStarCompOfEq Λ hab).inv.app C₀) := by
  rw [schemeSectionsTransport, schemeSectionsTransport, schemeSectionsRestrict_comp,
    Category.assoc, Category.assoc]
  refine congrArg (schemeSectionsRestrict Λ φ n w ≫ ·) ?_
  exact (Iso.inv_comp_eq ((leftDerivedUpperStarCompOfEq Λ h).app (L((b)^*⟦Λ⟧).obj C₀))).2
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ h hab ha'b h₂ C₀).symm

/-- An `eqToHom` between pullbacks along equal morphisms, followed by a transported composition
isomorphism, is the transported composition isomorphism. -/
theorem eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app_of_eq {u u' : Y ⟶ T} (e : u' = u)
    {π : T ⟶ S} {v : Y ⟶ S} (h : u ≫ π = v) (h' : u' ≫ π = v) (Q : DΛ[Λ, S]) :
    eqToHom (by rw [e] : L((u')^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj Q) =
        L((u)^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj Q)) ≫
      (leftDerivedUpperStarCompOfEq Λ h).inv.app Q =
    (leftDerivedUpperStarCompOfEq Λ h').inv.app Q := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- The composition isomorphism transported along `rfl` is the composition isomorphism. -/
theorem leftDerivedUpperStarCompOfEq_rfl_hom_app (p : Y ⟶ T) (q : T ⟶ S) (K : DΛ[Λ, S]) :
    (leftDerivedUpperStarCompOfEq Λ (rfl : p ≫ q = p ≫ q)).hom.app K =
      (leftDerivedUpperStarComp Λ p q).hom.app K := by
  rw [leftDerivedUpperStarCompOfEq_hom_app_eq Λ rfl, eqToHom_refl, Category.id_comp]

/-- **Actions through a pullback comparison are canonical.** Let `ε : Y ⟶ T`, `π : T ⟶ S`, and
endomorphisms `g` of `Y` and `s` of `T` with `ε ≫ s = g ≫ ε` and `s ≫ π = π`. On morphisms into
`Lε^* Lπ^* Q`, the action `w ↦ (w restricted along g) ≫ θ ≫ Lε^*(c)`, with `θ` the pullback
comparison `Lg^* Lε^* ≅ Lε^* Ls^*` of the square and `c : Ls^* Lπ^* Q ≅ Lπ^* Q` the composition
isomorphism, becomes the canonical action of `g` on `L(ε ≫ π)^* Q`. -/
theorem schemeSectionsTransport_pullbackSquareComparison (ε : Y ⟶ T) (π : T ⟶ S) {g : Y ⟶ Y}
    {s : T ⟶ T} (sq : CommSq ε g s ε) (hs : s ≫ π = π) {επ : Y ⟶ S} (hεπ : ε ≫ π = επ)
    (hg : g ≫ επ = επ) (n : ℤ) {Q : DΛ[Λ, S]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((ε)^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj Q)) :
    (schemeSectionsRestrict Λ g n w ≫
        (pullbackSquareComparison Λ sq).hom.app (L((π)^*⟦Λ⟧).obj Q) ≫
          L((ε)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app Q)) ≫
        (leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q =
      schemeSectionsTransport Λ g hg n (w ≫ (leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q) := by
  have h₁ : (ε ≫ s) ≫ π = επ := by rw [Category.assoc, hs, hεπ]
  have h₁' : (g ≫ ε) ≫ π = επ := by rw [Category.assoc, hεπ, hg]
  have A : (leftDerivedUpperStarComp Λ ε s).hom.app (L((π)^*⟦Λ⟧).obj Q) ≫
      L((ε)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app Q) ≫
        (leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q =
      (leftDerivedUpperStarCompOfEq Λ h₁).inv.app Q := by
    rw [← leftDerivedUpperStarCompOfEq_rfl_hom_app Λ ε s (L((π)^*⟦Λ⟧).obj Q)]
    exact leftDerivedUpperStarCompOfEq_inv_app_assoc Λ rfl hs h₁ hεπ Q
  have B : (leftDerivedUpperStarComp Λ g ε).hom.app (L((π)^*⟦Λ⟧).obj Q) ≫
      L((g)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q) ≫
        (leftDerivedUpperStarCompOfEq Λ hg).inv.app Q =
      (leftDerivedUpperStarCompOfEq Λ h₁').inv.app Q := by
    rw [← leftDerivedUpperStarCompOfEq_rfl_hom_app Λ g ε (L((π)^*⟦Λ⟧).obj Q)]
    exact leftDerivedUpperStarCompOfEq_inv_app_assoc Λ rfl hεπ h₁' hg Q
  have key : (pullbackSquareComparison Λ sq).hom.app (L((π)^*⟦Λ⟧).obj Q) ≫
        L((ε)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app Q) ≫
          (leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q =
      L((g)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q) ≫
        (leftDerivedUpperStarCompOfEq Λ hg).inv.app Q :=
    (congrArg (· ≫ L((ε)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app Q) ≫
        (leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q)
      (pullbackSquareComparison_hom_app Λ sq (L((π)^*⟦Λ⟧).obj Q))).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg ((leftDerivedUpperStarComp Λ g ε).inv.app (L((π)^*⟦Λ⟧).obj Q) ≫ ·)
      ((Category.assoc _ _ _).trans
        ((congrArg (eqToHom (by rw [sq.w] : L((g ≫ ε)^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj Q) =
            L((ε ≫ s)^*⟦Λ⟧).obj (L((π)^*⟦Λ⟧).obj Q)) ≫ ·) A).trans
          (eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app_of_eq Λ sq.w.symm h₁ h₁' Q)))).trans
    ((Iso.inv_comp_eq ((leftDerivedUpperStarComp Λ g ε).app (L((π)^*⟦Λ⟧).obj Q))).2 B.symm)
  exact ((Category.assoc _ _ _).trans (congrArg (schemeSectionsRestrict Λ g n w ≫ ·)
    ((Category.assoc _ _ _).trans key))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ hg).inv.app Q)
        (schemeSectionsRestrict_comp Λ g n w
          ((leftDerivedUpperStarCompOfEq Λ hεπ).inv.app Q)).symm))

/-- **Transport through an equivariant comparison.** Let `j : Y ⟶ T`, `g : T ⟶ S` and
`γ : Y ⟶ S₀`, let `τ` and `s` be endomorphisms of `Y` and `T` with `j ≫ s = τ ≫ j`, `s ≫ g = g`
and `τ ≫ γ = γ`, and let `e : Lj^* Lg^* C ⟶ Lγ^* M` be compatible with these data: the map
`Lτ^* e` followed by `Lτ^* Lγ^* M ≅ Lγ^* M` equals the pullback comparison of the square, followed
by `Lj^*` of `Ls^* Lg^* C ≅ Lg^* C`, followed by `e`. Then the map
`u ↦ (u ≫ (L(j ≫ g)^* C ≅ Lj^* Lg^* C)) ≫ e` carries the transport along `τ` over `S` to the
transport along `τ` over `S₀`. -/
theorem schemeSectionsTransport_comp_of_pullbackSquareComparison (j : Y ⟶ T) (g : T ⟶ S)
    {τ : Y ⟶ Y} {s : T ⟶ T} (sq : CommSq j τ s j) (hs : s ≫ g = g) (hτ : τ ≫ j ≫ g = j ≫ g)
    {γ : Y ⟶ S₀} (hγ : τ ≫ γ = γ) {C : DΛ[Λ, S]} {M : DΛ[Λ, S₀]}
    (e : L((j)^*⟦Λ⟧).obj (L((g)^*⟦Λ⟧).obj C) ⟶ L((γ)^*⟦Λ⟧).obj M)
    (he : L((τ)^*⟦Λ⟧).map e ≫ (leftDerivedUpperStarCompOfEq Λ hγ).inv.app M =
      (pullbackSquareComparison Λ sq).hom.app (L((g)^*⟦Λ⟧).obj C) ≫
        L((j)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app C) ≫ e) (n : ℤ)
    (u : schemeSectionsUnit Λ Y n ⟶ L((j ≫ g)^*⟦Λ⟧).obj C) :
    (schemeSectionsTransport Λ τ hτ n u ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫ e =
      schemeSectionsTransport Λ τ hγ n
        ((u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫ e) := by
  have h3 := schemeSectionsTransport_pullbackSquareComparison Λ j g sq hs rfl hτ n
    (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C)
  have hu : (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫
      (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).inv.app C = u :=
    (Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
      ((leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom_inv_id_app C)).trans
        (Category.comp_id u))
  have h1 : schemeSectionsTransport Λ τ hτ n u ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C =
      schemeSectionsRestrict Λ τ n
          (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫
        (pullbackSquareComparison Λ sq).hom.app (L((g)^*⟦Λ⟧).obj C) ≫
          L((j)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app C) :=
    (congrArg (fun t ↦ schemeSectionsTransport Λ τ hτ n t ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) hu.symm).trans
      ((Iso.comp_inv_eq ((leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).app C)).1 h3).symm
  have h2 : (schemeSectionsRestrict Λ τ n
          (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫
        (pullbackSquareComparison Λ sq).hom.app (L((g)^*⟦Λ⟧).obj C) ≫
          L((j)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hs).inv.app C)) ≫ e =
      schemeSectionsRestrict Λ τ n
          ((u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫ e) ≫
        (leftDerivedUpperStarCompOfEq Λ hγ).inv.app M :=
    (Category.assoc _ _ _).trans <|
      (congrArg (schemeSectionsRestrict Λ τ n
          (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) ≫ ·)
        ((Category.assoc _ _ _).trans he.symm)).trans <|
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ hγ).inv.app M)
            (schemeSectionsRestrict_comp Λ τ n
              (u ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : j ≫ g = j ≫ g)).hom.app C) e).symm)
  exact (congrArg (· ≫ e) h1).trans h2

/-- Along an isomorphism, transport is bijective. -/
theorem bijective_schemeSectionsTransport_of_isIso (φ : Y' ⟶ Y) [IsIso φ] {a : Y ⟶ S}
    {a' : Y' ⟶ S} (h : φ ≫ a = a') (n : ℤ) (C : DΛ[Λ, S]) :
    Function.Bijective (schemeSectionsTransport Λ φ h n (C := C)) := by
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso Λ φ
  have hu : IsIso ((derivedUpperStarLowerStarAdjunction Λ φ).unit.app (L((a)^*⟦Λ⟧).obj C)) :=
    NatIso.isIso_app_of_isIso _ _
  exact (bijective_comp_iso_hom ((leftDerivedUpperStarCompOfEq Λ h).app C).symm).comp
    (bijective_schemeSectionsRestrict Λ φ n _ (Functor.map_isIso _ (R((toSpecZ Y)_*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ φ).unit.app (L((a)^*⟦Λ⟧).obj C)))))

end Langlands.Henniart.Laumon
