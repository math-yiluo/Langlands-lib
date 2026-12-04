import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.SixFunctors.NearbyCycles.HomComp

/-!
# Equivariance of a stalk restriction defined by a counit

The pullback composition isomorphisms and the counit property of base change imply that a
restriction of a direct image to a stalk intertwines transports of the source and target points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 45000

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {F : C ⥤ E} {G G' : D ⥤ E}
  {A : D ⥤ D} {A' : C ⥤ C} {T : E ⥤ E}
  (α : F ≅ L ⋙ G) (α' : F ≅ L ⋙ G')
  (θ : A ⋙ G ≅ G' ⋙ T) (θ' : A' ⋙ F ≅ F ⋙ T)
  (γ : A' ⋙ L ⟶ L ⋙ A) (β : R ⋙ A' ⟶ A ⋙ R)

/-- The counit comparison commutes with the transports of two points when the pullback
composition maps satisfy the pasting law and base change satisfies its counit formula. -/
private theorem counitProjection_transport (B : D) (φ : A.obj B ⟶ B)
    (hβ : L.map (β.app B) ≫ adj.counit.app (A.obj B) =
      γ.app (R.obj B) ≫ A.map (adj.counit.app B))
    (hpaste : α.hom.app (A'.obj (R.obj B)) ≫ G.map (γ.app (R.obj B)) ≫
        θ.hom.app (L.obj (R.obj B)) =
      θ'.hom.app (R.obj B) ≫ T.map (α'.hom.app (R.obj B))) :
    T.map (α'.hom.app (R.obj B) ≫ G'.map (adj.counit.app B)) ≫
        θ.inv.app B ≫ G.map φ =
      θ'.inv.app (R.obj B) ≫ F.map (β.app B ≫ R.map φ) ≫
        α.hom.app (R.obj B) ≫ G.map (adj.counit.app B) := by
  have hcomp : T.map (α'.hom.app (R.obj B)) ≫ θ.inv.app (L.obj (R.obj B)) =
      θ'.inv.app (R.obj B) ≫ α.hom.app (A'.obj (R.obj B)) ≫ G.map (γ.app (R.obj B)) := by
    rw [← cancel_mono (θ.hom.app (L.obj (R.obj B)))]
    simp only [Category.assoc, Iso.inv_hom_id_app, hpaste, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _
  have hθ := θ.inv.naturality (adj.counit.app B)
  have hα := α.hom.naturality (β.app B ≫ R.map φ)
  have hε := adj.counit.naturality φ
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hθ hα hε
  have hstep : γ.app (R.obj B) ≫ A.map (adj.counit.app B) ≫ φ =
      L.map (β.app B ≫ R.map φ) ≫ adj.counit.app B := by
    rw [← Category.assoc, ← hβ, Category.assoc, ← hε, ← Category.assoc, ← L.map_comp]
  calc
    _ = T.map (α'.hom.app (R.obj B)) ≫ θ.inv.app (L.obj (R.obj B)) ≫
        G.map (A.map (adj.counit.app B) ≫ φ) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hθ]
    _ = θ'.inv.app (R.obj B) ≫ α.hom.app (A'.obj (R.obj B)) ≫
        G.map (γ.app (R.obj B) ≫ A.map (adj.counit.app B) ≫ φ) := by
      simp only [CategoryTheory.Functor.map_comp, reassoc_of% hcomp]
    _ = _ := by
      simp only [hstep, G.map_comp, ← reassoc_of% hα]

/-- `counitProjection_transport` with the transports given by equations, and
the pullback comparisons of the transports given as inverses of those of the pasting law. -/
private theorem counitProjection_transport_of_eq {B : D} {φ : A.obj B ⟶ B}
    {θ₂ : G' ⋙ T ≅ A ⋙ G} {θ₂' : F ⋙ T ≅ A' ⋙ F}
    {τB : T.obj (G'.obj B) ⟶ G.obj B} {τR : T.obj (F.obj (R.obj B)) ⟶ F.obj (R.obj B)}
    (hτB : τB = θ₂.hom.app B ≫ G.map φ)
    (hτR : τR = θ₂'.hom.app (R.obj B) ≫ F.map (β.app B ≫ R.map φ))
    (hθ : θ₂ = θ.symm) (hθ' : θ₂' = θ'.symm)
    (hβ : L.map (β.app B) ≫ adj.counit.app (A.obj B) =
      γ.app (R.obj B) ≫ A.map (adj.counit.app B))
    (hpaste : α.hom.app (A'.obj (R.obj B)) ≫ G.map (γ.app (R.obj B)) ≫
        θ.hom.app (L.obj (R.obj B)) =
      θ'.hom.app (R.obj B) ≫ T.map (α'.hom.app (R.obj B))) :
    T.map (α'.hom.app (R.obj B) ≫ G'.map (adj.counit.app B)) ≫ τB =
      τR ≫ α.hom.app (R.obj B) ≫ G.map (adj.counit.app B) := by
  subst hτB hτR hθ hθ'
  simp only [Category.assoc]
  exact counitProjection_transport adj α α' θ θ' γ β B φ hβ hpaste

end Abstract

private theorem pullbackTransport_naturality {D E : Type*} [Category D] [Category E]
    {A : D ⥤ D} {T : E ⥤ E} {G G' : D ⥤ E} {θ : G' ⋙ T ≅ A ⋙ G}
    {B C : D} {φ : A.obj B ⟶ B} {χ : A.obj C ⟶ C} {e : C ⟶ B}
    {tB : T.obj (G'.obj B) ⟶ G.obj B} {tC : T.obj (G'.obj C) ⟶ G.obj C}
    (he : A.map e ≫ φ = χ ≫ e)
    (hB : tB = θ.hom.app B ≫ G.map φ) (hC : tC = θ.hom.app C ≫ G.map χ) :
    T.map (G'.map e) ≫ tB = tC ≫ G.map e := by
  subst hB hC
  have hn := θ.hom.naturality e
  dsimp only [Functor.comp_map] at hn
  simp only [Category.assoc, reassoc_of% hn, ← G.map_comp, he]

section Scheme

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y P : Scheme.{u}} (c : X ⟶ Y) (t : P ⟶ Y) (x x' : P ⟶ X)
  (hx : x ≫ c = t) (hx' : x' ≫ c = t)
  (s : X ⟶ X) (s' : Y ⟶ Y) (τ : P ⟶ P) (h : x ≫ s = τ ≫ x')
  (ht : t ≫ s' = τ ≫ t) (sq : CommSq s c c s')

local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The stalk restriction of a derived direct image, through the pullback composition
isomorphism and the counit of `Lc^* ⊣ Rc_*`. -/
def derivedStalkRestriction (B : 𝒟[X]) :
    L((t)^*⟦Λ⟧).obj (R((c)_*⟦Λ⟧).obj B) ⟶ L((x)^*⟦Λ⟧).obj B :=
  (leftDerivedUpperStarCompOfEq Λ hx).hom.app _ ≫
    L((x)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app B)

/-- The transport of pullbacks given by `x ≫ s = τ ≫ x'` and a map `Ls^* B ⟶ B`: the
composition isomorphism of `Lτ^* Lx'^*`, the equality `τ ≫ x' = x ≫ s`, the composition
isomorphism of `Lx^* Ls^*` and the map `Ls^* B ⟶ B`. -/
def derivedPointPullbackTransport (B : 𝒟[X]) (φ : L((s)^*⟦Λ⟧).obj B ⟶ B) :
    L((τ)^*⟦Λ⟧).obj (L((x')^*⟦Λ⟧).obj B) ⟶ L((x)^*⟦Λ⟧).obj B :=
  (leftDerivedUpperStarComp Λ τ x').inv.app _ ≫
    eqToHom (congrArg (fun y : P ⟶ X => (L((y)^*⟦Λ⟧)).obj B) h.symm) ≫
      ((leftDerivedUpperStarComp Λ x s).hom.app _ ≫ L((x)^*⟦Λ⟧).map φ)

set_option maxHeartbeats 200000 in
/-- The pullback transport is the pullback comparison of the square `x ≫ s = τ ≫ x'`, followed
by the map `Ls^* B ⟶ B`. -/
theorem derivedPointPullbackTransport_eq (B : 𝒟[X]) (φ : L((s)^*⟦Λ⟧).obj B ⟶ B) :
    derivedPointPullbackTransport Λ x x' s τ h B φ =
      (pullbackSquareComparison Λ (CommSq.mk h)).hom.app B ≫ L((x)^*⟦Λ⟧).map φ := by
  rw [pullbackSquareComparison_hom_app]
  unfold derivedPointPullbackTransport
  simp only [Category.assoc]

set_option maxHeartbeats 200000 in
/-- The stalk projection is equivariant for the pushforward action formed by base change
and the action on the complex upstairs. -/
theorem derivedStalkRestriction_transport (B : 𝒟[X]) (φ : L((s)^*⟦Λ⟧).obj B ⟶ B) :
    L((τ)^*⟦Λ⟧).map (derivedStalkRestriction Λ c t x' hx' B) ≫
        derivedPointPullbackTransport Λ x x' s τ h B φ =
      derivedPointPullbackTransport Λ t t s' τ ht (R((c)_*⟦Λ⟧).obj B)
        ((baseChangeMap Λ sq).app B ≫ R((c)_*⟦Λ⟧).map φ) ≫
        derivedStalkRestriction Λ c t x hx B := by
  dsimp only [derivedStalkRestriction]
  fo_apply counitProjection_transport_of_eq using _, _, _, _, _, _, _,
    derivedPointPullbackTransport_eq Λ x x' s τ h B φ,
    derivedPointPullbackTransport_eq Λ t t s' τ ht (R((c)_*⟦Λ⟧).obj B)
      ((baseChangeMap Λ sq).app B ≫ R((c)_*⟦Λ⟧).map φ),
    pullbackSquareComparison_flip Λ (⟨h.symm⟩ : CommSq τ x x' s),
    pullbackSquareComparison_flip Λ (⟨ht.symm⟩ : CommSq τ t t s'),
    (Adjunction.exchangeRight_app_comp_counit' (derivedUpperStarLowerStarAdjunction Λ c)
      (derivedUpperStarLowerStarAdjunction Λ c) (pullbackSquareComparison Λ sq)
      (baseChangeMap Λ sq) rfl B),
    fo_late (pullbackSquareComparison_hom_app_paste_of_eq Λ
      (⟨h.symm⟩ : CommSq τ x x' s) sq hx hx' (⟨ht.symm⟩ : CommSq τ t t s')
      (R((c)_*⟦Λ⟧).obj B))

/-- Pullback transport respects a morphism which intertwines the maps on a complex. -/
theorem derivedPointPullbackTransport_naturality {B C : 𝒟[X]}
    (φ : L((s)^*⟦Λ⟧).obj B ⟶ B) (χ : L((s)^*⟦Λ⟧).obj C ⟶ C)
    (e : C ⟶ B) (he : L((s)^*⟦Λ⟧).map e ≫ φ = χ ≫ e) :
    L((τ)^*⟦Λ⟧).map (L((x')^*⟦Λ⟧).map e) ≫ derivedPointPullbackTransport Λ x x' s τ h B φ =
      derivedPointPullbackTransport Λ x x' s τ h C χ ≫ L((x)^*⟦Λ⟧).map e := by
  fo_apply pullbackTransport_naturality using he,
    derivedPointPullbackTransport_eq Λ x x' s τ h B φ,
    derivedPointPullbackTransport_eq Λ x x' s τ h C χ

/-- The restriction of an equivariant comparison into a direct image is equivariant on the
pullbacks to the two points. -/
theorem derivedStalkRestriction_comp_transport {C : 𝒟[Y]} (B : 𝒟[X])
    (e : C ⟶ R((c)_*⟦Λ⟧).obj B) (χ : L((s')^*⟦Λ⟧).obj C ⟶ C)
    (φ : L((s)^*⟦Λ⟧).obj B ⟶ B)
    (he : L((s')^*⟦Λ⟧).map e ≫ (baseChangeMap Λ sq).app B ≫ R((c)_*⟦Λ⟧).map φ = χ ≫ e) :
    L((τ)^*⟦Λ⟧).map (L((t)^*⟦Λ⟧).map e ≫ derivedStalkRestriction Λ c t x' hx' B) ≫
        derivedPointPullbackTransport Λ x x' s τ h B φ =
      derivedPointPullbackTransport Λ t t s' τ ht C χ ≫
        L((t)^*⟦Λ⟧).map e ≫ derivedStalkRestriction Λ c t x hx B := by
  have hp := derivedStalkRestriction_transport Λ c t x x' hx hx' s s' τ h ht sq B φ
  have hn := derivedPointPullbackTransport_naturality Λ t t s' τ ht
    ((baseChangeMap Λ sq).app B ≫ R((c)_*⟦Λ⟧).map φ) χ e he
  simp only [Functor.map_comp, Category.assoc, hp, reassoc_of% hn]

end Scheme

section Coefficients

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (G : C ⥤ E)
  {T : D ⥤ D} (i : L ≅ L ⋙ T)

private def coefficientTransport {X Y : D} (d : T.obj X ⟶ Y) : G.obj (R.obj X) ⟶ G.obj (R.obj Y) :=
  G.map ((adj.homEquiv _ _)
    (i.hom.app (R.obj X) ≫ T.map (adj.counit.app X) ≫ d))

private theorem coefficientTransport_naturality {X X' Y Y' : D}
    (m' : X' ⟶ Y') (m : X ⟶ Y) (α : T.obj X' ⟶ X) (β : T.obj Y' ⟶ Y)
    (h : T.map m' ≫ β = α ≫ m) :
    G.map (R.map m') ≫ coefficientTransport adj G i β =
      coefficientTransport adj G i α ≫ G.map (R.map m) := by
  unfold coefficientTransport
  rw [← G.map_comp, ← G.map_comp, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_right]
  apply congrArg (fun z ↦ G.map ((adj.homEquiv _ _) z))
  have hi := i.hom.naturality (R.map m')
  have hε := adj.counit.naturality m'
  dsimp only [Functor.comp_map, Functor.id_map] at hi hε
  calc
    _ = i.hom.app (R.obj X') ≫ T.map (L.map (R.map m') ≫ adj.counit.app Y') ≫ β := by
      simp only [Functor.map_comp, Category.assoc, reassoc_of% hi]
    _ = (i.hom.app (R.obj X') ≫ T.map (adj.counit.app X') ≫ α) ≫ m := by
      simp only [hε, T.map_comp, Category.assoc, h]

end Coefficients

section PointSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F] (τ : Spec (.of F) ⟶ Spec (.of F))

local notation "P" => Spec (CommRingCat.of F)
local notation "𝒟" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology P) Ab) (condensedRingObj Λ P))
local notation "z" => toSpecZ P

/-- A map from the pullback along an endomorphism of a point gives a map of coefficient
complexes by adjunction along the structure map to `Spec ℤ`. -/
def pointCoefficientTransport {D D' : 𝒟} (g : L((τ)^*⟦Λ⟧).obj D' ⟶ D) :=
  coefficientTransport (derivedUpperStarLowerStarAdjunction Λ z)
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ τ)) g

/-- Applying the point coefficient functor to a square with point transports preserves its
commutation relation. -/
theorem pointComplexMap_comp_coefficientTransport {X X' Y Y' : 𝒟}
    (m' : X' ⟶ Y') (m : X ⟶ Y) (α : L((τ)^*⟦Λ⟧).obj X' ⟶ X) (β : L((τ)^*⟦Λ⟧).obj Y' ⟶ Y)
    (h : L((τ)^*⟦Λ⟧).map m' ≫ β = α ≫ m) :
    pointComplexMap Λ m' ≫ pointCoefficientTransport Λ τ β =
      pointCoefficientTransport Λ τ α ≫ pointComplexMap Λ m :=
  coefficientTransport_naturality (derivedUpperStarLowerStarAdjunction Λ z)
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ τ)) m' m α β h

end PointSections

section ChartTransport

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

local notation "𝒟[" X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

set_option maxHeartbeats 200000 in
/-- The arithmetic transport of the stalk coefficient complex is the coefficient transport of
the pullback transport in the square of the two points. -/
theorem pointStalkTransport_eq_pointCoefficientTransport (B : 𝒟[strictChartSpecial ι f])
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj B ⟶ B)
    {F : Type u} [CommRing F] (x x' : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x') :
    pointStalkTransport Λ f B act x x' σ hσ τ hx =
      pointCoefficientTransport Λ (Spec.map (CommRingCat.ofHom τ))
        (derivedPointPullbackTransport Λ x x' (strictChartSpecialGalois f σ hσ)
          (Spec.map (CommRingCat.ofHom τ)) hx B (act σ hσ)) :=
  rfl

end ChartTransport

end Langlands.Henniart.Laumon
