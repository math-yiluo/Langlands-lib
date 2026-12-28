import Langlands.Ngo.Nonstandard.CapColumns
import Langlands.Ngo.Nonstandard.ResidueRows

/-! # Simultaneous comparison of cap maps by perverse columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
attribute [local instance] heartStalkAdditive restrictionAdditive

section Columns
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}} {B : ℤ → Heart ℓ X}
    {R : Heart ℓ Y} {K : ℤ → Heart ℓ Y} {p : ∀ i, Retract (K i) R}
    {x : X} {m : ℤ}

/-- Test a row operator on the image of each individual column. -/
def HasColumnValues (G : Heart ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ))
    (a : ∀ i, G.obj (K i) ≃ₗ[PadicAlgCl ℓ] stalkSpace ℓ (B i).obj x m)
    (f : ∀ i, K i ⟶ K (i - 1)) (D : Module.End (PadicAlgCl ℓ) (supportRow ℓ B x m)) : Prop :=
  let M := fun i => stalkSpace ℓ (B i).obj x m
  ∀ i z, D (DirectSum.lof (PadicAlgCl ℓ) ℤ M i (a i z)) =
    DirectSum.lof (PadicAlgCl ℓ) ℤ M (i - 1) (a (i - 1) ((G.map (f i)).hom z))

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace U]
    {Γ : Type w} [Group Γ]

/-- Projection to each column is a sheaf map before stalk evaluation. Thus
one common residue element acting in the specified column coordinates
realizes the pullback on the entire row. -/
theorem IsColumnSum.realizes (sum : IsColumnSum p) (J : Heart ℓ Y ⥤ Heart ℓ U) [J.Additive]
    (b : U) (l : ℤ) (φ : Γ →* ResidueGalois X x)
    (a : ∀ i, (heartStalk ℓ b l).obj (J.obj (K i)) ≃ₗ[PadicAlgCl ℓ] stalkSpace ℓ (B i).obj x m)
    (act : ∀ τ : ResidueGalois U b, ∃ γ : Γ, ∀ i z,
      a i (heartResidueRepresentation b l (J.obj (K i)) τ z) =
        heartResidueRepresentation x m (B i) (φ γ) (a i z)) :
    RealizesResiduePull b (J.obj R) l ((rowResidueRepresentation x m B).comp φ)
      (coordinates (J ⋙ heartStalk ℓ b l) a sum) := by
  exact RealizesResiduePull.of_projections φ b (J.obj R) l
    (D := fun i => stalkSpace ℓ (B i).obj x m)
    (fun i => heartResidueRepresentation x m (B i)) _
    (fun i => (ordinary ℓ U l).obj (J.obj (K i)).obj)
    (fun i => (ordinary ℓ U l).map (J.map (p i).r).hom) (fun i => (a i).toLinearMap)
    (fun i z => coordinates_apply (J ⋙ heartStalk ℓ b l) a sum z i) act

end Columns

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {A C : Db ℓ X} {T : Modules ℓ X}
    {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {x y : X} {k : ℤ} {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {e' : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}
variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}
    {E : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A y)}
    {Y U : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    [TopologicalSpace.NoetherianSpace U] {F : Type u} [Field F] {d : ℕ}
    {Γ : Type w} [Group Γ]
    [TopologicalSpace.NoetherianSpace X]

/-- Simultaneous comparison from degree minus one morphisms between the
unshifted columns, evaluated on the generic and special cells. -/
theorem HasIntermediateCaps.of_columnMaps
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, D t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, E t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r E)
    (σ : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    (a : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {h : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} {R : Heart ℓ Y}
    (ext : IsIntermediateExtension (restrictHeart ℓ j h) I) (noB : NoBoundary (restrictHeart ℓ j h) R)
    (lisse : LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj)
    {b : U} {o : Y} {n : ℤ}
    {K : ℤ → Heart ℓ Y} {p : ∀ i, Retract (K i) R} (sum : IsColumnSum p)
    (g : ∀ i, (heartStalk ℓ b (-k + n)).obj ((restrictHeart ℓ j h).obj (K i)) ≃ₗ[PadicAlgCl ℓ]
      stalkSpace ℓ (B i).obj y (-k))
    (f : ∀ m i, (heartStalk ℓ o (m + n)).obj (K i) ≃ₗ[PadicAlgCl ℓ] stalkSpace ℓ (B i).obj x m)
    {φ : Γ →* ResidueGalois X y} (hb : IsGenericPoint b Set.univ) (deg : -k + n = -(d : ℤ))
    (act : ∀ τ : ResidueGalois U b, ∃ γ : Γ, ∀ i z,
      g i (heartResidueRepresentation b (-k + n) ((restrictHeart ℓ j h).obj (K i)) τ z) =
        heartResidueRepresentation y (-k) (B i) (φ γ) (g i z))
    (cells : ∀ t ∈ capLiftSpace q D, ∃ v : ∀ i, K i ⟶ K (i - 1),
      HasColumnValues (B := B) (x := y) (m := -k)
        (restrictHeart ℓ j h ⋙ heartStalk ℓ b (-k + n)) g v
        ((capRowOut c s e' k).comp ((E (σ t)).comp (capRowIn c s e' k))) ∧
      ∀ l, HasColumnValues (B := B) (x := x) (m := -l) (heartStalk ℓ o (-l + n)) (f (-l)) v
        ((capRowOut c s e l).comp ((D t).comp (capRowIn c s e l)))) :
    ∃ β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T, q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y (-k) ((rowResidueRepresentation y (-k) B).comp φ)
        ((r.comp σ).comp β) := by
  let J := restrictHeart ℓ j h
  let G := J ⋙ heartStalk ℓ b (-k + n)
  refine HasIntermediateCaps.of_diagonal lifts lifts' inc inc' block block' kill σ a hd ext noB lisse
    (sum.coordinates G g) (fun m => sum.coordinates (heartStalk ℓ o (m + n)) (f m)) hb deg
    (sum.realizes (B := B) (m := -k) J b (-k + n) φ g act) ?_
  intro t ht
  obtain ⟨v, gen, spec⟩ := cells t ht
  obtain ⟨u, col⟩ := sum.exists_end v
  exact ⟨u, sum.coordinates_end G g col
    ((capRowOut c s e' k).comp ((E (σ t)).comp (capRowIn c s e' k))) gen,
    fun l => sum.coordinates_end (heartStalk ℓ o (-l + n)) (f (-l)) col
      ((capRowOut c s e l).comp ((D t).comp (capRowIn c s e l))) (spec l)⟩

end Langlands.Ngo.Nonstandard
