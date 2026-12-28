import Langlands.Ngo.Nonstandard.ColumnSpecialization
import Langlands.Ngo.Nonstandard.TateRadicals
import Langlands.Ngo.Nonstandard.DerivedPointed

/-! # Polarized local columns give a strict chart for cap specialization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    {x y : X} {H A C : Db ℓ X}
open IsLocalRing

/-- A common shift makes the pulled back columns perverse, with sum
intermediate from a regular open on which it has lisse cohomology. -/
def HasLocalColumns (B : ℤ → Heart ℓ X) (k : ℤ) (g : Y ⟶ X) (t : Y) : Prop :=
  ∃ (U : Scheme.{u}) (_ : IsLocallyNoetherian U) (_ : CompactSpace U)
    (_ : IrreducibleSpace U) (_ : IsRegular U) (_ : TopologicalSpace.NoetherianSpace U)
    (F : Type u) (_ : Field F) (d : ℕ) (_ : U ⟶ Spec (.of F)),
    topologicalKrullDim U = (d : ℕ∞) ∧
    ∃ (j : U ⟶ Y) (_ : IsOpenImmersion j) (h : PreservesHeart ℓ j)
      (I : Heart ℓ U ⥤ Heart ℓ Y) (R : Heart ℓ Y),
      IsIntermediateExtension (restrictHeart ℓ j h) I ∧ NoBoundary (restrictHeart ℓ j h) R ∧
      LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj ∧
      ∃ (w : U), IsGenericPoint w Set.univ ∧ j w = t ∧
      ∃ (n : ℤ), -k + n = -(d : ℤ) ∧
      ∃ (K : ℤ → Heart ℓ Y) (p : ∀ i, Retract (K i) R), IsColumnSum p ∧
        ∀ i, Nonempty ((K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧))

variable {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

/-- At the two points, require algebraic residue extensions and a
polarization with the prescribed radicals in the resulting coordinates. -/
def HasPolarizedColumnsAt (B : ℤ → Heart ℓ X) (H : Db ℓ X) (x y : X) (k : ℤ)
    (q : stalkSpace ℓ H x (-1) →ₗ[PadicAlgCl ℓ] V)
    (r : stalkSpace ℓ H y (-1) →ₗ[PadicAlgCl ℓ] W) (o t : Y) : Prop :=
  ∃ (g : Y ⟶ X) (hx : g o = x) (hy : g t = y)
    (ho : (g.residueFieldMap o).hom.IsIntegral)
    (ht : (g.residueFieldMap t).hom.IsIntegral),
    HasLocalColumns B k g t ∧
    let θ := (exists_residueComparison g ℓ hx ho).choose
    let θ' := (exists_residueComparison g ℓ hy ht).choose
    HasPolarizedTatePair ((ordinary ℓ _ (-1)).obj ((pull ℓ g).obj H)) t o
      (q.comp ((compareStalk ℓ g θ (-1)).inv.app H).hom)
      (r.comp ((compareStalk ℓ g θ' (-1)).inv.app H).hom)

/-- The local perverse columns and the geometric polarization are specified
before choosing any cap action, row coordinates or specialization map. -/
def HasPolarizedColumns (B : ℤ → Heart ℓ X) (H : Db ℓ X) (x y : X) (k : ℤ)
    (q : stalkSpace ℓ H x (-1) →ₗ[PadicAlgCl ℓ] V)
    (r : stalkSpace ℓ H y (-1) →ₗ[PadicAlgCl ℓ] W) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (t : Spec (.of R)),
    HasPolarizedColumnsAt B H x y k q r (closedPoint R) t

variable {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {e' : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {r : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W}
    {a : ∀ i, (P i).obj⟦-i⟧ ⟶ C} {b : ∀ i, C ⟶ (P i).obj⟦-i⟧}
    {μ : H ⊗ A ⟶ A}
    {k : ℤ}

/-- Compare the quotient actions for a fixed transport of geometric germs. -/
theorem HasLocalColumns.chart {o t : Y} {g : Y ⟶ X}
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o}
    {θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t}
    {φ : ResidueGalois Y t →* ResidueGalois X y}
    {α : fiber ℓ Y o ⟶ fiber ℓ Y t}
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o}
    (cols : HasLocalColumns B k g t)
    (hθ : capSections.PullsGerms g θ) (hθ' : capSections.PullsGerms g θ')
    (act : RespectsResidue g θ' φ) (lift : derivedCap.HasCapLiftsAt ℓ Y o)
    (hα : TransportsGeometricGerms ℓ Y t o f α)
    (pair : HasPolarizedTatePair ((ordinary ℓ Y (-1)).obj ((pull ℓ g).obj H)) t o
      (q.comp ((compareStalk ℓ g θ (-1)).inv.app H).hom)
      (r.comp ((compareStalk ℓ g θ' (-1)).inv.app H).hom))
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasPolarizedTateChart B x y (-k) q r t o α := by
  obtain ⟨U, _, _, _, _, _, F, _, d, base, hd, j, _, h, I, T, ext, noB, lisse, w, hw, hj,
    n, deg, K, p, sum, δ⟩ := cols
  refine HasPolarizedTatePair.chart (B := B) (m := -k) (φ := φ) (α := α) (q := q) (r := r)
    ((compareStalk ℓ g θ (-1)).app H).symm.toLinearEquiv
    ((compareStalk ℓ g θ' (-1)).app H).symm.toLinearEquiv pair
    (fun v => (lifts v).imp fun _ h => h.1) (fun v => (lifts' v).imp fun _ h => h.1)
    (fun σ z => act.compare_inv (-1) H σ z) ?_
  exact HasIntermediateCaps.of_pull coord coord' lifts lifts' inc inc' block block' kill
    lift hα hθ.tensors hθ'.tensors act base hd ext noB
    lisse hw hj deg sum (fun i => (δ i).some)

theorem HasPolarizedColumnsAt.transport {o t : Y}
    (data : HasPolarizedColumnsAt B H x y k q r o t)
    (lift : derivedCap.HasCapLiftsAt ℓ Y o)
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y))
    {α : fiber ℓ Y o ⟶ fiber ℓ Y t}
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o}
    (hα : TransportsGeometricGerms ℓ Y t o f α) :
    HasPolarizedTateChart B x y (-k) q r t o α := by
  obtain ⟨g, hx, hy, ho, ht, cols, pair⟩ := data
  obtain ⟨_, hθ, _⟩ := (exists_residueComparison g ℓ hx ho).choose_spec
  obtain ⟨φ, hθ', act⟩ := (exists_residueComparison g ℓ hy ht).choose_spec
  exact cols.chart hθ hθ' act lift hα pair coord coord' lifts lifts' inc inc' block block' kill

/-- Lift one cap class on the strict local base and use the two geometric
polarizations to compare the resulting quotient actions. -/
theorem HasPolarizedColumns.chart (data : HasPolarizedColumns B H x y k q r)
    (strict : StrictLocalCapStatement.{u})
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasStrictTateChart B x y (-k) q r := by
  obtain ⟨R, _, _, _, t, model⟩ := data
  exact ⟨R, inferInstance, inferInstance, inferInstance, t, fun _ _ _ hα =>
    model.transport (derivedCap.HasCapLiftsAt.strict strict ℓ R) coord coord' lifts lifts'
      inc inc' block block' kill hα⟩

end Langlands.Ngo.Nonstandard
