import Langlands.Ngo.Nonstandard.ColumnPoint

/-! # Simultaneous specialization of derived cap classes on the support rows -/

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
    {x y : X} {o t : Y} {H A C : Db ℓ X}
    {g : Y ⟶ X}
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o}
    {θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t}
    {α : fiber ℓ Y o ⟶ fiber ℓ Y t}
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o}

/-- Write transport on the local coefficient sheaf in the two original stalks. -/
def capClassTransport (g : Y ⟶ X) (H : Db ℓ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o)
    (θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t)
    (α : fiber ℓ Y o ⟶ fiber ℓ Y t) :
    stalkSpace ℓ H x (-1) →ₗ[PadicAlgCl ℓ] stalkSpace ℓ H y (-1) :=
  ((compareStalk ℓ g θ' (-1)).inv.app H).hom.comp
    ((α.app ((ordinary ℓ Y (-1)).obj ((pull ℓ g).obj H))).hom.comp
      ((compareStalk ℓ g θ (-1)).hom.app H).hom)

omit [TopologicalSpace.NoetherianSpace X] in
/-- A class at the first point and its transport to the second point admit
one common representative on the local base. -/
theorem derivedCap.HasCapLiftsAt.common (lift : derivedCap.HasCapLiftsAt ℓ Y o)
    (g : Y ⟶ X) (H : Db ℓ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o)
    (θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t)
    (hα : TransportsGeometricGerms ℓ Y t o f α) (v : stalkSpace ℓ H x (-1)) :
    ∃ u, capClassValue ℓ Y o ((pull ℓ g).obj H) u = (compareStalk ℓ g θ (-1)).hom.app H v ∧
      capClassValue ℓ Y t ((pull ℓ g).obj H) u =
        (compareStalk ℓ g θ' (-1)).hom.app H (capClassTransport g H θ θ' α v) := by
  let D := (pull ℓ g).obj H
  obtain ⟨u, hu⟩ := (lift D).1.2 ((compareStalk ℓ g θ (-1)).hom.app H v)
  refine ⟨u, hu, ?_⟩
  rw [← (lift D).2.1 t f α hα u, hu]
  exact (ConcreteCategory.congr_hom ((compareStalk ℓ g θ' (-1)).inv_hom_id_app H)
    (α.app ((ordinary ℓ Y (-1)).obj D) ((compareStalk ℓ g θ (-1)).hom.app H v))).symm

variable {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {k : ℤ} {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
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
    {U : Scheme.{u}}
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    [TopologicalSpace.NoetherianSpace U] {F : Type u} [Field F] {d : ℕ}
    {a : ∀ i, (P i).obj⟦-i⟧ ⟶ C} {b : ∀ i, C ⟶ (P i).obj⟦-i⟧}
    {μ : H ⊗ A ⟶ A}

/-- A local perverse model of the shifted columns suffices to compare the
special rows and the generic row by a common intermediate extension. -/
theorem HasIntermediateCaps.of_pull
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y))
    (lift : derivedCap.HasCapLiftsAt ℓ Y o) (hα : TransportsGeometricGerms ℓ Y t o f α)
    (ht : capSections.PreservesTensors θ) (ht' : capSections.PreservesTensors θ')
    {φ : ResidueGalois Y t →* ResidueGalois X y} (act : RespectsResidue g θ' φ)
    (base : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {h : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} {R : Heart ℓ Y}
    (ext : IsIntermediateExtension (restrictHeart ℓ j h) I) (noB : NoBoundary (restrictHeart ℓ j h) R)
    (lisse : LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj)
    {w : U} (hw : IsGenericPoint w Set.univ) (hj : j w = t)
    {n : ℤ} (deg : -k + n = -(d : ℤ))
    {K : ℤ → Heart ℓ Y} {p : ∀ i, Retract (K i) R} (sum : IsColumnSum p)
    (δ : ∀ i, (K i).obj⟦n - i⟧ ≅ (pull ℓ g).obj ((B i).obj⟦-i⟧)) :
    ∃ β : V →ₗ[PadicAlgCl ℓ] stalkSpace ℓ H x (-1), q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y (-k) ((rowResidueRepresentation y (-k) B).comp φ)
        ((r.comp (capClassTransport g H θ θ' α)).comp β) := by
  obtain ⟨η, ψ, hη⟩ := exists_openComparison j ℓ hj
  let ρ := openColumnStalk j h η (-k + n)
  let C₀ (m : ℤ) := ∀ i, (heartStalk ℓ o (m + n)).obj (K i) ≃ₗ[PadicAlgCl ℓ]
    stalkSpace ℓ (B i).obj x m
  let neg : ℤ ≃ ℤ := Equiv.neg ℤ
  let L : ∀ l, C₀ (neg l) := fun l => pullColumnEquiv g δ θ l (Iso.refl _)
  let S := Equiv.piCongrLeft C₀ neg L
  have hS (l : ℤ) : S (-l) = L l := Equiv.piCongrLeft_apply_apply C₀ neg L l
  refine HasIntermediateCaps.of_columnMaps (c := c) (s := s) (n := n) (φ := φ)
    lifts lifts' inc inc' block block' kill (capClassTransport g H θ θ' α) base hd ext noB lisse
    sum (pullColumnEquiv g δ θ' k ρ) S hw deg (fun τ => ⟨ψ τ, act.open_column δ hη h k τ⟩) ?_
  intro v _
  obtain ⟨u, hu, hu'⟩ := lift.common g H θ θ' hα v
  refine ⟨pullColumnEntry c s a b g δ (capGenerator ℓ (pullCapAction ℓ g μ) u),
    HasColumnValues.of_pull c s a b g δ θ' coord' ρ ht' μ _ u hu', ?_⟩
  intro l
  rw [hS l]
  exact HasColumnValues.of_pull c s a b g δ θ coord (Iso.refl _) ht μ v u hu

end Langlands.Ngo.Nonstandard
