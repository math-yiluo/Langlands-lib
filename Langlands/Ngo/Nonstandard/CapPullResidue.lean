import Langlands.Ngo.Nonstandard.CapPullPoint

/-! # Pulling back cap operators along algebraic residue extensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y}

namespace capSections

private theorem closure_equiv {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (hf : f.IsIntegral) :
    ∃ e : AlgebraicClosure K ≃+* AlgebraicClosure L,
      ∀ x : K, e (algebraMap K (AlgebraicClosure K) x) =
        algebraMap L (AlgebraicClosure L) (f x) := by
  let : Algebra K L := f.toAlgebra
  have : Algebra.IsIntegral K L := ⟨hf⟩
  let e := (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm
  exact ⟨e.toRingEquiv, fun x => (e.commutes x).trans
    (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x)⟩

/-- Prolong an algebraic residue extension to an isomorphism between the
chosen geometric points over the target. -/
theorem exists_pointIso (g : Y ⟶ X) (y : Y) (hy : (g.residueFieldMap y).hom.IsIntegral) :
    ∃ a : Spec (.of (AlgebraicClosure (Y.residueField y))) ≅
        Spec (.of (AlgebraicClosure (X.residueField (g y)))),
      a.hom ≫ geometricPoint X (g y) = geometricPoint Y y ≫ g := by
  obtain ⟨e, he⟩ := closure_equiv (g.residueFieldMap y).hom hy
  refine ⟨Scheme.Spec.mapIso e.toCommRingCatIso.op, ?_⟩
  change Spec.map e.toCommRingCatIso.hom ≫ geometricPoint X (g y) = _
  unfold geometricPoint
  rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField y,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext r
  exact he r

/-- A chosen comparison for each algebraic residue extension. -/
def residueIso (ℓ : ℕ) [Fact ℓ.Prime] (g : Y ⟶ X) (y : Y)
    (hy : (g.residueFieldMap y).hom.IsIntegral) :
    fiber ℓ X (g y) ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y :=
  pointIso g (exists_pointIso g y hy).choose.hom (exists_pointIso g y hy).choose_spec ℓ

theorem residueIso_pullsGerms (ℓ : ℕ) [Fact ℓ.Prime] (g : Y ⟶ X) (y : Y)
    (hy : (g.residueFieldMap y).hom.IsIntegral) : PullsGerms g (residueIso ℓ g y hy) :=
  pointIso_pullsGerms g (exists_pointIso g y hy).choose.hom (exists_pointIso g y hy).choose_spec ℓ

end capSections

namespace derivedCap
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable [TopologicalSpace.NoetherianSpace X] {H A : Db ℓ X}

/-- Local lifts suffice over an algebraic residue extension without a
separate fibre comparison or tensor compatibility hypothesis. -/
theorem HasCapLiftsAt.equivariant_of_residue [TopologicalSpace.NoetherianSpace Y]
    (lift : HasCapLiftsAt ℓ Y y) (g : Y ⟶ X) (hx : g y = x)
    (hy : (g.residueFieldMap y).hom.IsIntegral)
    (hg : IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h)
    (c : H ⊗ A ⟶ A)
    {Γ : Type v} (φ : Γ → End A) (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    HasEquivariantCaps ℓ φ x V := by
  subst x
  exact lift.equivariant_of_germs g rfl _ (capSections.residueIso_pullsGerms ℓ g y hy)
    hg c φ symm gen

end derivedCap
end Langlands.Ngo.Nonstandard
