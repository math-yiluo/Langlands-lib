import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open ProEtale

variable (ℓ : ℕ) [Fact ℓ.Prime] (K L Ω : Type u) [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsSepClosure K Ω] [IsSepClosure L Ω]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- **Restriction of field monodromy.** For a field extension `L/K` with a common separable
closure `Ω`, the monodromy of the pullback of a lisse sheaf `G` on `Spec K` to `Spec L` is the
restriction of the monodromy of `G` along `Ω ≃ₐ[L] Ω → Ω ≃ₐ[K] Ω`. -/
def fieldMonodromyRestrictionEquiv (G : LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ L Ω (G.upperStar ℓ f))
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom K)
        (fieldMonodromyRepresentation ℓ K Ω G)) := by
  let ι := AlgHom.id K Ω
  let e := fieldMonodromyBaseChange (L := L) ι G
  refine Representation.Equiv.mk e.symm fun σ ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  have h : e (fieldMonodromy ℓ K Ω G (σ.restrictScalars K) v) =
      fieldMonodromy ℓ L Ω (G.upperStar ℓ f) σ (e v) :=
    fieldMonodromyBaseChange_commutes (L := L) ι G (σ.restrictScalars K) σ (fun _ ↦ rfl) v
  change e.symm (fieldMonodromy ℓ L Ω (G.upperStar ℓ f) σ (e v)) =
    fieldMonodromy ℓ K Ω G (σ.restrictScalars K) (e.symm (e v))
  simpa only [LinearEquiv.symm_apply_apply] using (congrArg e.symm h).symm

/-- **Restriction of field monodromy along a composite.** For a lisse sheaf `F` on a scheme `Y`
and a point `g : Spec K → Y`, the monodromy of the pullback of `F` along
`Spec L → Spec K → Y` is the restriction of the monodromy of the pullback along `g`. -/
def fieldMonodromyCompRestrictionEquiv {Y : Scheme.{u}} (g : Spec (.of K) ⟶ Y)
    (F : LisseSheaf ℓ Y) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ L Ω (F.upperStar ℓ (f ≫ g)))
      (FiniteRepresentation.restrict (AlgEquiv.restrictScalarsHom K)
        (fieldMonodromyRepresentation ℓ K Ω (F.upperStar ℓ g))) :=
  (FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ L Ω).mapIso
    (ObjectProperty.isoMk _ ((adicUpperStarComp ℓ f g).app F.obj)))).trans
    (fieldMonodromyRestrictionEquiv ℓ K L Ω (F.upperStar ℓ g))

end Langlands.Henniart.Laumon
