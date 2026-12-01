import Langlands.Correspondence.Laumon.FieldMonodromyRestriction

/-!
# Trivial monodromy along an embedding of separable closures

For a lisse sheaf `F` on a scheme `Y`, a point `g : Spec K → Y` and a field extension `L/K`,
an automorphism `σ` of the separable closure `Ω` of `K` acts trivially on the monodromy of the
pullback of `F` along `g` as soon as an automorphism `τ` of the separable closure `ΩL` of `L`
compatible with `σ` along a `K`-embedding `Ω → ΩL` acts trivially on the monodromy of the
pullback of `F` along `Spec L → Spec K → Y`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open ProEtale

variable {ℓ : ℕ} [Fact ℓ.Prime] {K L Ω ΩL : Type u} [Field K] [Field L] [Field Ω] [Field ΩL]
  [Algebra K L] [Algebra K ΩL] [Algebra L ΩL] [IsScalarTower K L ΩL]
  [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosure L ΩL]

/-- **Trivial monodromy descends along embeddings of separable closures.** Let `F` be a lisse
sheaf on `Y`, `g : Spec K → Y`, `L/K` a field extension, `ι : Ω → ΩL` a `K`-embedding of
separable closures, and `σ ∈ Gal(Ω/K)`, `τ ∈ Gal(ΩL/L)` with `ι ∘ σ = τ ∘ ι`. If `τ` acts
trivially on the monodromy of the pullback of `F` along `Spec L → Spec K → Y`, then `σ` acts
trivially on the monodromy of the pullback of `F` along `g`. -/
theorem fieldMonodromy_eq_one_of_embedding {Y : Scheme.{u}} (F : LisseSheaf ℓ Y)
    (g : Spec (.of K) ⟶ Y) (ι : Ω →ₐ[K] ΩL) (σ : Gal(Ω/K)) (τ : Gal(ΩL/L))
    (hστ : ∀ x, ι (σ x) = τ (ι x))
    (hτ : fieldMonodromy ℓ L ΩL
      (F.upperStar ℓ (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ g)) τ = 1) :
    fieldMonodromy ℓ K Ω (F.upperStar ℓ g) σ = 1 := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let G := F.upperStar ℓ g
  let i : F.upperStar ℓ (f ≫ g) ≅ G.upperStar ℓ f :=
    ObjectProperty.isoMk _ ((adicUpperStarComp ℓ f g).app F.obj)
  let e := FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ L ΩL).mapIso i)
  have h1 : ∀ w, fieldMonodromy ℓ L ΩL (G.upperStar ℓ f) τ w = w := by
    intro w
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    have h2 := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap τ v
    change e.toLinearEquiv (fieldMonodromy ℓ L ΩL (F.upperStar ℓ (f ≫ g)) τ v) =
      fieldMonodromy ℓ L ΩL (G.upperStar ℓ f) τ (e.toLinearEquiv v) at h2
    rw [← h2, hτ]
    rfl
  apply LinearMap.ext
  intro v
  apply (fieldMonodromyBaseChange (L := L) ι G).injective
  rw [fieldMonodromyBaseChange_commutes ι G σ τ hστ v, h1, Module.End.one_apply]

end Langlands.Henniart.Laumon
