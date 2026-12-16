import Langlands.AlgebraicGeometry.DvrFiniteFlatLifting

/-! # Equivariant approximation for finite flat families over a complete DVR -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

noncomputable section

namespace Langlands.AlgebraicGeometry

/-- Apply a parameterized operation preserving `π` to a point of a pullback of `π`. -/
def actOnFiber {S W T C B Z : Scheme.{u}} {w : W ⟶ S} {π : T ⟶ C} {c : C ⟶ S}
    {a : B ⟶ C} (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (g : Z ⟶ W) (x : Z ⟶ pullback a π)
    (h : g ≫ w = (x ≫ pullback.snd a π) ≫ π ≫ c) : Z ⟶ pullback a π :=
  pullback.lift (x ≫ pullback.fst a π) (pullback.lift g (x ≫ pullback.snd a π) h ≫ μ)
    (by rw [Category.assoc, pullback.condition, Category.assoc, hμ, pullback.lift_snd_assoc,
      Category.assoc])

/-- Commutation with the induced operation on points over every test scheme. -/
def IntertwinesFiberAction {S W T C B : Scheme.{u}} {w : W ⟶ S} {π : T ⟶ C} {c : C ⟶ S}
    {a a' : B ⟶ C} (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (f : pullback a π ⟶ pullback a' π) : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ W) (x : Z ⟶ pullback a π)
    (h : g ≫ w = (x ≫ pullback.snd a π) ≫ π ≫ c)
    (h' : g ≫ w = ((x ≫ f) ≫ pullback.snd a' π) ≫ π ≫ c),
    actOnFiber μ hμ g x h ≫ f = actOnFiber μ hμ g (x ≫ f) h'

/-- An equivariant isomorphism over `B` with the canonical reduction through index `m`. -/
def IsAdicCoverIso {R : Type u} [CommRing R] (I : Ideal R) (m : ℕ)
    {W T C B : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of R)} {π : T ⟶ C}
    {c : C ⟶ Spec (CommRingCat.of R)} (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (b : B ⟶ Spec (CommRingCat.of R))
    {a a' : B ⟶ C} (e : pullback a π ≅ pullback a' π) : Prop :=
  e.hom ≫ pullback.fst a' π = pullback.fst a π ∧
  IntertwinesFiberAction μ hμ e.hom ∧
  ∀ (j : ℕ), j ≤ m → ∀ (Z : Scheme.{u}) (x : Z ⟶ pullback a π),
    FactorsModPow I j (x ≫ pullback.fst a π ≫ b) →
    x ≫ e.hom ≫ pullback.snd a' π = x ≫ pullback.snd a π

/-- The projection from the cover with parameter `r ≫ a` to the one with parameter `a`. -/
def restrictCover {T C B D : Scheme.{u}} (π : T ⟶ C) (a : B ⟶ C) (r : D ⟶ B) :
    pullback (r ≫ a) π ⟶ pullback a π :=
  pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])

/-- Equivariant approximation over every finite flat base extension, with compatibility
upon further restriction along arbitrary base maps. -/
def DvrEquivariantApproximationStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W T C : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of R)) (π : T ⟶ C)
    (c : C ⟶ Spec (CommRingCat.of R)) (μ : pullback w (π ≫ c) ⟶ T)
    (hμ : μ ≫ π = pullback.snd _ _ ≫ π) (a : Spec (CommRingCat.of R) ⟶ C),
    IsFinite w → Flat w → IsFinite π → Flat π → a ≫ c = 𝟙 _ →
    Etale (pullback.snd (pullback.fst a π) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) →
    ∀ m : ℕ, ∃ N : ℕ, m < N ∧
      ∀ (B : Scheme.{u}) (b : B ⟶ Spec (CommRingCat.of R)) (a' : B ⟶ C),
        IsFinite b → Flat b → a' ≫ c = b →
        (∀ (Z : Scheme.{u}) (z : Z ⟶ B), FactorsModPow (maximalIdeal R) N (z ≫ b) →
          z ≫ a' = z ≫ b ≫ a) →
        ∃ e : pullback a' π ≅ pullback (b ≫ a) π,
          IsAdicCoverIso (maximalIdeal R) m μ hμ b e ∧
          ∀ (D : Scheme.{u}) (r : D ⟶ B),
            ∃ e' : pullback (r ≫ a') π ≅ pullback (r ≫ b ≫ a) π,
              IsAdicCoverIso (maximalIdeal R) m μ hμ (r ≫ b) e' ∧
              e'.hom ≫ restrictCover π (b ≫ a) r = restrictCover π a' r ≫ e.hom

end Langlands.AlgebraicGeometry
