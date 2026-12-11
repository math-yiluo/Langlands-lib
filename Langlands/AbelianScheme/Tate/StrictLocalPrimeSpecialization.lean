import Langlands.AbelianScheme.Tate.PrimeTransport
import Langlands.AlgebraicGeometry.FiniteEtale.StrictLocalPath

/-! # Equivariant specialization on the rational prime Tate module -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace Langlands.AbelianScheme.Tate

open Langlands.AlgebraicGeometry.FiniteEtale

variable (R : Type u) [CommRing R] [HenselianLocalRing R]
  [IsSepClosed (IsLocalRing.ResidueField R)]

local notation "T" => Spec (CommRingCat.of R)

variable {S : Scheme.{u}} (q : T ⟶ S)
  {Ω Ξ : Type u} [Field Ω] [Field Ξ]
  (s : Spec (.of Ω) ⟶ T) (t : Spec (.of Ξ) ⟶ T)
  (hs : ∀ Y : Cover S, Finite (Fiber (s ≫ q) Y))
  (ht : ∀ Y : Cover S, Finite (Fiber (t ≫ q) Y))

/-- The strict local path identifies the loops coming from compatible
automorphisms of the two field points. -/
theorem pathConjugation_strictLocalPath {d : T ⟶ T} (hd : d ≫ q = q)
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} {b : Spec (.of Ξ) ≅ Spec (.of Ξ)}
    (ha : a.hom ≫ s = s ≫ d) (hb : b.hom ≫ t = t ≫ d)
    (has : a.hom ≫ (s ≫ q) = s ≫ q) (hbt : b.hom ≫ (t ≫ q) = t ≫ q) :
    pathConjugation (strictLocalPath R q s t hs ht) (pointPrecompositionAut (hs := hs) has) =
      pointPrecompositionAut (hs := ht) hbt := by
  let e := strictLocalPath R q s t hs ht
  let g := pointPrecompositionAut (hs := hs) has
  let k := pointPrecompositionAut (hs := ht) hbt
  have he : g.asIso.hom ≫ e.hom = e.hom ≫ k.asIso.hom :=
    strictLocalPath_equivariant R q s t hs ht hd ha hb has hbt
  apply Aut.ext
  change e.symm ≪≫ g.asIso ≪≫ e = k.asIso
  apply Iso.ext
  change e.inv ≫ g.asIso.hom ≫ e.hom = k.asIso.hom
  rw [he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

namespace PrimeAdic

variable (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- Specialize rational prime Tate vectors along the path defined by unique
extension of finite étale sections over the common strictly henselian ring. -/
def rationalStrictLocalSpecialization :
    Rational A (Over.mk (s ≫ q)) p ≃ₗ[ℚ_[p]] Rational A (Over.mk (t ≫ q)) p :=
  rationalTransport htor A p hu (strictLocalPath R q s t hs ht)

/-- Specialization intertwines integer powers of the compatible point loops,
including the inverse monodromy action. -/
theorem rationalStrictLocalSpecialization_monodromy {d : T ⟶ T} (hd : d ≫ q = q)
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} {b : Spec (.of Ξ) ≅ Spec (.of Ξ)}
    (ha : a.hom ≫ s = s ≫ d) (hb : b.hom ≫ t = t ≫ d)
    (has : a.hom ≫ (s ≫ q) = s ≫ q) (hbt : b.hom ≫ (t ≫ q) = t ≫ q)
    (m : ℤ) (x : Rational A (Over.mk (s ≫ q)) p) :
    rationalStrictLocalSpecialization R q s t hs ht htor A p hu
        (rationalMonodromy (s ≫ q) hs htor A p hu
          (pointPrecompositionAut (hs := hs) has ^ m) x) =
      rationalMonodromy (t ≫ q) ht htor A p hu
        (pointPrecompositionAut (hs := ht) hbt ^ m)
        (rationalStrictLocalSpecialization R q s t hs ht htor A p hu x) := by
  unfold rationalStrictLocalSpecialization
  rw [rationalTransport_monodromy, map_zpow,
    pathConjugation_strictLocalPath R q s t hs ht hd ha hb has hbt]

end PrimeAdic

end Langlands.AbelianScheme.Tate
