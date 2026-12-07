import Langlands.Geometry.FormalGroup.DieudonneModule
import Langlands.Geometry.FormalGroup.PDivisibleBaseChange
import Langlands.Geometry.FormalGroup.PDivisibleCartierDual
import Langlands.Geometry.FormalGroup.PDivisiblePadicScalars
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Contravariant Dieudonné theory of p-divisible groups -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p

/-- The data of the contravariant Dieudonné anti-equivalence, including the height
and étaleness comparisons. -/
structure DieudonneRealization where
  obj : Tower → DieudonneModule p k
  mapHom : ∀ G H : Tower, (G ⟶ H) ≃ₗ[ℤ_[p]] (obj H).Hom (obj G)
  map_id : ∀ G, (mapHom G G (𝟙 G)).val = LinearMap.id
  map_comp : ∀ (G H J : Tower) (f : G ⟶ H) (g : H ⟶ J),
    (mapHom G J (f ≫ g)).val = (mapHom G H f).val.comp (mapHom H J g).val
  essentiallySurjective : ∀ M : DieudonneModule p k, ∃ G, (obj G).Isomorphic M
  finrank_eq_height : ∀ (G : Tower) (h : ℕ), G.HasHeight h → Module.finrank W (obj G).X = h
  etale_iff : ∀ G, (∀ n, Etale (G.inclusions.obj n).X.hom) ↔ Function.Bijective (obj G).F

namespace DieudonneRealization

variable {p k}

section Duality

open GroupScheme.Cartier.FiniteDual

local instance levelFinite (G : Tower) (n : ℕ) : IsFinite (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).1
local instance levelFlat (G : Tower) (n : ℕ) : Flat (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).2.1
local instance levelFinitePresentation (G : Tower) (n : ℕ) :
    LocallyOfFinitePresentation (G.inclusions.obj n).X.hom :=
  (G.finiteLocallyFree n).2.2

private def dualInclusionMap {G H : Tower} (f : G ⟶ H) : H.dualInclusions ⟶ G.dualInclusions where
  app n := schemeDualMap (f.app n)
  naturality m n i := by
    change schemeDualMap (H.transfer i) ≫ schemeDualMap (f.app n) =
      schemeDualMap (f.app m) ≫ schemeDualMap (G.transfer i)
    rw [← schemeDualMap_comp, ← schemeDualMap_comp, f.transfer_naturality]

/-- Cartier duality on the finite levels gives Serre dual towers, and the Dieudonné
module of a Serre dual is naturally the Witt-linear dual with its adjoint operators. -/
def CompatibleWithDual (D : DieudonneRealization p k) : Prop :=
  ∃ (serreDual : Tower → Tower)
    (identify : ∀ G, (serreDual G).inclusions ≅ G.dualInclusions)
    (e : ∀ G, (D.obj (serreDual G)).X ≃ₗ[W] (D.obj G).dual.X),
    (∀ G, (D.obj (serreDual G)).Intertwines (D.obj G).dual (e G).toLinearMap) ∧
    ∀ (G H : Tower) (f : G ⟶ H) (x : (D.obj (serreDual G)).X),
      let fDual := PDivisibleGroup.Hom.ofNaturalTransformation
        ((identify H).hom ≫ dualInclusionMap f ≫ (identify G).inv)
      e H ((D.mapHom (serreDual H) (serreDual G) fDual).val x) =
        (e G x).comp (D.mapHom G H f).val

end Duality

/-- Extension of perfect fields corresponds naturally to scalar extension on Witt modules.
The Frobenius and Verschiebung comparisons on `1 ⊗ x` determine them by semilinearity. -/
def CompatibleWithBaseChange (D : DieudonneRealization p k) {K : Type u}
    [Field K] [CharP K p] [PerfectRing K p] [Algebra k K] (D' : DieudonneRealization p K) : Prop :=
  letI : Algebra W (WittVector p K) := (WittVector.map (algebraMap k K)).toAlgebra
  ∃ (e : ∀ G : Tower, (WittVector p K ⊗[W] (D.obj G).X) ≃ₗ[WittVector p K]
      (D'.obj (G.baseChange (S := K))).X),
    (∀ (G : Tower) (x : (D.obj G).X),
      e G (1 ⊗ₜ[W] (D.obj G).F x) = (D'.obj (G.baseChange (S := K))).F (e G (1 ⊗ₜ[W] x)) ∧
      e G (1 ⊗ₜ[W] (D.obj G).V x) = (D'.obj (G.baseChange (S := K))).V (e G (1 ⊗ₜ[W] x))) ∧
    ∀ (G H : Tower) (f : G ⟶ H) (x : (D.obj H).X),
      e G (1 ⊗ₜ[W] (D.mapHom G H f).val x) =
        (D'.mapHom _ _ (PDivisibleGroup.Hom.baseChangeMap (S := K) f)).val (e H (1 ⊗ₜ[W] x))

end DieudonneRealization

/-- Contravariant Dieudonné theory for p-divisible groups over perfect fields,
with Serre duality and perfect base change. -/
def PDivisibleDieudonneStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (D : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], DieudonneRealization p k),
      (∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], (D k).CompatibleWithDual) ∧
      ∀ (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p]
        [PerfectRing k p] [PerfectRing K p] [Algebra k K],
        (D k).CompatibleWithBaseChange (D K)

end Langlands
