import Langlands.Ngo.Counting.CompactTranslation
import Langlands.Ngo.Counting.EquivariantInduction

/-! # Localization of the geometric twist formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u v

/-- An automorphism after base change to the algebraic closure. -/
abbrev GeometricIso (k : Type u) [Field k] (X : Over (Spec (.of k))) :=
  (geometricBaseChange k (AlgebraicClosure k)).obj X ≅
    (geometricBaseChange k (AlgebraicClosure k)).obj X

/-- Three graded operators commute with all maps of a localization sequence,
including the connecting maps. -/
def RespectsLocalization {K : Type*} [Field K] {A B C : ℤ → ModuleCat.{v} K}
    (f : ∀ n, A n →ₗ[K] B n) (g : ∀ n, B n →ₗ[K] C n)
    (δ : ∀ n m : ℤ, n + 1 = m → C n →ₗ[K] A m)
    (a : ∀ n, Module.End K (A n)) (b : ∀ n, Module.End K (B n)) (c : ∀ n, Module.End K (C n)) :
    Prop :=
  (∀ n, b n ∘ₗ f n = f n ∘ₗ a n) ∧
  (∀ n, c n ∘ₗ g n = g n ∘ₗ b n) ∧
  ∀ n m h, a m ∘ₗ δ n m h = δ n m h ∘ₗ c n

/-- Graded compact support data on finite type models over `k`, including
pullbacks by geometric automorphisms and the model Frobenius action. -/
structure CompactExtension (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k] where
  H : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom],
    ℤ → ModuleCat.{u + 1} (PadicAlgCl ℓ)
  F : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (i : ℤ),
    Module.End (PadicAlgCl ℓ) (H X i)
  pull : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom],
    GeometricIso k X →
      ∀ i, Module.End (PadicAlgCl ℓ) (H X i)
  finite : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (i : ℤ),
    FiniteDimensional (PadicAlgCl ℓ) (H X i)
  bounded : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom],
    ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (H X i)
  bijective : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (i : ℤ),
    Function.Bijective (F X i)
  pull_refl : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (i : ℤ),
    pull X (Iso.refl _) i = 1
  pull_trans : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (e d : GeometricIso k X) (i : ℤ),
    pull X (e ≪≫ d) i = pull X e i * pull X d i
  conjugate : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (e d : GeometricIso k X),
    let Φ := baseChangeModelFrobenius (AlgebraicClosure k) X 1 (𝟙 X)
    Φ ≫ e.hom = d.hom ≫ Φ → ∀ i, F X i * pull X e i = pull X d i * F X i

namespace CompactExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] (D : CompactExtension ℓ k)

/-- Degreewise comparison with lower shriek of the unit on separated schemes. -/
def AgreesOnSeparated [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (i : ℤ), let Y := (geometricBaseChange k (AlgebraicClosure k)).obj X
    ∃ e : D.H X i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ Y i,
      (∀ x, e (D.F X i x) = compactFrobenius ℓ X i (e x)) ∧
      ∀ (t : GeometricIso k X) x, e (D.pull X t i x) = compactMap ℓ i t.hom (e x)

/-- Equivariant localization for a separated open and its reduced complement. -/
def HasLocalization : Prop :=
  ∀ (X U Z : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsReduced Z.left]
    (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion i.left],
    Set.range i.left = (Set.range j.left)ᶜ →
    ∃ (f : ∀ n, D.H U n →ₗ[PadicAlgCl ℓ] D.H X n)
      (g : ∀ n, D.H X n →ₗ[PadicAlgCl ℓ] D.H Z n)
      (δ : ∀ n m : ℤ, n + 1 = m → D.H Z n →ₗ[PadicAlgCl ℓ] D.H U m),
      (∀ n, Function.Exact (f n) (g n)) ∧
      (∀ n m h, Function.Exact (g n) (δ n m h)) ∧
      (∀ n m h, Function.Exact (δ n m h) (f m)) ∧
      RespectsLocalization f g δ (D.F U) (D.F X) (D.F Z) ∧
      let B := geometricBaseChange k (AlgebraicClosure k)
      ∀ (u : GeometricIso k U) (x : GeometricIso k X) (z : GeometricIso k Z),
        u.hom ≫ B.map j = B.map j ≫ x.hom →
        z.hom ≫ B.map i = B.map i ≫ x.hom →
        RespectsLocalization f g δ (D.pull U u) (D.pull X x) (D.pull Z z)

/-- The pullback by geometric translation in the extended groups. -/
def translation (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G.toGrp X) (i : ℤ)
    (p : geometricPoints k G) : Module.End (PadicAlgCl ℓ) (D.H X i) :=
  D.pull X (geometricTranslation k G a p) i

end CompactExtension

/-- The twist formula and descent to components extend from separated schemes
to any compact support data with separated comparison and localization. -/
def LocalizationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (D : CompactExtension ℓ k), D.AgreesOnSeparated → D.HasLocalization →
    ∀ (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
      (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      (a : SchemeAction G.toGrp X),
      let c := componentProjection k G
      let σ := geometricFrobeniusOnPoints k G.toGrp
      (∀ i, ∃ ρ : componentGroup k G →* Module.End (PadicAlgCl ℓ) (D.H X i),
        ∀ p, ρ (c p) = D.translation G a i p ∧ D.F X i * ρ (c p) = ρ (c (σ p)) * D.F X i) ∧
      ∀ (p : geometricPoints k G) (n : ℕ), 0 < n →
        Finite (DegreeFixedTwist k G a p n) ∧
        (Nat.card (DegreeFixedTwist k G a p n) : PadicAlgCl ℓ) =
          ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
            (D.translation G a i p⁻¹ * D.F X i ^ n)

end Langlands.Ngo.Counting
