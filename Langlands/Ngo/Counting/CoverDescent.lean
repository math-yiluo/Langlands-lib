import Langlands.LinearAlgebra.InvariantsLocalization
import Langlands.Ngo.Counting.Localization
import Langlands.Ngo.Counting.EtaleTransfer
import WeilConjectures.SixFunctors.ProEtale.GaloisCoverTrace

/-! # Finite étale descent by localization -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.LinearAlgebra

universe u

namespace CompactExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]

/-- Pullback along finite étale covers over `k`, compatible with Frobenius
and with automorphisms of the geometric cover. -/
structure EtalePullback (D : CompactExtension ℓ k) where
  map : ∀ {Y X : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left] (i : ℤ),
    D.H X i →ₗ[PadicAlgCl ℓ] D.H Y i
  frobenius : ∀ {Y X : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left] (i : ℤ) v,
    map r i (D.F X i v) = D.F Y i (map r i v)
  equivariant : ∀ {Y X : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left]
    (y : GeometricIso k Y) (x : GeometricIso k X),
    let B := geometricBaseChange k (AlgebraicClosure k)
    y.hom ≫ B.map r = B.map r ≫ x.hom →
    ∀ i v, map r i (D.pull X x i v) = D.pull Y y i (map r i v)

namespace EtalePullback

variable {D : CompactExtension ℓ k} (T : D.EtalePullback)

/-- On separated schemes the map agrees with pullback on lower shriek of
the unit under comparisons respecting geometric automorphisms upstairs. -/
def AgreesOnSeparated [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] : Prop :=
  ∀ {Y X : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left] (i : ℤ),
    let B := geometricBaseChange k (AlgebraicClosure k)
    ∃ (e : D.H X i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ (B.obj X) i)
      (d : D.H Y i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ (B.obj Y) i),
      (∀ v, d (T.map r i v) = geometricCompactMap ℓ k r i (e v)) ∧
      ∀ (y : GeometricIso k Y) v, d (D.pull Y y i v) = compactMap ℓ i y.hom (d v)

/-- Localization rows for a separated open and its reduced complement,
compatible with pullback to a cover and geometric automorphisms upstairs. -/
def HasLocalization : Prop :=
  ∀ {X U Z Y V W : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsReduced Z.left]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsReduced W.left]
    (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion i.left]
    (j' : V ⟶ Y) (i' : W ⟶ Y) [IsOpenImmersion j'.left] [IsClosedImmersion i'.left]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left]
    (s : V ⟶ U) [IsFinite s.left] [Etale s.left] [Surjective s.left]
    (t : W ⟶ Z) [IsFinite t.left] [Etale t.left] [Surjective t.left],
    Set.range i.left = (Set.range j.left)ᶜ →
    IsPullback j'.left s.left r.left j.left →
    IsPullback i'.left t.left r.left i.left →
    ∃ (a : LongExactRow (D.H U) (D.H X) (D.H Z))
      (b : LongExactRow (D.H V) (D.H Y) (D.H W)),
      a.Commutes b (T.map s) (T.map r) (T.map t) ∧
      let B := geometricBaseChange k (AlgebraicClosure k)
      ∀ (v : GeometricIso k V) (y : GeometricIso k Y) (w : GeometricIso k W),
        v.hom ≫ B.map j' = B.map j' ≫ y.hom →
        w.hom ≫ B.map i' = B.map i' ≫ y.hom →
        b.Commutes b (D.pull V v) (D.pull Y y) (D.pull W w)

end EtalePullback
end CompactExtension

/-- For a finite étale cover with a geometric covering action, pullback
identifies compactly supported cohomology with the fixed subspace. -/
def CoverDescentStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (D : CompactExtension ℓ k) (T : D.EtalePullback),
    T.AgreesOnSeparated → T.HasLocalization →
    ∀ {Y X : Over (Spec (.of k))}
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left]
      (Γ : Type u) [Group Γ] [Fintype Γ] (ρ : Γ → GeometricIso k Y),
      let h := (geometricBaseChange k (AlgebraicClosure k)).map r
      (∀ a, (ρ a).hom ≫ h = h) →
      (∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom) →
      ProEtale.IsGaloisAction h.left (fun a ↦ (ρ a).hom.left) →
      ∀ i, Function.Injective (T.map r i) ∧
        ∀ v, v ∈ LinearMap.range (T.map r i) ↔ ∀ a, D.pull Y (ρ a) i v = v

end Langlands.Ngo.Counting
