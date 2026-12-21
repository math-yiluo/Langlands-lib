import Langlands.Ngo.Hitchin.Delta

/-! # Reduced strata of constant cameral defect -/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- A finite range of defects, with each level realized by an open subscheme
of the reduced closed upper locus. The level tests reduced families. -/
def HasDeltaLoci (B : Scheme.{u}) (δ : B → ℕ) : Prop :=
  (Set.range δ).Finite ∧ ∀ m : ℕ,
    IsClosed {b | m ≤ δ b} ∧ IsLocallyClosed (deltaStratum (A := B) δ m) ∧
    ∃ (Z : Scheme.{u}) (i : Z ⟶ B) (V : Z.Opens),
      IsReduced Z ∧ IsClosedImmersion i ∧ Set.range i = {b | m ≤ δ b} ∧
      Set.range (V.ι ≫ i) = deltaStratum (A := B) δ m ∧
      ∀ (T : Scheme.{u}) [IsReduced T] (g : T ⟶ B) [QuasiCompact g],
        (∀ t, δ (g t) = m) ↔ ∃! h : T ⟶ V.toScheme, h ≫ V.ι ≫ i = g

/-- The defect loci of Ngô §§5.6.1–2 and 5.6.5–6 on the generically regular
base and after pullback. On any radicial stratification for the pulled-back
normalization space the defect is antitone in the stratum index. -/
def CameralDeltaLociStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (G : GroupScheme X.left) [IsFinite G.X.hom] [Etale G.X.hom]
      (ρ : SchemeAction G T) (hπ : ρ.IsInvariant π) (a : Parameter X C A)
      (W : Type v) [Group W] [Finite W] (D : Type w) [Group D] [Finite D] (φ : D →* MulAut W)
      (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom] (F : DeckSections P G φ)
      (L : Type z) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)),
      (Nat.card W : k) ≠ 0 →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (CommRingCat.of Ω) ⟶ P.left) (d : D),
        q ≫ (F.deck d).asIso.hom.left = q → d = 1) →
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let U := regularBase X rs a
      let Δ := cameralDelta X rs a ρ π hπ P F κ
      let δ := deltaAtPoint U.left Δ
      DeltaExtensionInvariant U.left Δ ∧
      ∀ (B : Scheme.{u}) (r : B ⟶ U.left),
        HasDeltaLoci B (fun b => δ (r b)) ∧
        ∀ (N : Scheme.{u}) (p : N ⟶ U.left)
          (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
          ∀ S : RadicialStratification (pullback.snd p r),
            ∃ d : S.strata.Index → ℕ, Antitone d ∧ ∀ b, δ (r b) = d (S.strata.label b)

end Langlands.Ngo.Hitchin
