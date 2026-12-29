import Langlands.Ngo.Nonstandard.GoodPicardRanks

/-! # Bounded defect opens for the paired cap comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Hitchin Langlands.AlgebraicGeometry DeltaCodimension

attribute [local instance] finite_weylGroup

section Opens
variable {S S' Z : Scheme.{u}} {δ : S → ℕ} {δ' : S' → ℕ}

/-- The complement of the closed upper locus at level `b + 1`. -/
def defectAtMost (h : HasDeltaLoci S δ) (b : ℕ) : S.Opens :=
  ⟨{x | δ x ≤ b}, by
    have he : {x | δ x ≤ b} = {x | b + 1 ≤ δ x}ᶜ := by
      ext x
      simp
    rw [he]
    exact (h.2 (b + 1)).1.isOpen_compl⟩

/-- Use separate defect bounds for two groups on a common base. -/
def commonDefectOpen (r : Z ⟶ S) (r' : Z ⟶ S') (h : HasDeltaLoci S δ) (h' : HasDeltaLoci S' δ')
    (b b' : ℕ) : Z.Opens :=
  r ⁻¹ᵁ defectAtMost h b ⊓ r' ⁻¹ᵁ defectAtMost h' b'

theorem commonDefectOpen_iff (r : Z ⟶ S) (r' : Z ⟶ S') (h : HasDeltaLoci S δ)
    (h' : HasDeltaLoci S' δ') (b b' : ℕ) {I : Scheme.{u}} (j : I ⟶ Z) :
    Set.range j.base ⊆ commonDefectOpen r r' h h' b b' ↔
      Set.range (j ≫ r).base ⊆ defectAtMost h b ∧ Set.range (j ≫ r').base ⊆ defectAtMost h' b' := by
  constructor
  · intro H
    constructor <;> rintro _ ⟨x, rfl⟩
    · exact (H ⟨x, rfl⟩).1
    · exact (H ⟨x, rfl⟩).2
  · rintro ⟨l, t⟩ _ ⟨x, rfl⟩
    exact ⟨l ⟨x, rfl⟩, t ⟨x, rfl⟩⟩

end Opens

private local instance smoothCurve {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

/-- Fix the bound before the line bundle and the mark. On every pullback of
the resulting open, realized Picard models supply the good cap ranks. -/
theorem boundedCapRanks
    (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (hx : StacksIsProjective X.hom)
    (G : GroupScheme (Spec (.of k))) [IsAffineHom G.X.hom] (pin : SplitPinning G)
    (hg : GoodCharacteristic k pin.base)
    {I : Type v} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
      [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
      {R : RootDatum I M N} [R.IsReduced] (i : RootPairing.Equiv pin.rootDatum R)
      {Θ : Type w} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
      (hα : PreservesPinningBase pin i α)
      (U : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : U.Dilation δ)
        (W : U.Weyl) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
        (s : τ.F.obj (op P)) (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P =>
          τ.F.map t.op s)
        (b : ℕ) : ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
        (n : ℤ) < Curve.degree X D →
        let C := E.twistedBase D
        let π := E.twistedCover D
        let rs := E.twistedRegular D
        let σ := W.twistedAction E D
        let hπ := W.twistedAction_invariant E D
        ∀ (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
          (e : (schemeYoneda _).obj A ≅ base X C),
          let a := evaluation X e
          let B := regularBase X rs a
          let Δ := cameralDelta X rs a σ π hπ P (W.deckSections s hs) (deckCharacterAction α)
          ∀ (x : A ⟶ X) (Q : (pointedBase X rs a π x).left.Opens),
            let p := Q.ι ≫ forgetToRegular X rs a π x
            ∃ hl : HasDeltaLoci Q.toScheme (fun y => deltaAtPoint B.left Δ (p y)),
              ∀ (Z L : Scheme.{u}) (r : Z ⟶ Q.toScheme) (j : L ⟶ Z),
                Set.range (j ≫ r).base ⊆ defectAtMost hl b →
                ∀ (ℓ : ℕ) [Fact ℓ.Prime] (T : Modules ℓ Z) (ω : CondensedQbarPairing ℓ Z T)
                  (d : ℕ) (J₀ : CommGroupScheme C.left),
                  (∀ y ∈ Set.range j.base, HasPicardCapRealization E D a J₀ ω d (r ≫ p) y) →
                  HasGoodCapRanks ω d p r j := by
  obtain ⟨n, hn⟩ := pointedGoodEscape k X hx G pin hg i hα U E W P s hs b
  refine ⟨n, ?_⟩
  intro D hD hd C π rs σ hπ A _ _ e a B Δ x Q p
  obtain ⟨hl, V, hV, incl⟩ := (hn D hD hd A e).2 x Q
  refine ⟨hl, ?_⟩
  intro Z L r j hj ℓ _ T ω d J₀ models
  have hg' : GoodCharacteristic k (pin.base.map i) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  exact HasGoodCapRanks.of_picard E D a J₀ (pin.base.map i) hg' W s hs hx
    (fun y hy => (hV y).mp (incl (hj hy))) models

end Langlands.Ngo.Nonstandard
