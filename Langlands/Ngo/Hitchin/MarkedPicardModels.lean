import Langlands.Ngo.Hitchin.RegularPicardSheaves
import Langlands.Ngo.Hitchin.PointedMonodromy

/-!
# From single-curve Picard formulas to the pointed normalization strata

Combine the normalized split cameral description of the pair in §5.4
with the geometric cocharacter descriptions used in §5.5 of Ngô.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology

universe u v w d e f

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J : CommGroupScheme C.left}
  {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)
  {Ω : Type u} [Field Ω] {s : Spec (CommRingCat.of Ω) ⟶ B}

/-- A geometric input on one curve. Every modification with the indicated
character values has the prescribed component, and the image of the dual
of the cocharacter projection is exactly `U`. -/
def SinglePicardFormula [Smooth J.X.hom] (a : Parameter X C (Over.mk s))
    (x : Over.mk s ⟶ X) (t : Spec (CommRingCat.of Ω) ⟶ T.left)
    (r : Spec (CommRingCat.of Ω) ⟶ P.left) {K : Type e} [Field K]
    (U : Set (Multiplicative N →* Kˣ)) : Prop :=
  let Y := Over.mk (projection X (Over.mk s))
  let G := centralizer X J a
  letI := centralizer_smooth X J a
  ∀ [IsAffineHom G.X.hom], ∃ q : N →+ picardComponents Y G,
    Function.Surjective q ∧
    {κ : Multiplicative N →* Kˣ | ∃ χ : Multiplicative (picardComponents Y G) →* Kˣ,
      χ.comp q.toMultiplicative = κ} = U ∧
    ∀ (D : FramedModification X rs π P a x t r) (ν : N) (g : D.Q.K ⟶ G.X) (F : Picard X J a),
      HasCocharacterValues X a x t r R H D ν g →
      FppfTorsor.IsModification D.Q.i D.Q.j g F → picardClass Y G F = q ν

/-- The input from the two geometric component computations of §4.10.3,
with the inertia and stabilizer determined by the normalized split cover.
The hypothesis refers only to individual curves and their modifications. -/
def SplitPicardFormulas {W : Type d} [Group W] {D : Type f} [Group D] {φ : D →* MulAut W}
    {L : GroupScheme X.left} (F : DeckSections P L φ) (σ : SchemeAction L T)
    (hπ : σ.IsInvariant π) [Smooth J.X.hom] {J' : CommGroupScheme C.left} [Smooth J'.X.hom]
    (H' : RegularTorusChart rs π P J' M) (ρ : Representation ℤ (SemidirectProduct W D φ) N)
    {K : Type e} [Field K] (W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct W D φ)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ B)
    (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
    (t : Spec (CommRingCat.of Ω) ⟶ T.left) (r : Spec (CommRingCat.of Ω) ⟶ P.left),
    regularAt X rs a x = ⊤ → t ≫ π.left = mark X x ≫ a.left → r ≫ P.hom = x.left →
    ∀ Q, IsSplitCameralPair X π F σ hπ a t r Q →
      SinglePicardFormula X R H a x t r (componentDualPoints ρ W₀ Q) ∧
      SinglePicardFormula X R H' a x t r
        (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ))

/-- The single-curve formulas supply both pointed models for every choice
of mark, splitting frame and radicial stratification of the universal
normalization. The resulting labels are the geometric monodromy pairs. -/
def MarkedPicardModelsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (L : GroupScheme X.left) [IsFinite L.X.hom] [Etale L.X.hom]
      (σ : SchemeAction L T) (hπ : σ.IsInvariant π), SimplyTransitiveOver X rs π σ →
    ∀ (W : Type d) [Group W] [Finite W] (D : Type f) [Group D] [Finite D]
      (φ : D →* MulAut W) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
      (F : DeckSections P L φ), F.IsSplitting → IsUnit (Nat.card W : k) →
    ∀ (a : Parameter X C A) (J J' : CommGroupScheme C.left) [Smooth J.X.hom] [Smooth J'.X.hom]
      [IsAffineHom J.X.hom] [GeometricallyConnected (J.X.hom ∣_ rs)] (i : J' ⟶ J),
      IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
    ∀ (I : Type v) (M : Type w) [AddCommGroup M] (N : Type u) [AddCommGroup N]
      (R : RootDatum I M N) (H : RegularTorusChart rs π P J M) (H' : RegularTorusChart rs π P J' M)
      (ρ : Representation ℤ (SemidirectProduct W D φ) N)
      (K : Type e) [Field K] (W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct W D φ)),
      SplitPicardFormulas X R H F σ hπ H' ρ W₀ →
    (∀ x : Over.mk (𝟙 _) ⟶ X,
      let c := pointedParameter X rs a π x
      let z := fixedMark X x (pointedSpace X rs a π x)
      Nonempty (RigidifiedRepresentation X J c z) ∧ Nonempty (RigidifiedRepresentation X J' c z)) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    ∃ (Y : Scheme.{u}) (p : Y ⟶ (regularBase X rs a).left)
      (U : CameralNormalization X (regularParameter X rs a) σ π hπ p), U.IsUniversal ∧
      ∀ x : Over.mk (𝟙 _) ⟶ X,
        let g := (pointedNormalization X rs a π (fixedMark X x A) p).hom
        HasNormalizationStrata g ∧
        ∀ (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
          ∀ S : RadicialStratification g, ∃ E : MarkedPicardModels X rs a π P J J' R ρ W₀ x,
            E.r = r ∧ E.strata = S.strata ∧ E.full.chart = H ∧ E.neutral.chart = H' ∧
              IsPointedMonodromy X rs a π x F σ hπ r E.strata E.label

end Langlands.Ngo.Hitchin
