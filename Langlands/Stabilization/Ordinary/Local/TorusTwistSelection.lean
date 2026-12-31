import Langlands.Stabilization.Ordinary.Local.TorusTwistCopies

/-! # Selecting full places for prescribed local torus classes -/

open AlgebraicGeometry NumberField IsDedekindDomain Langlands.GroupScheme
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Ordinary.Local

/-- For a torus of rank `r` split in degree `d`, there are at most `d ^ r`
characters of the global component group. From sufficiently many prescribed
classes at full places, select `3 * d` with equal values and trivial product. -/
def TorusTwistSelectionStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp),
    let TE := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T
    let d := Module.finrank F E
    let r := Module.finrank ℤ (cocharacterLattice TE)
    IsSplitTorus TE.toGrp →
    Nat.card (Components (geometricAction F T) →* ℂˣ) ≤ d ^ r ∧
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v ∈ S, ∃ P : FullCompletion F E, P.v = v) → d ^ r * (3 * d) < S.card →
      ∀ x : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T,
        ∃ U : Finset (HeightOneSpectrum (𝓞 F)), U ⊂ S ∧ U.card = 3 * d ∧ 3 ≤ U.card ∧
          (∀ u ∈ U, ∀ v ∈ U, SameTorusValues F T hT u v (x u) (x v)) ∧
          ∃ c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T,
            (∀ v ∈ U, c v = x v) ∧ (∀ v ∉ U, c v = 1) ∧ RealizesTorusTwist F T c 1

end Langlands.Stabilization.Ordinary.Local
