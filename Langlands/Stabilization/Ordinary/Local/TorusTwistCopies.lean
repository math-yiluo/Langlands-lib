import Langlands.Stabilization.Ordinary.Local.TorusTwistExact
import Langlands.Stabilization.Ordinary.Local.FullCompletion

/-! # Global realization of repeated local torus classes -/

open AlgebraicGeometry NumberField IsDedekindDomain Langlands.GroupScheme
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Ordinary.Local

/-- Classes at two finite places give the same values on all globally fixed dual points. -/
def SameTorusValues (F : Type) [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (u v : HeightOneSpectrum (𝓞 F))
    (x : LocalTorusH1 F (u.adicCompletion F) T) (y : LocalTorusH1 F (v.adicCompletion F) T) : Prop :=
  ∀ κ : fixedDual (geometricAction F T),
    finiteTwistPairing F T hT u x (localComponent F T (finiteDecomposition F u) κ) =
    finiteTwistPairing F T hT v y (localComponent F T (finiteDecomposition F v) κ)

/-- Copy one local class to a finite set of full places by the normalized pairing.
The order of the local class determines when the family comes from a global cocycle. -/
def TorusTwistCopiesStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    ∀ (P : FullCompletion F E) (x : LocalTorusH1 F (P.v.adicCompletion F) T)
      (S : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v ∈ S, ∃ Q : FullCompletion F E, Q.v = v) →
      orderOf x ∣ Module.finrank F E ∧
      ∃! c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T,
        (∀ v ∈ S, SameTorusValues F T hT P.v v x (c v)) ∧
        (∀ v ∉ S, c v = 1) ∧
        (P.v ∈ S → c P.v = x) ∧
        (RealizesTorusTwist F T c 1 ↔ orderOf x ∣ S.card)

end Langlands.Stabilization.Ordinary.Local
