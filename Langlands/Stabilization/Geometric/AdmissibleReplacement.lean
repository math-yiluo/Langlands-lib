import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Geometric.GeometricLocalization

/-! # Admissible replacement on rational semisimple parts -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

/-- Local continuity of the generalized Weyl coefficients on the height
domain and invariance of the tuple under the central torus. -/
def GlobalCentralTorus.WeylRegularity (Z : GlobalCentralTorus G) (S : Finset (Place F)) : Prop :=
  letI := GeometricTests.domainTopology Z S
  (∀ w : S, Continuous (G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S)) ∧
  ∀ (y : Z.Domain S) (t : Z.Points S),
    G.weylTuple S ⟨y.1, Z.embedAt S y.1 t * y.2.val⟩ =
      G.weylTuple S (GeometricTests.forgetHeight Z S y)

/-- The locus has one diagonal Weyl tuple, which is admissible at `S`. -/
def GlobalCentralTorus.Character.RationalAdmissible (ζ : Z.Character) (S : Finset (Place F))
    (p : ζ.Part S) : Prop :=
  ∃ a : Polynomial F, Admissible F S {localizePolynomial F S a} ∧
    ∀ x ∈ ζ.locus S p, G.weylTuple S x = localizePolynomial F S a

/-- One admissible test suffices to reproduce the germs along the whole
specified family of parts. -/
def DistributionBasis.AdmissibleReplacement (D : DistributionBasis ζ S T)
    (P : Set (ζ.Part S)) : Prop :=
  ∀ f : T.space, ∃ g ∈ T.adm, T.support g ⊆ T.support f ∧
    (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
    ∀ p ∈ P, Disjoint (T.support (f - g)) (ζ.locus S p)

open GeometricTests in
/-- Admissible replacement at a finite place already in the set of places.
The second assertion specializes the first to the Hecke space. -/
def AdmissibleReplacementStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F) (Z : GlobalCentralTorus G)
    (ζ : Z.Character) (S : Finset (Place F)) (v : FinitePlace F) (hv : Sum.inr v ∈ S),
    let w : S := ⟨Sum.inr v, hv⟩
    Z.WeylRegularity S →
    (∀ (T : GeometricTests ζ S) (D : DistributionBasis ζ S T),
      T.CompactModTorus → T.WeylCutoffs w → D.StableFibreKernels w →
      ∀ P, T.LocallyFinite P → (∀ p ∈ P, ζ.RationalAdmissible S p) → D.AdmissibleReplacement P) ∧
    ∀ (harch : ∀ q : InfinitePlace F, Sum.inl q ∈ S)
      (hZ : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (K : ArchCompact Z S)
      (D : DistributionBasis ζ S (hecke ζ S harch hZ K)) (Q : GlobalCentre G),
      UnipotentLocalizationStatement F G Z ζ S _ D Q (hecke_translationInvariant ζ S harch hZ K Q)
        v hv (hecke_compactModTorus ζ S harch hZ K) (hecke_stableCutoffs ζ S harch hZ K v hv) →
      D.RegularNormalization → ∀ P, (hecke ζ S harch hZ K).LocallyFinite P →
        (∀ p ∈ P, ζ.RationalAdmissible S p) → D.AdmissibleReplacement P

end Langlands.Stabilization.Geometric
