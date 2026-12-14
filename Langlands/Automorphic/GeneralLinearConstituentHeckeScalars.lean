import Langlands.Automorphic.GeneralLinearConstituentHeckeEigenvector
import Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterProof
import Langlands.Global.FiniteAdelicGL.OpenSubgroupInduction
import Langlands.Global.FiniteAdelicGL.PadicComparison

/-! # Standard Hecke scalars on each vector of a realized summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Global Langlands.Unramified RestrictionSplitCentre
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject sphericalSubgroup)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents hasSphericalSpectrum_padicObject)

variable {F : Type} [Field F] [NumberField F]
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    MeasurableSpace (FiniteLocalGL F n p) := borel _
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (sphericalHaar (padicField p) r).IsHaarMeasure := sphericalHaar_isHaar (padicField p) r
private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _


variable {r : ℕ} {v : Langlands.Global.FinitePlace F}
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "σ" => canonicalL2LocalAction F r v
local notation "K" => sphericalSubgroup (padicField v) r
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter
  (isConnectedReductive_generalLinear F (Fin (r + 1)))

/-- An ambient vector lies in the spherical space and satisfies the standard
Hecke equations there. The zero vector is allowed. -/
def HasStandardHeckeScalars (v : Langlands.Global.FinitePlace F) (x : H) (α : Eigenvalues (r + 1)) : Prop :=
  ∃ y : Langlands.fixedVectors (Langlands.smoothPart (canonicalL2LocalAction F r v))
      (sphericalSubgroup (padicField v) r), y.val.val = x ∧
    ∀ i : Fin (r + 2), smoothSphericalHeckeAction (canonicalL2LocalAction F r v)
      (standardHeckeElement (padicField v) r i) y = standardHeckeScalar (padicField v) α i • y


theorem HasStandardHeckeEigenvector.scalars {α : Eigenvalues (r + 1)}
    {P : Submodule ℂ H}
    (h : HasStandardHeckeEigenvector (F := F) (p := v) (r := r) (V := H) σ P α)
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation π P)
    {x : H} (hx : x ∈ P) (hfix : x ∈ Langlands.fixedVectors σ K) :
    HasStandardHeckeScalars v x α := by
  obtain ⟨a, ha, ha0, he⟩ := h
  have ha' : a.val.val ≠ 0 := fun e => ha0 (Subtype.ext (Subtype.ext e))
  obtain ⟨χ, -, hχ⟩ := generalLinearL2SphericalHeckeCharacter F r v P hP
    ⟨a.val.val, ha, ha', fun g => congrArg Subtype.val (a.property g)⟩
  let y : Langlands.fixedVectors (Langlands.smoothPart σ) K :=
    ⟨⟨x, sphericalOpenSubgroup (padicField v) r, hfix⟩, fun g => Subtype.ext (hfix g)⟩
  refine ⟨y, rfl, fun i => ?_⟩
  have heq : χ (standardHeckeElement (padicField v) r i) = standardHeckeScalar (padicField v) α i := by
    apply smul_left_injective ℂ ha'
    exact congrArg (fun z => z.val.val) ((hχ (standardHeckeElement (padicField v) r i) a ha).symm.trans (he i))
  exact (hχ _ y hx).trans (congrArg (fun c : ℂ => c • y) heq)

set_option maxHeartbeats 2700000 in
theorem IsCanonicalL2SummandRealization.eventually_hasStandardHeckeScalars
    [CompactSpace (AdeleQuotient F)] {k : ℕ} {n : Fin k → ℕ} {hn : ∑ i, (n i + 1) = r + 1}
    {P : Submodule ℂ H} {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization (F := F) (r := r) P Q j)
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation π P)
    {T : ∀ i, CuspidalOperatorRealization F (n i)}
    (T₀ : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i)) (hQ : IsFiniteInducedConstituent hn T₀ h Q)
    (x : Q.Space) :
    ∀ᶠ p in cofinite, ∀ hp : p ∉ (SpectralSystem.finiteSum (fun i => (T₀ i).spectralSystem)).exceptional,
      ∃ α : Eigenvalues (r + 1),
        (α : Multiset ℂˣ) = ∑ i, ((T₀ i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (T₀ l).spectralSystem) p hp i) : Multiset ℂˣ) ∧
        HasStandardHeckeScalars p (j x) α := by
  have hx : j x ∈ P := by
    rw [← hj.2.2.2.1]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self j x)
  filter_upwards [hj.eventually_hasStandardHeckeEigenvector T₀ h hQ,
    FiniteAdelicGL.eventually_fixed_localIntegral Q.subquotient.finiteRepresentation_isSmooth x]
    with p hp hfix
  intro hv
  obtain ⟨α, ha, he⟩ := hp hv
  refine ⟨α, ha, HasStandardHeckeEigenvector.scalars (v := p) (r := r) (P := P) he hP hx ?_⟩
  intro g
  exact (hj.2.2.2.2 p g.val x).symm.trans (congrArg j (hfix g.val ((congrArg (fun U : Subgroup _ => g.val ∈ U)
    (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F p r)).mpr g.property)))

end Langlands.Automorphic.DiscreteHeckeIsolation
