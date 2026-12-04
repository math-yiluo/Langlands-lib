import Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionProof
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataReductionProof
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # Spherical eigenvectors supplied by a finite induced constituent -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Unramified RestrictionSplitCentre
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject sphericalSubgroup)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents hasSphericalSpectrum_padicObject)

variable {F : Type} [Field F] [NumberField F]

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

variable {r : ℕ} {p : Langlands.Global.FinitePlace F}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A subspace contains a nonzero spherical vector with the given standard
Satake scalars. -/
def HasStandardHeckeEigenvector (σ : Representation ℂ (FiniteLocalGL F (r + 1) p) V)
    (P : Submodule ℂ V) (t : Eigenvalues (r + 1)) : Prop :=
  ∃ x : Langlands.fixedVectors (Langlands.smoothPart σ) (sphericalSubgroup (padicField p) r),
    x.val.val ∈ P ∧ x ≠ 0 ∧ ∀ i : Fin (r + 2),
      smoothSphericalHeckeAction σ (standardHeckeElement (padicField p) r i) x =
        standardHeckeScalar (padicField p) t i • x

/-- An injectively embedded spherical representation supplies its spherical
eigenvector in the receiving representation. -/
theorem hasStandardHeckeEigenvector_of_intertwining
    (σ : Representation ℂ (FiniteLocalGL F (r + 1) p) V) (P : Submodule ℂ V)
    (A : AutomorphicObject.{0, 0} (padicField p) r.succPNat) (t : Eigenvalues (r + 1))
    (ht : HasSphericalHeckeSpectrum (padicField p) A t)
    (f : A.obj.representation.IntertwiningMap σ) (hf : Function.Injective f.toLinearMap)
    (hfP : ∀ a, f.toLinearMap a ∈ P) : HasStandardHeckeEigenvector σ P t := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht.1
  let a' : Langlands.fixedVectors A.obj.representation (sphericalSubgroup (padicField p) r) :=
    ⟨a, ha⟩
  let T := Langlands.smoothLift A.obj.isSmooth f
  let x := Langlands.fixedVectorsMap T (sphericalSubgroup (padicField p) r) a'
  refine ⟨x, hfP a, ?_, fun i => ?_⟩
  · intro hx
    apply ha0
    apply hf
    rw [map_zero]
    exact congrArg (fun z => z.val.val) hx
  · have hnat : smoothSphericalHeckeAction σ (standardHeckeElement (padicField p) r i) x =
        Langlands.fixedVectorsMap T (sphericalSubgroup (padicField p) r)
          (standardHeckeOperator (padicField p) A i a') :=
      (@Hecke.cornerAction_intertwiner (FiniteLocalGL F (r + 1) p) _
        ((padicField p).canonicalGeneralLinearTopology (r + 1))
        ((padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)) _ _ _ _ _ _ _ _
        (sphericalHaar (padicField p) r) _
        A.obj.representation A.obj.isSmooth (sphericalOpenSubgroup (padicField p) r)
        (sphericalOpenSubgroup_isCompact (padicField p) r)
        (Langlands.smoothPart σ) (Langlands.isSmooth_smoothPart σ) T
        (standardHeckeElement (padicField p) r i) a').symm
    rw [hnat, ht.2 i a', map_smul]

open Langlands.GroupScheme

private local instance (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance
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

/-- At almost every place the given finite induced constituent yields a
nonzero spherical eigenvector in the actual canonical summand, with spectrum
the sum of the supplied block spectra. -/
theorem IsCanonicalL2SummandRealization.eventually_hasStandardHeckeEigenvector
    [CompactSpace (AdeleQuotient F)] {k : ℕ} {n : Fin k → ℕ} {hn : ∑ i, (n i + 1) = r + 1}
    {Q : IrreducibleOperatorSubquotient F r}
    {P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))}
    {j : Q.Space →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))}
    (hj : IsCanonicalL2SummandRealization P Q j)
    {T : ∀ i, CuspidalOperatorRealization F (n i)}
    (T₀ : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i)) (hQ : IsFiniteInducedConstituent hn T₀ h Q) :
    ∀ᶠ v in cofinite, ∀ hv : v ∉ (SpectralSystem.finiteSum (fun i => (T₀ i).spectralSystem)).exceptional,
      ∃ α : Eigenvalues (r + 1),
        (α : Multiset ℂˣ) = ∑ i,
          ((T₀ i).spectralSystem.eigenvalues v
            (SpectralSystem.not_mem_exceptional (fun l => (T₀ l).spectralSystem) v hv i) :
            Multiset ℂˣ) ∧
        HasStandardHeckeEigenvector (canonicalL2LocalAction F r v) P α := by
  classical
  obtain ⟨A, E, hsub, hsph, hemb⟩ := hQ
  filter_upwards [E.eventually_cofinite_notMem] with v hvE
  intro hv
  let hvᵢ (i : Fin k) : v ∉ (T₀ i).exceptional :=
    SpectralSystem.not_mem_exceptional (fun l => (T₀ l).spectralSystem) v hv i
  obtain ⟨α, hα, hsum⟩ :=
    ProductInducedSpectrum.exists_hasSphericalSpectrum_of_isSubquotientOf_productInduced
      (padicField v) r k n hn
      (fun i => ((T₀ i).localComponent v).padicObject (h i v).1 (h i v).2)
      (fun i => (T₀ i).spectralSystem.eigenvalues v (hvᵢ i))
      (fun i => hasSphericalSpectrum_padicObject (T₀ i) (h i) v (hvᵢ i))
      (A v) (hsph v hvE) (hsub v)
  obtain ⟨f, hf⟩ := hemb v
  obtain ⟨f', hf', hfP⟩ := hj.exists_localIntertwining v f hf
  exact ⟨α, hsum, hasStandardHeckeEigenvector_of_intertwining (canonicalL2LocalAction F r v)
    P (A v) α ((sphericalHeckeComparison (padicField v) r (A v) α).mp hα) f' hf' hfP⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
