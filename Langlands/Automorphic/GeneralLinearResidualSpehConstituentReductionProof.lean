import Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionStatement

/-! # Proof of the reduction of the residual spectrum constituents to the cuspidal support

`generalLinearResidualSpehConstituentReduction` proves
`GeneralLinearResidualSpehConstituentReductionStatement.{uV}`: a realization of the summand by
automorphic forms and the cuspidal support of those forms at the finite places give the local
constituents of the summand at the unramified places. The paired Markdown describes the
argument. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.GroupScheme

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ)
    (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

open Langlands.Global in
/-- A realization `(Q, j)` of `P` turns an injective intertwining map from a representation of
`GL_{r+1}(F_v)` into the local restriction of `Q` into an injective intertwining map into the
local restriction of `L²([GL_{r+1}])`, with values in `P`. -/
theorem IsCanonicalL2SummandRealization.exists_localIntertwining {F : Type} [Field F]
    [NumberField F] {r : ℕ}
    {P : Submodule ℂ (MeasureTheory.Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))}
    {Q : IrreducibleOperatorSubquotient F r}
    {j : Q.Space →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))}
    (hj : IsCanonicalL2SummandRealization P Q j) (v : FinitePlace F) {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (FiniteLocalGL F (r + 1) v) W}
    (f : ρ.IntertwiningMap (Q.subquotient.localRepresentation v))
    (hf : Function.Injective f.toLinearMap) :
    ∃ f' : ρ.IntertwiningMap (canonicalL2LocalAction F r v),
      Function.Injective f'.toLinearMap ∧ ∀ x, f'.toLinearMap x ∈ P := by
  obtain ⟨-, hjinj, -, hclosure, hjloc⟩ := hj
  refine ⟨⟨j ∘ₗ f.toLinearMap, fun g => ?_⟩, hjinj.comp hf, fun x => ?_⟩
  · refine LinearMap.ext fun x => ?_
    have hf' : f.toLinearMap (ρ g x) =
        Q.subquotient.localRepresentation v g (f.toLinearMap x) :=
      LinearMap.congr_fun (f.isIntertwining' g) x
    exact (congrArg j hf').trans (hjloc v g (f.toLinearMap x))
  · rw [← hclosure]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self j _)

open Langlands.Global in
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents) in
/-- A realization `(Q, j)` of `P` makes `P` a local constituent of the Speh data `(S, m)` at the
unramified places as soon as `Q` is a finite induced constituent of the twists of a spectral
presentation of `S` by the Speh block characters. -/
theorem IsCanonicalL2SummandRealization.isResidualSpehLocalConstituent {F : Type} [Field F]
    [NumberField F] [CompactSpace (AdeleQuotient F)] {r m d : ℕ}
    {P : Submodule ℂ (MeasureTheory.Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))}
    {Q : IrreducibleOperatorSubquotient F r}
    {j : Q.Space →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))}
    (hj : IsCanonicalL2SummandRealization P Q j) (hmd : ∑ _i : Fin m, (d + 1) = r + 1)
    {S : CuspidalOperatorRealization F d} (Q₀ : CuspidalSpectralPresentation.{0, uV} S)
    (h : HasIrreducibleAdmissibleComponents Q₀)
    (hQ : IsFiniteInducedConstituent (m := fun _ => d) hmd
      (fun i => Q₀.heckeDeterminantTwist (spehBlockCharacter F m i))
      (fun i => Q₀.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents
        (spehBlockCharacter F m i) h) Q) :
    IsResidualSpehLocalConstituent P hmd Q₀ h := by
  obtain ⟨A, E, hsub, hsph, hemb⟩ := hQ
  -- `IsFiniteInducedConstituent` at `m := fun _ => d` leaves the block sizes as the redexes
  -- `(fun _ => d) i`; reducing them first keeps the comparison with the target syntactic.
  beta_reduce at hsub
  refine ⟨E, fun v hv => ⟨A v, hsph v hv, hsub v, ?_⟩⟩
  obtain ⟨f, hf⟩ := hemb v
  exact hj.exists_localIntertwining v f hf

/-- The realization of irreducible `L²` summands by automorphic forms and their cuspidal
support at the finite places imply the local constituents of the residual spectrum of `GL_n` at
the unramified places. -/
theorem generalLinearResidualSpehConstituentReduction :
    GeneralLinearResidualSpehConstituentReductionStatement.{uV} := by
  intro hrealize hsupport F _ _ _ r P hP hcusp
  obtain ⟨Q, j, hj⟩ := hrealize F r P hP
  obtain ⟨m, d, hmd, S, Q₀, h, hm, hS, hQ⟩ := hsupport F r P hP hcusp Q j hj
  exact ⟨m, d, hmd, S, Q₀, h, hm, hS, hj.isResidualSpehLocalConstituent hmd Q₀ h hQ⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
