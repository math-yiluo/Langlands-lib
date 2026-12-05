import Langlands.Shimura.Unitary.SimilitudeRestrictionConstituentStatement
import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement
import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingStatement
import Langlands.Shimura.Unitary.PrincipalSeriesScalarExtension
import Langlands.Shimura.Unitary.UnitaryGroupSchemeReductive
import Langlands.Automorphic.PresentedUnramifiedConstruction

/-! # Base-change spectra of similitude constituents of a closed irreducible summand

At a good prime `p`, let `T₀` be a closed irreducible summand of `L²` of the unitary group
with an irreducible admissible constituent at `p` whose unramified base-change spectra are
the spectra of a family of local components of `GL_n`. If an irreducible admissible
representation `π` of the similitude group at `p` maps nontrivially, after restriction to the
unitary group, into `T₀`, and `π` is a subquotient of the unramified principal series of `ξ`,
then the components of the family have the base-change spectra of `ξ`. -/

open NumberField CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E K A (r + 1))

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions K m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions K m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions K m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms K m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions K m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization K m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace K} (π : LocalRealization K m p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

/-- **Spectra of the components from a similitude constituent.** Let `T₀` be a closed
irreducible subrepresentation of `L²` of the unitary group `G₀`, and let `p` be a prime
unramified in `K` with an unramified chart `c`. Let `τ_p` be an irreducible admissible
constituent of `T₀` at `p` whose unramified base-change spectra are those of the family `π_u`. Let
`π` be an irreducible admissible complex representation of the similitude group `G(ℚ_p)`
with a nonzero `G₀(ℚ_p)`-map from its restriction to `T₀`, and a subquotient of the
unramified principal series of an unramified character `ξ`. Then, given the restriction
constituents (`SimilitudeRestrictionConstituentStatement`), the uniqueness of the
constituents of `T₀` (`ClosedIrreducibleFiniteConstituentUniquenessStatement`) and the
restricted spherical matching (`UnitaryRestrictedSphericalMatchingStatement`), every `π_u`
has the base-change spectrum `c.baseChangeEigenvalues ξ u`. -/
theorem hasSphericalHeckeSpectrum_baseChangeEigenvalues_of_constituent
    (hRes : D.SimilitudeRestrictionConstituentStatement)
    (hUniq : HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ
      D.rationalUnitaryGroupScheme)
    (hMatch : D.UnitaryRestrictedSphericalMatchingStatement)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))
    (hT₀ : HarrisClozel.IsClosedIrreducible T₀)
    {p : Langlands.Global.FinitePlace ℚ} (hunr : IsUnramifiedAt p K)
    (c : UnramifiedChart D.toSecondKindInvolution p (r + 1))
    (πK : ∀ u : FinitePlacesAbove K p, Langlands.Automorphic.LocalRealization K (r + 1) u.1)
    (Y : ModuleCat.{0} ℂ)
    (τp : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y)
    (hτI : τp.IsIrreducible) (hτA : Langlands.IsAdmissible τp)
    (hτf : ∃ f : τp.IntertwiningMap (T₀.toRepresentation.comp
        (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme (.inr p))),
      Function.Injective f)
    (hτ : IsUnramifiedBaseChange c τp πK)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (LocalPoints D.toSecondKindInvolution p) V)
    (hπI : π.IsIrreducible) (hπA : Langlands.IsAdmissible π)
    (hπf : ∃ f : Representation.IntertwiningMap (π.comp (D.unitaryLocalInclusion p) :
        Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) V)
        (T₀.toRepresentation.comp
          (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme (.inr p))),
      f ≠ 0)
    (ξ : c.torus →* ℂˣ) (hξ : c.IsUnramifiedCharacter ξ)
    (hξπ : IsSubquotientOf (c.principalSeries ξ).representation π)
    (u : FinitePlacesAbove K p) :
    (πK u).HasSphericalHeckeSpectrum (c.baseChangeEigenvalues ξ u) := by
  obtain ⟨Z, τ, hI, hA, hg, hsub⟩ := hRes p V π _ _ hπI hπA hπf
  obtain ⟨e⟩ := hUniq hCST hG₀ T₀ hT₀ p Z Y τ τp ⟨hI, hA, hg⟩ ⟨hτI, hτA, hτf⟩
  obtain ⟨hfix, ξ', hξ', hsub', hspec⟩ := hτ
  have hsubPS : IsSubquotientOf
      ((c.principalSeries ξ).representation.comp (D.unitaryLocalInclusion p)) τp :=
    ((hξπ.comp (D.unitaryLocalInclusion p)).trans hsub).of_equiv e
  have hmatch := hMatch p hunr c ξ ξ' Y τp hξ hξ' hfix hsubPS hsub' u
  rw [← hmatch]
  exact hspec u

/-- **Base-change spectra of a parameter over the algebraic closure.** In the situation of
`hasSphericalHeckeSpectrum_baseChangeEigenvalues_of_constituent`, let the family be the local
components of a cuspidal spectral presentation `P`, and let `π = ℂ ⊗_k πp` for a smooth
representation `πp` over a field `k → ℂ`. Then for every principal-series parameter `ξ` of
`πp` over `k̄` and every `k`-embedding `emb : k̄ → ℂ`, the base-change spectrum of `emb ∘ ξ`
at a place `u` outside the exceptional set of `P` is the spectrum of `P` at `u`. -/
theorem baseChangeEigenvalues_algHom_eq_eigenvalues [CompactSpace (AdeleQuotient K)]
    (hRes : D.SimilitudeRestrictionConstituentStatement)
    (hUniq : HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ
      D.rationalUnitaryGroupScheme)
    (hMatch : D.UnitaryRestrictedSphericalMatchingStatement)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))
    (hT₀ : HarrisClozel.IsClosedIrreducible T₀)
    {p : Langlands.Global.FinitePlace ℚ} (hunr : IsUnramifiedAt p K)
    (c : UnramifiedChart D.toSecondKindInvolution p (r + 1))
    {S : CuspidalOperatorRealization K r} (P : CuspidalSpectralPresentation.{0, 0} S)
    (Y : ModuleCat.{0} ℂ)
    (τp : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y)
    (hτI : τp.IsIrreducible) (hτA : Langlands.IsAdmissible τp)
    (hτf : ∃ f : τp.IntertwiningMap (T₀.toRepresentation.comp
        (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme (.inr p))),
      Function.Injective f)
    (hτ : IsUnramifiedBaseChange c τp (fun u => P.localComponent u.1))
    {k : Type} [Field k] [Algebra k ℂ]
    (πp : SmoothRep.{0, 0, 0} k (LocalPoints D.toSecondKindInvolution p))
    (hπI : Representation.IsIrreducible
      ((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation))
    (hπA : Langlands.IsAdmissible
      ((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation))
    (hπf : ∃ f : Representation.IntertwiningMap
        ((((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation).comp
          (D.unitaryLocalInclusion p) :
            Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p))
              (ℂ ⊗[k] πp)))
        (T₀.toRepresentation.comp
          (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme (.inr p))), f ≠ 0)
    (emb : AlgebraicClosure k →ₐ[k] ℂ) (ξ : c.torus →* (AlgebraicClosure k)ˣ)
    (hξ : c.HasPrincipalSeriesParameter πp ξ) (u : FinitePlacesAbove K p)
    (hu : u.1 ∉ P.exceptional) (hI : (P.localComponent u.1).IsIrreducible)
    (hA : (P.localComponent u.1).IsAdmissible) :
    c.baseChangeEigenvalues ((Units.map emb.toRingHom.toMonoidHom).comp ξ) u =
      P.spectralSystem.eigenvalues u.1 hu := by
  let _ : Algebra (AlgebraicClosure k) ℂ := emb.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  have hsub := UnramifiedChart.isSubquotientOf_principalSeries_scalarExtension c
    (Ω' := ℂ) hξ.2.2
  have hunrξ : c.IsUnramifiedCharacter
      ((Units.map (algebraMap (AlgebraicClosure k) ℂ).toMonoidHom).comp ξ) := fun t ht => by
    rw [MonoidHom.comp_apply, hξ.2.1 t ht, map_one]
  have hspec := D.hasSphericalHeckeSpectrum_baseChangeEigenvalues_of_constituent hRes hUniq
    hMatch hCST hG₀ T₀ hT₀ hunr c (fun u => P.localComponent u.1) Y τp hτI hτA hτf hτ
    (scalarExtension ℂ πp.representation) hπI hπA hπf _ hunrξ hsub u
  exact LocalRealization.eq_of_hasSphericalHeckeSpectrum _ hI hA hspec (P.hasSpectrum u.1 hu)

end Langlands.Shimura.CentralSimpleUnitaryData
