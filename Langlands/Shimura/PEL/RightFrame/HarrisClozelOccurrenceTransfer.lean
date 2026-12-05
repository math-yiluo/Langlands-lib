import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots
import Langlands.Global.Arithmetic.HeckeNormCompAlgebraic
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzPowerTraceReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction
import Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements
import Langlands.Representation.Smooth.FieldExtensionReflection
import Langlands.Cohomology.DivisibleSystem.SmoothScalarExtension
import Langlands.Shimura.PEL.RightFrame.HarrisLevelComparisonsReductionProof
import Langlands.Shimura.Unitary.SimilitudeRestrictionConstituentStatement
import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement
import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingStatement

/-! # The similitude transfer from a rational cohomological occurrence

A finite part `π_f` over a number field `K ⊆ ℂ` of the similitude group, admissible and
irreducible over `ℂ`, whose central action through the imaginary quadratic scalars is an
algebraic Hecke character `ω` of `L`, whose local factors map into a closed irreducible summand
`T₀` of the `L²` of the unitary group, and which has a nonzero vector fixed at a small level `U`,
satisfies `RightFrame.IsClozelSimilitudeTransfer` at `U` if `T₀` has a constituent at each good
prime whose unramified base-change spectra equal the local spectra of a cuspidal spectral
presentation `P` above that prime. It uses the conjugated embedding
`clozelFrameEmbedding (K → ℂ)`, the Hecke character conjugate to `ω ∘ N_{F/L}` and the spectral
system of `P`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)

universe u

/-- The right-frame transfer character on `F` attached to the scalar character `ω` on `L`.
Its values are the complex conjugates of the values of `ω` on norms from `F` to `L`. -/
def clozelTransferHeckeCharacter {L F : Type u} [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] (ω : HeckeCharacter L) : HeckeCharacter F :=
  clozelConjugateHeckeCharacter (HeckeCharacter.normComp (L := F) ω)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace F} (π : LocalRealization F m p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

set_option hygiene false in
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

omit [IsCMField F] in
open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **The similitude transfer from a rational cohomological occurrence.** Let `T₀` be a closed
irreducible summand of the `L²` of the unitary group and `P` a cuspidal spectral presentation
with unitary form `b` whose local components are irreducible and admissible. Let `π_f` be a
representation over a number field `K` with `K → ℂ` of the finite adelic points of the
similitude group, admissible and irreducible over `ℂ`, with a nonzero vector fixed by the level
of the small level `U`, whose central action through the imaginary quadratic scalars is the
algebraic Hecke character `ω` of `L`, and every local factor `π_p` of which maps nontrivially,
after extension of scalars to `ℂ` and restriction to the unitary group, into `T₀`; let `ρ` be
a coefficient system irreducible over `K̄` and of regular highest weight. Suppose that at the
level of `U`, outside a finite set of primes, `T₀` has at each prime `p` unramified in `F` and
each unramified chart compatible with that level an irreducible admissible constituent whose
unramified base-change spectra equal the spectra of the local components of `P` above `p`.
Given the restriction constituents, the uniqueness of the finite constituents of `T₀`,
the restricted spherical matching and the existence of right-frame Kottwitz polynomials,
`IsClozelSimilitudeTransfer D C S.isoClass (clozelFrameEmbedding (K → ℂ)) π_f ρ U` holds. -/
theorem isClozelSimilitudeTransfer_of_occurrence [CompactSpace (AdeleQuotient F)]
    (hRes : D.SimilitudeRestrictionConstituentStatement)
    (hUniq : HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ
      D.rationalUnitaryGroupScheme)
    (hMatch : D.UnitaryRestrictedSphericalMatchingStatement)
    (hFrame : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
      D.toSecondKindInvolution (r + 1) hΦ)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))
    (hT₀ : IsClosedIrreducible T₀)
    (hrank : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{0, 0} S)
    (b : S.realization.UnitaryForm)
    (hloc : ∀ p : Langlands.Global.FinitePlace F,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (U : SmallCMLevel D)
    (hadm : Langlands.IsAdmissible πf)
    (hirrC : Representation.IsIrreducible
      ((Module.End.baseChangeHom K ℂ V).toMonoidHom.comp πf))
    (hρirr : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hρreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ)
    (ω : HeckeCharacter L) (hωalg : Harris.IsAlgebraic ω)
    (hω : ∀ (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : V),
      (1 : ℂ) ⊗ₜ[K] πf (D.adelicPointsContinuousEquiv
          (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
        ((ω.finiteComponent u y : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[K] v))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime]
      (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
      (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p)),
      Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p
              (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom)))) →
      ∃ f : Representation.IntertwiningMap
          ((((Module.End.baseChangeHom K ℂ πp).toMonoidHom.comp πp.representation).comp
            (D.unitaryLocalInclusion (rationalPrimePlace p)) :
              Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme
                (.inr (rationalPrimePlace p))) (ℂ ⊗[K] πp)))
          (T₀.toRepresentation.comp (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
            (.inr (rationalPrimePlace p)))), f ≠ 0)
    (hfix : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v)
    (hi : ∃ S₀ : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S₀ →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p) F →
      ∀ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1),
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p
              (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (ch.level.comap (D.rationalInvolution.dividingLocalMap p
            ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod
            Kaway) →
      ∃ (Y : ModuleCat.{0} ℂ) (τp : Representation ℂ
          (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))) Y),
        τp.IsIrreducible ∧ Langlands.IsAdmissible τp ∧
        (∃ f : τp.IntertwiningMap (T₀.toRepresentation.comp
            (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
              (.inr (rationalPrimePlace p)))),
          Function.Injective f) ∧
        CentralSimpleUnitaryData.IsUnramifiedBaseChange ch τp
          (fun u => P.localComponent u.1)) :
    IsClozelSimilitudeTransfer D C S.isoClass (clozelFrameEmbedding (algebraMap K ℂ)) πf ρ U := by
  obtain ⟨S₀, hS₀⟩ := hi
  obtain ⟨Sω, hSω⟩ := KottwitzDual.exists_finset_isUnramifiedAt_rationalPrime ω
  have hfix' : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥ := by
    obtain ⟨v, hv0, hv⟩ := hfix
    exact (Submodule.ne_bot_iff _).2
      ⟨v, (Representation.mem_invariants _ _).2 fun g => hv g.1 g.2, hv0⟩
  have : Nontrivial V := by
    obtain ⟨v, hv0, -⟩ := hfix
    exact nontrivial_of_ne v 0 hv0
  let emb : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have hirrK : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf) := by
    let _ : Algebra (AlgebraicClosure K) ℂ := emb.toRingHom.toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) ℂ :=
      IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
    exact Langlands.isIrreducible_baseChange_of_tower πf hirrC
  refine ⟨hadm, hirrK, hρirr, hρreg, S₀ ∪ Sω,
    clozelTransferHeckeCharacter (F := F) ω, P.spectralSystem,
    isAlgebraic_clozelConjugateHeckeCharacter (Harris.isAlgebraic_normComp (C := F) hωalg),
    ⟨S, P, rfl, rfl⟩, ?_⟩
  intro p₀ _ hp₀ hunr ch hlevel πp hπp θ hw
  obtain ⟨Kaway, hsplit⟩ := hlevel
  obtain ⟨πaway, ⟨e⟩⟩ := hπp
  have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirrK hfix' p₀ hunr ch
    ⟨Kaway, hsplit⟩ πp ⟨πaway, ⟨e⟩⟩
  have hadmp : πp.IsAdmissible :=
    isAdmissible_localComponent D U πf hadm hfix' hsplit πp πaway e
  obtain ⟨sq₀⟩ := KottwitzDual.nonempty_sqrtPrime_algebraicClosure K p₀
  refine ⟨hsph, ⟨sq₀, hFrame (Nat.succ_pos r) p₀ ch θ C.hodgeFunction
    (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) K πp hadmp hsph sq₀⟩, ?_⟩
  intro sq P' hP' ϖ hϖ
  have hπI : Representation.IsIrreducible
      ((Module.End.baseChangeHom K ℂ πp).toMonoidHom.comp πp.representation) :=
    isIrreducible_baseChange_of_tprod (Ω := ℂ) πp.representation
      (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))
      (KottwitzUnramified.isIrreducible_of_repEquiv
        (KottwitzUnramified.scalarExtensionEquiv ℂ e) hirrC)
  have hπA : Langlands.IsAdmissible
      ((Module.End.baseChangeHom K ℂ πp).toMonoidHom.comp πp.representation) :=
    ⟨Langlands.Cohomology.isSmooth_baseChangeRepresentation ℂ hadmp.1, fun O => by
      have := hadmp.2 O
      exact finite_fixedVectors_baseChangeHom πp.representation O.toSubgroup⟩
  obtain ⟨Y, τp, hτI, hτA, hτf, hτ⟩ :=
    hS₀ p₀ (fun h => hp₀ (Finset.mem_union_left _ h)) hunr ch ⟨Kaway, hsplit⟩
  have hωu := hSω p₀ (fun h => hp₀ (Finset.mem_union_right _ h))
    (harrisPlace p₀ θ ((Φ C.distinguished).comp (algebraMap L F)))
  rw [KottwitzDual.roots_map_clozelFrameEmbedding_of_similitudeConstituent D C θ hRes hUniq
    hMatch hCST hG₀ T₀ hT₀ hrank hunr ch P b Y τp hτI hτA hτf hτ πf πp πaway e hπI hπA
    (hlocal p₀ πp πaway ⟨e⟩) ω hω hωu emb hw (hloc _).1 (hloc _).2 sq P' hP' ϖ hϖ]
  simp only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
