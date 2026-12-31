import Langlands.Global.SplitBCArchimedeanExpansionStatement
import Langlands.Global.SplitBCPartialNormalizationStatement
import Langlands.Global.SplitBCLocalGlobalCompatibility
import Langlands.Correspondence.FullSpecification
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-!
# Arthur's identity (2.3.16) for split `Sp_{2n}` and `SO_{2n+1}`, with the archimedean operators

Let `G = splitBC K b n` over a number field `K`, `c` cuts with standard Levi
`M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`, `P`, `P'` block parabolics with Levi `M`, `u` a finite place
and `π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-` an automorphic representation of `M(𝔸_K)` that is unramified at
every finite place `v ≠ u`. Arthur's global normalizing factors satisfy
`r_{P|P'}(π̇_λ) r_{P'|P}(π̇_λ) = 1` ((2.3.16) with `P'' = P`, J. Arthur, *The endoscopic
classification of representations: orthogonal and symplectic groups*, §2.3, p. 86), and at the
archimedean places the normalized operators satisfy `R_{P|P'} R_{P'|P} = 1` ((2.3.15)). This module
states the two together, without proof, in the form that Arthur's argument uses at the place `u`:
the archimedean intertwining operators in both directions, expanded with meromorphic
coefficients, times the partial Euler products over the finite places `v ≠ u` and the two local
normalizing factors at `u`, act as the identity on the automorphic form.

The local normalizing factors at `u` are those of the parameter assembled from the
`L`-parameters of the components at `u` of the `Π̇_k` twisted by `λ` and from the
`L`-parameters of the components at `u` of a generic global parameter of `π̇_-`
(`IsComponentLeviParameter`): Arthur's canonical normalizing factor for the generic parameter
`φ̇_u` (p. 85).
-/

noncomputable section

universe u w uP uA y

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.Parameter
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Global.PositiveRealTorus
open _root_.Langlands.Analysis.Meromorphic
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits

local instance globalNormalizationGeneralLinearIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance globalNormalizationGeneralLinearSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

section Local

variable {p : ℕ} [Fact p.Prime]

/-- **The Levi parameter of the components at the place of globalization.** For cuts `c` of `n`
(standard Levi `M = ∏_k GL_{n_k} × G_-` of `G_n = SplitBC.points b n F`), representations `τ k`
of the blocks `GL_{n_k}(F)`, `L`-parameters `ρ l` of degree `N l` and weight spaces `X χ` of the
standard representation of the dual group (parameters in matrix form over the model
`ClassicalReflection.Tower.base F` of `W_F`):

1. for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
   `X (e_i)` is an `L`-parameter `φ` of dimension `n_k` that the correspondence `cGL` attaches to
   `τ k` (`IsGLParameterOf`, through `W_F ≃ Tower.base F`), and `X (-e_i)` is equivalent to the
   dual of `φ`;
2. the zero weight space `X 0` is equivalent to `⊕_l ρ l`: for an identification
   `(Σ l, Fin (N l)) ≃ Fin d₀` of coordinates and one change of basis `A`, every value of
   `A (X 0) A⁻¹` is the block diagonal matrix with blocks the values of the `ρ l`. -/
def IsComponentLeviParameter (F : PadicField.{u} p) (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) (cGL : Correspondence.FullMap.{u, uP, uA} F)
    {W : c.ends → Type y} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {r : ℕ} {N : Fin r → ℕ}
    (ρ : ∀ l, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (N l))
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d) :
    Prop :=
  (∀ k : c.ends, ∀ i : Fin n, c.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k),
      X (restrict (BC.level b c) (axis i)) = ⟨c.width k, φ⟩ ∧
      X (restrict (BC.level b c) (-axis i)) = ⟨c.width k, φ'⟩ ∧
      lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (c.widthPNat k)
        (Correspondence.baseWeilEquiv F).toMulEquiv.toMonoidHom φ (τ k)) ∧
  ∃ (d₀ : ℕ) (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) d₀),
    X 0 = ⟨d₀, φ₀⟩ ∧
    ∃ (eσ : (Σ l, Fin (N l)) ≃ Fin d₀) (A : ComplexGL d₀),
      ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL d₀) : Matrix _ _ ℂ) =
        Matrix.reindex eσ eσ (Matrix.blockDiagonal' fun l => ((ρ l).val t : Matrix _ _ ℂ))

end Local

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}
  {c : EvenOrthogonal.Cuts n} {e : SplitBC.Index b n → ℤ}

/-- **The twisting character of a block at a finite place.** For `λ ∈ X^*(P) ⊗ ℂ`, `P` the block
parabolic of the chamber weight `e`, a finite place `u` with an identification `eF : F ≃ K_u`
and `g ∈ GL_{n_k}(F)`, the value `ι(a)^λ` (`parameterCharacter`) at the point `a` of `M(𝔸_K)`
whose block `k` is `g` placed at `u` and whose other components are `1`: the character of
`GL_{n_k}(F)` by which the component at `u` of `Π̇_k` is twisted in `π̇_λ`. -/
def placeBlockCharacter (he : IsChamberWeight K b n c e) (u : FinitePlace K) {p : ℕ}
    [Fact p.Prime] {F : PadicField.{u} p} (eF : F.Carrier ≃+* placeCompletion K (.inr u))
    (lam : ComplexCharacterParameter K (chamberParabolic K b n e)) (k : c.ends)
    (g : GL (Fin (c.width k)) F.Carrier) : ℂˣ :=
  parameterCharacter K (chamberParabolic K b n e) lam
    (chamberLeviPoint he
      (Pi.mulSingle k (GeneralLinearCuspidalData.placeInclusion K (c.width k) u
        (Matrix.GeneralLinearGroup.map eF.toRingHom g)), 1))

/-- **Arthur's identity (2.3.16) for `P'' = P`, combined with the archimedean case of (2.3.15),
split `B` and `C` families.** Let `K`, `G = splitBC K b n`, `c`, `e`, `e'`, `P`, `P'`, `r`, `r'`,
`𝒦`, the summands `Π̇_k = Pi k`, the irreducible subspace `P_- = Pm` of `L²` of `G_-` and the form
`φ` induced from them be as in the archimedean expansion statement (module
`Langlands.Global.SplitBCArchimedeanExpansionStatement`), and let the finite place `u`, the
generic global parameter `Pc` of `Pm` away from `u`, the Satake parameters `s`, `tm`, the
uniformizers `ϖ`, the characters `ψ v`, the conventions `C v` and the pairs `pair v λ` at the
places `v ≠ u` be as in the partial Euler product statement (module
`Langlands.Global.SplitBCPartialNormalizationStatement`). At `u`, let `F ≃ K_u` (`eF`), `ψ_u`
the component of the standard character of `𝔸_K / K` with self-dual measure `μF_u`, conventions
`C_u` with character `ψ_u`, and `cGL` a full local Langlands correspondence for the `GL_m(F)`;
let `σ k`, `σ' l` be components at `u` of the `Π̇_k` and of the `Pc l` (realized by nonzero maps
`Tk k`, `T' l` into them), `ρ' l` the `L`-parameter of `σ' l`, `σt λ k` the twist of `σ k` by
`placeBlockCharacter` and `pair_u λ` the block pairs of a parameter `X λ` assembled from the
`σt λ k` and the `ρ' l` (`IsComponentLeviParameter`). Let the measures `mu_fin`, `mu_fin'` on the
finite-away quotients be pinned (`IsPinnedAwayMeasure`) and `mu_inf`, `mu_inf'` on the archimedean
quotients be such that, with Arthur's measures at `u`, they are Fubini compatible with the global
measures (`IsFubiniCompatible`), in the directions `P → P'` and `P' → P`. Given

* expansions `J_∞(λ)φ = m_P(x_f)^λ m_{P'}(x_f)^{-λ'} ∑_j coeff j λ · ξ j` and
  `J'_∞(μ)(ξ j) = m_{P'}(x_f)^μ m_P(x_f)^{-μ'} ∑_l coeff' j l μ · χ l` of the archimedean
  operators for `mu_inf`, `mu_inf'` (`archimedeanIntertwining`, `finiteHeightFactor`) with
  meromorphic coefficients, valid for `Re λ`, `Re μ` sufficiently regular, the integrals
  `J'_∞(μ)(ξ j)` converging absolutely there (`IsArchimedeanIntegrable`), and
* meromorphic functions `f`, `f'` that are the limits of the products over `v ≠ u` of
  `r_{P'|P}(π̇_{v,λ})` and of `r_{P|P'}(π̇_{v,λ})` in their respective deep chambers,
  using the opposite argument order in `chamberNormalizingFactor` to account for
  the dual in `artinFactorPair` on geometric inputs,

there is a set `D₀` of `λ`, open and dense in linear coordinates, such that for every `λ ∈ D₀` and every `x ∈ G(𝔸_K)`,
`r_{P'|P}(π̇_{u,λ}) r_{P|P'}(π̇_{u,λ}) f λ f' λ ∑_j coeff j λ ∑_l coeff' j l λ' χ l x = φ x`,
with the product at `u` taken over both orders in `chamberNormalizingFactor` at
`pair_u λ` and `λ'` the transport of `λ` to `X^*(P') ⊗ ℂ` through `M`. -/
def SplitBCGlobalNormalizationIdentityStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (splitBC K b n).X.hom]
    (a : A.toGrp ⟶ standardLevi K b n c)
    (r : ParabolicRootPresentation (chamberParabolicHom K b n e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K b n c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K b n e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp),
    IsConnectedReductive (splitBC K b n) →
    IsParabolicSubgroup (chamberParabolicHom K b n e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K b n e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n)))
      (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦) {N d : ℕ}
      (rho : MatrixRepresentation (splitBC K b n) (Fin N))
      (hsmooth : SmoothOfRelativeDimension d (splitBC K b n).X.hom)
      (hcalc : AdelicDifferentialCommutator K (splitBC K b n) hsmooth)
      (D : ∀ m : ℕ, GeneralLinearCuspidalData K m)
      (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
      (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b (n - c.last))
      (hi : Function.Injective (characterRestrict i))
      [(characterRestrict i).range.FiniteIndex]
      (I : Type u) [Fintype I]
      (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
      [(Measure.haar : Measure (normOneSubgroup K (splitBC K b (n - c.last)))).IsMulRightInvariant]
      (Pm : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i
        (positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i)))
      (φ : AdelicGroupPoints K (splitBC K b n) → ℂ),
      IsMaximalCompactSubgroup K (splitBC K b n) 𝒦 → IsClosedSubgroup rho →
      (∀ k, (D (c.width k)).IsIrreducibleSummand (Pi k)) →
      (let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i
       let R := quotientL2RightAction K (splitBC K b (n - c.last)) T i νQ
         (haarQuotientMeasureRightInvariant K (splitBC K b (n - c.last)) T i hi I eT hc)
       IsClosed (Pm : Set (QuotientL2 K (splitBC K b (n - c.last)) T i νQ)) ∧ Pm ≠ ⊥ ∧
         (∀ (g : AdelicGroupPoints K (splitBC K b (n - c.last))), ∀ y ∈ Pm, R g y ∈ Pm) ∧
         ∀ Q : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i νQ), Q ≤ Pm →
           IsClosed (Q : Set (QuotientL2 K (splitBC K b (n - c.last)) T i νQ)) →
           (∀ (g : AdelicGroupPoints K (splitBC K b (n - c.last))), ∀ y ∈ Q, R g y ∈ Q) →
             Q = ⊥ ∨ Q = Pm) →
      IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho φ →
      IsInducedFromSlices he (fun k => (D (c.width k)).T) (fun k => (D (c.width k)).i)
        (fun k => (Pi k).map (D (c.width k)).space.subtype) T i Pm φ →
    ∀ (u : FinitePlace K) (rc : ℕ) (Nc : Fin rc → ℕ) (Pc : ∀ l, Submodule ℂ (D (Nc l)).space)
      (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
      (tm : FinitePlace K → Fin (n - c.last) → ℂˣ)
      (ϖ : ∀ v : FinitePlace K, (v.adicCompletion K)ˣ)
      (ψ : ∀ v : FinitePlace K,
        @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
          (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology)
      (μF : ∀ v : FinitePlace K, LocalFactor.PadicAbelian.SelfDualHaar
        (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) (ψ v))
      (C : ∀ v : FinitePlace K, ArthurNormalization.Conventions.{u,w}
        (CompletionPadic.padicField v) (Correspondence.baseExtension (CompletionPadic.padicField v)))
      (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
      (pair : ∀ (v : FinitePlace K) (_ : ComplexCharacterParameter K (chamberParabolic K b n e)),
        Weight n → Pair.{u,w} (CompletionPadic.padicField v)
          (Correspondence.baseExtension (CompletionPadic.padicField v)))
      (cont : ∀ v lam β, (pair v lam β).toFiniteRepresentation.IsContinuous),
      (∀ v, placeOrd v (ϖ v : v.adicCompletion K) = 1) →
      (∀ (v : FinitePlace K) (t : FiniteCompletion K v),
        @HarmonicAnalysis.UnitaryAdditiveCharacter.toAddChar _ _
            (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology (ψ v) t =
          _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K v t) →
      (∀ v, Correspondence.IsBaseCharacter (CompletionPadic.padicField v) (ψ v) (C v).ψ) →
      IsGenericGlobalParameter K b (n - c.last) T i hi I eT hc u Pm D rc Nc Pc →
      IsUnramifiedLeviDatum c u D Pi T i hi I eT hc Pm s tm →
      (∀ v, v ≠ u → ∀ lam, ArthurNormalization.BlockPairs (BC.level b c)
        (SplitBC.unramifiedLeviParameter (CompletionPadic.padicField v) b c
          (twistedSatakeParameter b he v (ϖ v) lam (leviSatakeParameter b (s v) (tm v))))
        (pair v lam)) →
    ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
      (eF : F.Carrier ≃+* placeCompletion K (.inr u)) (heF : Continuous eF)
      (heF' : Continuous eF.symm) (ψ_u : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
      (μF_u : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ_u)
      (C_u : ArthurNormalization.Conventions.{u,w} F (Correspondence.baseExtension F))
      (cGL : Correspondence.FullMap.{u, uP, uA} F)
      (W : c.ends → Type y) [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
      (σ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
      (Tk : ∀ k, W k →ₗ[ℂ] Pi k)
      (σt : ComplexCharacterParameter K (chamberParabolic K b n e) →
        ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
      (W' : Fin rc → Type y) [∀ l, AddCommGroup (W' l)] [∀ l, Module ℂ (W' l)]
      (σ' : ∀ l, Representation ℂ (GL (Fin (Nc l)) F.Carrier) (W' l))
      (T' : ∀ l, W' l →ₗ[ℂ] Pc l)
      (ρ' : ∀ l, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (Nc l))
      (X : ComplexCharacterParameter K (chamberParabolic K b n e) →
        Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
      (pair_u : ComplexCharacterParameter K (chamberParabolic K b n e) →
        Weight n → Pair.{u,w} F (Correspondence.baseExtension F))
      (cont_u : ∀ lam β, (pair_u lam β).toFiniteRepresentation.IsContinuous),
      (∀ t : F.Carrier, HarmonicAnalysis.UnitaryAdditiveCharacter.toAddChar ψ_u t =
        _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K u (eF t)) →
      Correspondence.IsBaseCharacter F ψ_u C_u.ψ →
      Correspondence.IsFullCorrespondence F cGL →
      (∀ k, (σ k).IsIrreducible ∧ Langlands.IsAdmissible (σ k) ∧ Tk k ≠ 0 ∧
        ∀ (g : GL (Fin (c.width k)) F.Carrier) (x : W k),
          (Tk k (σ k g x) : (D (c.width k)).space) =
            (D (c.width k)).action (GeneralLinearCuspidalData.placeInclusion K (c.width k) u
              (Matrix.GeneralLinearGroup.map eF.toRingHom g)) (Tk k x)) →
      (∀ l, (σ' l).IsIrreducible ∧ Langlands.IsAdmissible (σ' l) ∧ T' l ≠ 0 ∧
        ∀ (g : GL (Fin (Nc l)) F.Carrier) (x : W' l),
          (T' l (σ' l g x) : (D (Nc l)).space) =
            (D (Nc l)).action (GeneralLinearCuspidalData.placeInclusion K (Nc l) u
              (Matrix.GeneralLinearGroup.map eF.toRingHom g)) (T' l x)) →
      (∀ l (hl : 0 < Nc l), IsGLParameterOf F cGL ⟨Nc l, hl⟩
        (Correspondence.baseWeilEquiv F).toMulEquiv.toMonoidHom (ρ' l) (σ' l)) →
      (∀ lam k g x, σt lam k g x = (placeBlockCharacter he u eF lam k g : ℂ) • σ k g x) →
      (∀ lam, IsComponentLeviParameter F b c cGL (σt lam) ρ' (X lam)) →
      (∀ lam, ArthurNormalization.BlockPairs (BC.level b c) (X lam) (pair_u lam)) →
    ∀ (mu_fin : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _))
      (mu_fin' : @Measure (AwayQuotient K b n e' e (finiteAwaySubgroup K b n u)) (borel _))
      (mu_inf : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
      (mu_inf' : @Measure (AwayQuotient K b n e' e (archimedeanSubgroup K b n)) (borel _)),
      IsPinnedAwayMeasure u μF he he' mu_fin → IsPinnedAwayMeasure u μF he' he mu_fin' →
      IsFubiniCompatible F u eF heF heF' he he'
          (splitBCArthurMeasure F b n μF_u
            (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg)
            (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg))
          mu_inf mu_fin →
      IsFubiniCompatible F u eF heF heF' he' he
          (splitBCArthurMeasure F b n μF_u
            (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg)
            (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg))
          mu_inf' mu_fin' →
    ∀ (s₁ : ℕ) (ξ : Fin s₁ → AdelicGroupPoints K (splitBC K b n) → ℂ)
      (coeff : Fin s₁ → ComplexCharacterParameter K (chamberParabolic K b n e) → ℂ)
      (Dc : Set (ComplexCharacterParameter K (chamberParabolic K b n e)))
      (s₂ : ℕ) (χ : Fin s₂ → AdelicGroupPoints K (splitBC K b n) → ℂ)
      (coeff' : Fin s₁ → Fin s₂ → ComplexCharacterParameter K (chamberParabolic K b n e') → ℂ)
      (Dc' : Set (ComplexCharacterParameter K (chamberParabolic K b n e'))),
      (∀ j, IsMeromorphicInCoordinatesOn (coeff j) Dc) →
      (∀ j l, IsMeromorphicInCoordinatesOn (coeff' j l) Dc') →
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ x : AdelicGroupPoints K (splitBC K b n),
          archimedeanIntertwining he he' hK hK' mu_inf φ lam x =
            finiteHeightFactor he he' hK hK' lam x * ∑ j, coeff j lam * ξ j x) →
      (∀ j, ∃ R : ℝ, ∀ lam', r'.IsRegularParameter hA' hT' R lam' →
        ∀ x : AdelicGroupPoints K (splitBC K b n),
          IsArchimedeanIntegrable hK' mu_inf' (ξ j) lam' x ∧
          archimedeanIntertwining he' he hK' hK mu_inf' (ξ j) lam' x =
            finiteHeightFactor he' he hK' hK lam' x * ∑ l, coeff' j l lam' * χ l x) →
    ∀ (f f' : ComplexCharacterParameter K (chamberParabolic K b n e) → ℂ)
      (Df Df' : Set (ComplexCharacterParameter K (chamberParabolic K b n e))),
      IsMeromorphicInCoordinatesOn f Df → IsMeromorphicInCoordinatesOn f' Df' →
      (∃ R : ℝ,
        (∀ lam, r.IsRegularParameter hA hT R lam →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            chamberNormalizingFactor (CompletionPadic.padicField v.1) (C v.1) he' he wt
              (pair v.1 lam) (cont v.1 lam)) (f lam)) ∧
        ∀ lam, r'.IsRegularParameter hA' hT' R
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            chamberNormalizingFactor (CompletionPadic.padicField v.1) (C v.1) he he' wt
              (pair v.1 lam) (cont v.1 lam)) (f' lam)) →
    ∃ D₀ : Set (ComplexCharacterParameter K (chamberParabolic K b n e)),
      IsOpenDenseInCoordinates D₀ ∧
      ∀ lam ∈ D₀, ∀ x : AdelicGroupPoints K (splitBC K b n),
        chamberNormalizingFactor F C_u he he' wt (pair_u lam) (cont_u lam) *
            chamberNormalizingFactor F C_u he' he wt (pair_u lam) (cont_u lam) *
            f lam * f' lam *
            ∑ j, coeff j lam * ∑ l, coeff' j l
              (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) *
              χ l x =
          φ x

end Langlands.Global.ClassicalMatrixModel
