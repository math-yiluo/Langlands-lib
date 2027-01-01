import Langlands.Global.EvenOrthogonalArchimedeanExpansionStatement
import Langlands.Global.EvenOrthogonalPartialNormalizationStatement
import Langlands.Global.EvenOrthogonalLocalGlobalCompatibility
import Langlands.Correspondence.FullSpecification
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-!
# Arthur's identity (2.3.16) for quasi-split `SO_{2m+2}`, with the archimedean operators

Let `G = evenSO K m d` over a number field `K`, `c` cuts with standard Levi
`M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`, `P`, `P'` block parabolics with Levi `M`, `u` a finite place
and `π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-` an automorphic representation of `M(𝔸_K)` with
special maximal compact fixed vectors at every finite place `v ≠ u`.
If the residual group is binary, it is nonsplit at `u`. Arthur's global normalizing factors satisfy
`r_{P|P'}(π̇_λ) r_{P'|P}(π̇_λ) = 1` ((2.3.16) with `P'' = P`, J. Arthur, *The endoscopic
classification of representations: orthogonal and symplectic groups*, §2.3, p. 86), and at the
archimedean places the normalized operators satisfy `R_{P|P'} R_{P'|P} = 1` ((2.3.15)). This module
states the two together, without proof, in the form that Arthur's argument uses at the place `u`.
The archimedean intertwining operators in both directions, expanded with meromorphic
coefficients, times the partial Euler products over the finite places `v ≠ u` and the two local
normalizing factors at `u`, act as the identity on the automorphic form.

The local normalizing factors at `u` are those of the parameter assembled from the
`L`-parameters of the components at `u` of the `Π̇_k` twisted by `λ` and from the
`L`-parameters of the components at `u` of a generic global parameter of `π̇_-`
(`IsComponentLeviParameter`, cf. p. 85).
-/

noncomputable section

universe u w uP uA y v

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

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

attribute [local instance] FinitePlaceData.hp

section Local

variable {p : ℕ} [Fact p.Prime]

/-- The parameter of the inducing data at the distinguished place for a flag
without a wing. The residual group is assumed nonsplit when binary. The signed
coordinates of each GL block give its parameter and its dual. The zero weight
space realizes the direct sum of the components of the residual standard lift. -/
def IsComponentLeviParameter (F : PadicField.{u} p) {m : ℕ} (du : F.Carrierˣ)
    (c : EvenOrthogonal.Cuts m) {L : Type v} [Field L] [Algebra F.Carrier L] (z : L)
    (cGL : Correspondence.FullMap.{u, uP, uA} F)
    {W : c.ends → Type y} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {r : ℕ} {N : Fin r → ℕ}
    (ρ : ∀ l, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (N l))
    (X : Weight (m + 1) → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d) :
    Prop :=
  let Mhat := Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m du) z
  (c.last = m → ¬ IsSquare du.val) ∧
  (∀ k : c.ends, ∀ i : Fin (m + 1), c.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k),
      X (restrict Mhat (axis i)) = ⟨c.width k, φ⟩ ∧
      X (restrict Mhat (-axis i)) = ⟨c.width k, φ'⟩ ∧
      lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (c.widthPNat k)
        (Correspondence.baseWeilEquiv F).toMulEquiv.toMonoidHom φ (τ k)) ∧
  ∃ (d₀ : ℕ) (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) d₀),
    X 0 = ⟨d₀, φ₀⟩ ∧
    ∃ (eσ : (Σ l, Fin (N l)) ≃ Fin d₀) (A : ComplexGL d₀),
      ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL d₀) : Matrix _ _ ℂ) =
        Matrix.reindex eσ eσ (Matrix.blockDiagonal' fun l => ((ρ l).val t : Matrix _ _ ℂ))

end Local

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} {d : Kˣ}
  {c : EvenOrthogonal.Cuts m} {e : EvenOrthogonal.MatrixModel.Coord m → ℤ}

/-- **The twisting character of a block at a finite place.** For `λ ∈ X^*(P) ⊗ ℂ`, `P` the block
parabolic of the chamber weight `e`, a finite place `u` with an identification `eF : F ≃ K_u`
and `g ∈ GL_{n_k}(F)`, the value `ι(a)^λ` (`parameterCharacter`) at the point `a` of `M(𝔸_K)`
whose block `k` is `g` placed at `u` and whose other components are `1`. This is the character of
`GL_{n_k}(F)` by which the component at `u` of `Π̇_k` is twisted in `π̇_λ`. -/
def placeBlockCharacter (he : IsChamberWeight K m d True c e) (u : FinitePlace K) {p : ℕ}
    [Fact p.Prime] {F : PadicField.{u} p} (eF : F.Carrier ≃+* placeCompletion K (.inr u))
    (lam : ComplexCharacterParameter K (chamberParabolic K m d True e)) (k : c.ends)
    (g : GL (Fin (c.width k)) F.Carrier) : ℂˣ :=
  parameterCharacter K (chamberParabolic K m d True e) lam
    (chamberLeviPoint he
      (Pi.mulSingle k (GeneralLinearCuspidalData.placeInclusion K (c.width k) u
        (Matrix.GeneralLinearGroup.map eF.toRingHom g)), 1))

/-- Arthur (2.3.16) for the return to `P`, combined with (2.3.15) at infinity,
for quasi-split even special orthogonal groups. Use the meromorphic expansions
of the archimedean operators and both partial Euler products. On an open dense
set of common parameters, multiplying the double sum by those products and
the two local factors at `u` recovers the original form at every point. -/
def EvenOrthogonalGlobalNormalizationIdentityStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : EvenOrthogonal.MatrixModel.Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (evenSO K m d).X.hom]
    (a : A.toGrp ⟶ standardLevi K m d True c)
    (r : ParabolicRootPresentation (chamberParabolicHom K m d True e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K m d True c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K m d True e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp),
    IsConnectedReductive (evenSO K m d) →
    IsParabolicSubgroup (chamberParabolicHom K m d True e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K m d True e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (evenSO K m d)))
      (hK : IsIwasawaCompact (chamberParabolicHom K m d True e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K m d True e') 𝒦) {N dim : ℕ}
      (rho : MatrixRepresentation (evenSO K m d) (Fin N))
      (hsmooth : SmoothOfRelativeDimension dim (evenSO K m d).X.hom)
      (hcalc : AdelicDifferentialCommutator K (evenSO K m d) hsmooth)
      (D : ∀ m : ℕ, GeneralLinearCuspidalData K m)
      (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
      (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K (m - c.last) d)
      (hi : Function.Injective (characterRestrict i))
      [(characterRestrict i).range.FiniteIndex]
      (I : Type u) [Fintype I]
      (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
      [(Measure.haar : Measure (normOneSubgroup K (evenSO K (m - c.last) d))).IsMulRightInvariant]
      (Pm : Submodule ℂ (QuotientL2 K (evenSO K (m - c.last) d) T i
        (positiveRationalQuotientHaarMeasure K (evenSO K (m - c.last) d) T i)))
      (φ : AdelicGroupPoints K (evenSO K m d) → ℂ),
      IsMaximalCompactSubgroup K (evenSO K m d) 𝒦 → IsClosedSubgroup rho →
      (∀ k, (D (c.width k)).IsIrreducibleSummand (Pi k)) →
      (let νQ := positiveRationalQuotientHaarMeasure K (evenSO K (m - c.last) d) T i
       let R := quotientL2RightAction K (evenSO K (m - c.last) d) T i νQ
         (haarQuotientMeasureRightInvariant K (evenSO K (m - c.last) d) T i hi I eT hc)
       IsClosed (Pm : Set (QuotientL2 K (evenSO K (m - c.last) d) T i νQ)) ∧ Pm ≠ ⊥ ∧
         (∀ (g : AdelicGroupPoints K (evenSO K (m - c.last) d)), ∀ y ∈ Pm, R g y ∈ Pm) ∧
         ∀ Q : Submodule ℂ (QuotientL2 K (evenSO K (m - c.last) d) T i νQ), Q ≤ Pm →
           IsClosed (Q : Set (QuotientL2 K (evenSO K (m - c.last) d) T i νQ)) →
           (∀ (g : AdelicGroupPoints K (evenSO K (m - c.last) d)), ∀ y ∈ Q, R g y ∈ Q) →
             Q = ⊥ ∨ Q = Pm) →
      IsAutomorphicFunctionOn K (evenSO K m d) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K m d True e) (chamberUnipotentHom K m d True e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (evenSO K m d)).toMonoidHom) rho φ →
      IsInducedFromSlices he (fun k => (D (c.width k)).T) (fun k => (D (c.width k)).i)
        (fun k => (Pi k).map (D (c.width k)).space.subtype) T i Pm φ →
    ∀ (u : FinitePlace K) (rc : ℕ) (Nc : Fin rc → ℕ) (Pc : ∀ j, Submodule ℂ (D (Nc j)).space)
      (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
      (tm : FinitePlace K → ComplexCharacterParameter K (chamberParabolic K m d True e) →
        Fin (m - c.last + 1) → ℂˣ)
      (b : Kˣ) (B : ∀ v : FinitePlace K, SphericalPlaceData.{u,w} d v)
      (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K (m - c.last) d) (.inr v)))
      (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp c.widen)).length →
        ClassicalTits.Lattice (m + 1))
      (pair : ∀ (v : FinitePlace K) (_ : ComplexCharacterParameter K (chamberParabolic K m d True e)),
        Weight (m + 1) → Pair.{u,w} (B v).chart.F (Correspondence.baseExtension (B v).chart.F))
      (cont : ∀ v lam β, (pair v lam β).toFiniteRepresentation.IsContinuous),
      (∀ v, v ≠ u → (B v).chart.IsComponent b) →
      (∀ v, v ≠ u → IsPlaceSpecialMaximalCompact (m - c.last) d v (Kf v)) →
      {v : FinitePlace K | Kf v ≠ integralSubgroup K (m - c.last) d v}.Finite →
      IsGenericGlobalParameter.{u,y,uP,uA} K (m - c.last) d T i hi I eT hc u Kf Pm D rc Nc Pc →
      IsSphericalLeviDatum he u B Kf D Pi T i hi I eT hc Pm s tm →
      (∀ v, v ≠ u → ∀ lam, IsSphericalBlockPair (B v) c
        (twistedSatakeParameter he (B v) lam (s v) (tm v lam)) (pair v lam)) →
      (∀ v, v ≠ u → ¬ IsUnramifiedQuadratic (B v).chart.F (B v).eta →
        ∃ Cg : Correspondence.FullMap.{u,uP,uA} (B v).chart.F,
          Correspondence.IsFullCorrespondence (B v).chart.F Cg) →
    ∀ (U : FinitePlaceData d u)
      (L : Type v) [Field L] [CharZero L] [Algebra U.F.Carrier L] (z : L)
      (hz : z ^ 2 = algebraMap U.F.Carrier L U.dv.val)
      (C_u : ArthurNormalization.Conventions.{u,w} U.F (Correspondence.baseExtension U.F))
      (cGL : Correspondence.FullMap.{u, uP, uA} U.F)
      (W : c.ends → Type y) [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
      (σ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) U.F.Carrier) (W k))
      (Tk : ∀ k, W k →ₗ[ℂ] Pi k)
      (σt : ComplexCharacterParameter K (chamberParabolic K m d True e) →
        ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) U.F.Carrier) (W k))
      (W' : Fin rc → Type y) [∀ l, AddCommGroup (W' l)] [∀ l, Module ℂ (W' l)]
      (σ' : ∀ l, Representation ℂ (GL (Fin (Nc l)) U.F.Carrier) (W' l))
      (T' : ∀ l, W' l →ₗ[ℂ] Pc l)
      (ρ' : ∀ l, LRep .nonarchimedean (ClassicalReflection.Tower.base U.F) (Nc l))
      (X : ComplexCharacterParameter K (chamberParabolic K m d True e) →
        Weight (m + 1) → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base U.F) d)
      (pair_u : ComplexCharacterParameter K (chamberParabolic K m d True e) →
        Weight (m + 1) → Pair.{u,w} U.F (Correspondence.baseExtension U.F))
      (cont_u : ∀ lam β, (pair_u lam β).toFiniteRepresentation.IsContinuous),
      U.IsComponent b → Correspondence.IsBaseCharacter U.F U.ψ C_u.ψ →
      Correspondence.IsFullCorrespondence U.F cGL →
      (∀ k, (σ k).IsIrreducible ∧ Langlands.IsAdmissible (σ k) ∧ Tk k ≠ 0 ∧
        ∀ (g : GL (Fin (c.width k)) U.F.Carrier) (x : W k),
          (Tk k (σ k g x) : (D (c.width k)).space) =
            (D (c.width k)).action (GeneralLinearCuspidalData.placeInclusion K (c.width k) u
              (Matrix.GeneralLinearGroup.map U.eF.toRingHom g)) (Tk k x)) →
      (∀ l, (σ' l).IsIrreducible ∧ Langlands.IsAdmissible (σ' l) ∧ T' l ≠ 0 ∧
        ∀ (g : GL (Fin (Nc l)) U.F.Carrier) (x : W' l),
          (T' l (σ' l g x) : (D (Nc l)).space) =
            (D (Nc l)).action (GeneralLinearCuspidalData.placeInclusion K (Nc l) u
              (Matrix.GeneralLinearGroup.map U.eF.toRingHom g)) (T' l x)) →
      (∀ l (hl : 0 < Nc l), IsGLParameterOf U.F cGL ⟨Nc l, hl⟩
        (Correspondence.baseWeilEquiv U.F).toMulEquiv.toMonoidHom (ρ' l) (σ' l)) →
      (∀ lam k g x, σt lam k g x = (placeBlockCharacter he u U.eF lam k g : ℂ) • σ k g x) →
      (∀ lam, IsComponentLeviParameter U.F U.dv c z cGL (σt lam) ρ' (X lam)) →
      (∀ lam, ArthurNormalization.BlockPairs
        (Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m U.dv) z) (X lam) (pair_u lam)) →
    ∀ (mu_fin : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _))
      (mu_fin' : @Measure (AwayQuotient K m d e' e (finiteAwaySubgroup K m d u)) (borel _))
      (mu_inf : @Measure (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) (borel _))
      (mu_inf' : @Measure (AwayQuotient K m d e' e (archimedeanSubgroup K m d)) (borel _)),
      IsPinnedAwayMeasure u (fun v => (B v).chart) he he' mu_fin →
      IsPinnedAwayMeasure u (fun v => (B v).chart) he' he mu_fin' →
      IsFubiniCompatible u U he he' mu_inf mu_fin →
      IsFubiniCompatible u U he' he mu_inf' mu_fin' →
    ∀ (s₁ : ℕ) (ξ : Fin s₁ → AdelicGroupPoints K (evenSO K m d) → ℂ)
      (coeff : Fin s₁ → ComplexCharacterParameter K (chamberParabolic K m d True e) → ℂ)
      (Dc : Set (ComplexCharacterParameter K (chamberParabolic K m d True e)))
      (s₂ : ℕ) (χ : Fin s₂ → AdelicGroupPoints K (evenSO K m d) → ℂ)
      (coeff' : Fin s₁ → Fin s₂ → ComplexCharacterParameter K (chamberParabolic K m d True e') → ℂ)
      (Dc' : Set (ComplexCharacterParameter K (chamberParabolic K m d True e'))),
      (∀ j, IsMeromorphicInCoordinatesOn (coeff j) Dc) →
      (∀ j l, IsMeromorphicInCoordinatesOn (coeff' j l) Dc') →
      (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ x : AdelicGroupPoints K (evenSO K m d),
          archimedeanIntertwining he he' hK hK' mu_inf φ lam x =
            finiteHeightFactor he he' hK hK' lam x * ∑ j, coeff j lam * ξ j x) →
      (∀ j, ∃ R : ℝ, ∀ lam', r'.IsRegularParameter hA' hT' R lam' →
        ∀ x : AdelicGroupPoints K (evenSO K m d),
          IsArchimedeanIntegrable hK' mu_inf' (ξ j) lam' x ∧
          archimedeanIntertwining he' he hK' hK mu_inf' (ξ j) lam' x =
            finiteHeightFactor he' he hK' hK lam' x * ∑ l, coeff' j l lam' * χ l x) →
    ∀ (f f' : ComplexCharacterParameter K (chamberParabolic K m d True e) → ℂ)
      (Df Df' : Set (ComplexCharacterParameter K (chamberParabolic K m d True e))),
      IsMeromorphicInCoordinatesOn f Df → IsMeromorphicInCoordinatesOn f' Df' →
      (∃ R : ℝ,
        (∀ lam, r.IsRegularParameter hA hT R lam →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            sphericalEulerFactor (B v.1) he he' wt
              (pair v.1 lam) (cont v.1 lam)) (f lam)) ∧
        ∀ lam, r'.IsRegularParameter hA' hT' R
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            sphericalEulerFactor (B v.1) he' he wt
              (pair v.1 lam) (cont v.1 lam)) (f' lam)) →
    ∃ D₀ : Set (ComplexCharacterParameter K (chamberParabolic K m d True e)),
      IsOpenDenseInCoordinates D₀ ∧
      ∀ lam ∈ D₀, ∀ x : AdelicGroupPoints K (evenSO K m d),
        chamberNormalizingFactor U.F hz C_u he'.isChamberLabel_neg he.isChamberLabel_neg wt
            (pair_u lam) (cont_u lam) *
          chamberNormalizingFactor U.F hz C_u he.isChamberLabel_neg he'.isChamberLabel_neg wt
            (pair_u lam) (cont_u lam) *
            f lam * f' lam *
            ∑ j, coeff j lam * ∑ l, coeff' j l
              (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) *
              χ l x =
          φ x

end Langlands.Global.EvenOrthogonalGroupScheme
