import Langlands.Covering.CentralCoverTorusCommonDomainStatement

/-! # Level-uniform singularities of torus intertwining operators and the constant term

Two statements for split torus inducing data on finite central coverings, in the setting of
`CoverTorusCommonDomainStatement`.

* `CoverTorusConstantTermCriterionStatement`, for every finite central covering with rational
  and unipotent lifts: if the intertwining operators of a compact-finite section continue with
  an open dense domain of holomorphy `D`, then so does its Eisenstein series, in the Fréchet
  form of `CoverSmoothEisensteinMeromorphicContinuationFor` (Mœglin–Waldspurger I.3.4, II.1.7
  and IV.1.8–IV.1.9).
* `CoverTorusIntertwiningSingularitiesFor`, a property of one covering datum: the intertwining
  operators of all compact-finite sections, of every finite level, continue with one domain
  `rootHyperplaneFamilyComplement`, the complement of finitely many families of root
  hyperplanes `B(λ, β) = c` whose sets of constants `c` have closures with empty interior.

`rootHyperplaneFamilyComplement_isOpen_dense` proves that this domain is open and dense in
every linear coordinate system.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

section EisensteinContinuations

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- A continuation `E'` of the Eisenstein series of one section `φ` in the form of the
conclusion of `CoverEisensteinMeromorphicContinuationStatement`: `E'` agrees with the series
for sufficiently regular parameters and, near each point, is meromorphic into one Fréchet
space of uniform moderate growth, with automorphic values on a local domain of holomorphy. -/
def IsCoverEisensteinFrechetContinuation (hK : IsIwasawaCompact p K)
    (regular : ℝ → ComplexCharacterParameter F P → Prop) (φ : E → ℂ)
    (E' : ComplexCharacterParameter F P → E → ℂ) : Prop :=
  (∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, regular R₀ lam →
      E' lam = eisensteinSeries hK π σ φ lam) ∧
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ (f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L)
            (D : Set W),
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D ∧
            ∀ s ∈ D, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                E' (e s) ∧
              IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
                (K.comap (ofInfinite F G).toMonoidHom) rho (E' (e s))

/-- The conditions of `CoverSmoothEisensteinMeromorphicContinuationFor` for one section `φ`,
one continuation `E'` of its Eisenstein series and a given domain of holomorphy `D`. -/
def IsCoverSmoothEisensteinContinuationOn (hK : IsIwasawaCompact p K)
    (regular : ℝ → ComplexCharacterParameter F P → Prop) (φ : E → ℂ)
    (E' : ComplexCharacterParameter F P → E → ℂ) (D : Set (ComplexCharacterParameter F P)) :
    Prop :=
  IsCoverMeromorphicContinuationOn regular (eisensteinSeries hK π σ φ) E' D ∧
    (∀ lam ∈ D, IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π σ.range (E' lam)) ∧
    ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                E' (e s.val)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- `CoverSmoothEisensteinMeromorphicContinuationFor` for a space `S` of sections is the
existence of one domain `D` and of continuations satisfying
`IsCoverSmoothEisensteinContinuationOn` with that domain, one for each section of `S`. -/
theorem coverSmoothEisensteinMeromorphicContinuationFor_iff (hK : IsIwasawaCompact p K)
    (regular : ℝ → ComplexCharacterParameter F P → Prop) (S : Set (E → ℂ)) :
    CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK regular S ↔
      ∃ D : Set (ComplexCharacterParameter F P), ∀ φ ∈ S,
        ∃ E' : ComplexCharacterParameter F P → E → ℂ,
          IsCoverSmoothEisensteinContinuationOn hsmooth hcalc rho hN hrho π σ hK regular φ E' D := by
  constructor
  · rintro ⟨E', D, h⟩
    exact ⟨D, fun φ hφ => ⟨E' φ, h φ hφ⟩⟩
  · rintro ⟨D, h⟩
    choose! E' hE' using h
    exact ⟨E', D, hE'⟩

end EisensteinContinuations

section IntertwiningContinuations

/-- For every Weyl conjugation `w` from the parabolic `P` with split torus Levi `M` to an
associated parabolic `Q` with split torus Levi `M'`, every lift `ι_V` of the adelic points of
the unipotent radical of `Q` and every conjugate inducing character `χ'` of `χ`, the
intertwining operators `M(w, λ)φ` of the sections `φ ∈ S` have continuations with the one
domain of holomorphy `D`, whose values on `D` are smooth sections for `χ'`. The data and
hypotheses on the side of `Q` are those of `CoverTorusIntertwiningCommonDomainStatement`; the
condition for one `Q` is `CoverSmoothIntertwiningMeromorphicContinuationFor` with the domain
`D` fixed. -/
def CoverTorusIntertwiningContinuationOn {F : Type u} [Field F] [NumberField F]
    {G P M U : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (H : Subgroup E) (χ : H →* ℂˣ)
    (S : Set (E → ℂ)) (D : Set (ComplexCharacterParameter F P)) : Prop :=
  ∀ (Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A' : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine V.X.left]
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (a' : A'.toGrp ⟶ M') (r' : ParabolicRootPresentation q l' a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (_hA' : IsSplitTorus A'.toGrp) (_hT' : IsSplitTorus r'.data.T.toGrp) (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    l' ≫ π' = 𝟙 M' → IsWeylConjugation p l q l' w c →
    ∀ (jV : parabolicUnipotentImage F q iV →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (hK' : IsIwasawaCompact q K) (H' : Subgroup E) (χ' : H' →* ℂˣ),
      IsCoverTorusInducingCharacter π q l' σ H' χ' →
      let x := σ (rationalInnerPoint F G w)
      H' = H.map (MulAut.conj x).toMonoidHom →
      (∀ (h : H) (h' : H'), (h' : E) = x * h * x⁻¹ → χ' h' = χ h) →
        ∃ Mc : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ,
          ∀ φ ∈ S,
            IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
                (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ) (Mc φ) D ∧
              ∀ lam ∈ D, Mc φ lam ∈ coverSmoothTorusSections hsmooth hcalc rho π
                (parabolicCoverSubgroup σ iV l' jV) hK' H' χ'

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} {r : ParabolicRootPresentation p l a}
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  {hA : IsSplitTorus A.toGrp} {hT : IsSplitTorus r.data.T.toGrp}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {K : Subgroup (AdelicGroupPoints F G)} {hK : IsIwasawaCompact p K} {N d : ℕ}
  {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth} {H : Subgroup E} {χ : H →* ℂˣ}

/-- The condition `CoverTorusIntertwiningContinuationOn` passes to subspaces of sections. -/
theorem CoverTorusIntertwiningContinuationOn.mono {S S₀ : Set (E → ℂ)}
    {D : Set (ComplexCharacterParameter F P)} (hS : S₀ ⊆ S)
    (h : CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hK rho hsmooth hcalc H χ S D) :
    CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hK rho hsmooth hcalc H χ S₀ D := by
  intro Q M' V A' _ _ _ q _ iV l' _ a' r' _ _ _ hA' hT' π' w c hV hmul hπ' hw jV hjV hK' H' χ'
    hχ' x hH hχχ'
  obtain ⟨Mc, hMc⟩ := h Q M' V A' q iV l' a' r' hA' hT' π' w c hV hmul hπ' hw jV hjV hK' H' χ'
    hχ' hH hχχ'
  exact ⟨Mc, fun φ hφ => hMc φ (hS hφ)⟩

end IntertwiningContinuations

section RootHyperplaneFamilies

variable {F : Type u} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- The parameters `λ` off the root hyperplane families `B(λ, β) = c`, `c ∈ closure (Z β)`,
for the roots `β` of the finite set `roots`. Here `B(λ, β)` is `r.rootFunctional hA hT β λ`. -/
def rootHyperplaneFamilyComplement (roots : Finset (characterLattice A))
    (Z : characterLattice A → Set ℂ) : Set (ComplexCharacterParameter F P) :=
  {lam | ∀ β ∈ roots, r.rootFunctional hA hT β lam ∉ closure (Z β)}

omit [NumberField F] in
/-- If the root functionals of the roots in `roots` are nonzero and each closure
`closure (Z β)` has empty interior, then `rootHyperplaneFamilyComplement` is open and dense in
every linear coordinate system. -/
theorem rootHyperplaneFamilyComplement_isOpen_dense (roots : Finset (characterLattice A))
    (Z : characterLattice A → Set ℂ)
    (hZ : ∀ β ∈ roots, r.rootFunctional hA hT β ≠ 0 ∧ interior (closure (Z β)) = ∅)
    (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) :
    IsOpen (e ⁻¹' rootHyperplaneFamilyComplement r hA hT roots Z) ∧
      Dense (e ⁻¹' rootHyperplaneFamilyComplement r hA hT roots Z) := by
  classical
  let g : characterLattice A → (Fin n → ℂ) →L[ℂ] ℂ := fun β =>
    LinearMap.toContinuousLinearMap ((r.rootFunctional hA hT β).comp e.toLinearMap)
  have hg (β : characterLattice A) (s : Fin n → ℂ) : g β s = r.rootFunctional hA hT β (e s) :=
    rfl
  have hpre : e ⁻¹' rootHyperplaneFamilyComplement r hA hT roots Z =
      ⋂ β ∈ (roots : Set (characterLattice A)), g β ⁻¹' (closure (Z β))ᶜ := by
    ext s
    simp [rootHyperplaneFamilyComplement, hg]
  have hsurj : ∀ β ∈ roots, Function.Surjective (g β) := by
    intro β hβ z
    obtain ⟨y, hy⟩ : ∃ y, r.rootFunctional hA hT β y ≠ 0 := by
      by_contra h
      refine (hZ β hβ).1 (LinearMap.ext fun y => ?_)
      by_contra hy
      exact h ⟨y, hy⟩
    refine ⟨(z / r.rootFunctional hA hT β y) • e.symm y, ?_⟩
    rw [map_smul, hg, LinearEquiv.apply_symm_apply, smul_eq_mul, div_mul_cancel₀ _ hy]
  have hopen : ∀ β ∈ (roots : Set (characterLattice A)),
      IsOpen (g β ⁻¹' (closure (Z β))ᶜ) :=
    fun β _ => isClosed_closure.isOpen_compl.preimage (g β).continuous
  rw [hpre]
  refine ⟨roots.finite_toSet.isOpen_biInter hopen,
    dense_biInter_of_isOpen hopen roots.countable_toSet fun β hβ => ?_⟩
  exact (interior_eq_empty_iff_dense_compl.1 (hZ β hβ).2).preimage
    ((g β).isOpenMap (hsurj β hβ))

end RootHyperplaneFamilies

/-- The constant-term criterion for split torus inducing data on finite central coverings
(Mœglin–Waldspurger I.3.4, II.1.7, IV.1.8 and IV.1.9). Let `φ` be a compact-finite section
for a split torus inducing character `χ`, `E'` a continuation of its Eisenstein series in the
form of `CoverEisensteinMeromorphicContinuationStatement`, and `D` a set of parameters that is
open and dense in every linear coordinate system. Suppose that, for every Weyl conjugation to
an associated parabolic and every conjugate inducing character, the intertwining operator
`M(w, λ)φ` has a continuation with domain of holomorphy `D` and values on `D` among the smooth
sections for the conjugate character (`CoverTorusIntertwiningContinuationOn` for `{φ}`). Then
the Eisenstein series of `φ` has a continuation with domain of holomorphy `D` satisfying the
conditions of `CoverSmoothEisensteinMeromorphicContinuationFor`
(`IsCoverSmoothEisensteinContinuationOn`). -/
def CoverTorusConstantTermCriterionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
    ∀ φ ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
    ∀ E' : ComplexCharacterParameter F P → E → ℂ,
      IsCoverEisensteinFrechetContinuation hsmooth hcalc rho hN hrho π σ hK
        (r.IsRegularParameter hA hT) φ E' →
    ∀ D : Set (ComplexCharacterParameter F P),
      (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
        IsOpen (e ⁻¹' D) ∧ Dense (e ⁻¹' D)) →
      CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hK rho hsmooth hcalc H χ {φ} D →
      ∃ E'' : ComplexCharacterParameter F P → E → ℂ,
        IsCoverSmoothEisensteinContinuationOn hsmooth hcalc rho hN hrho π σ hK
          (r.IsRegularParameter hA hT) φ E'' D

/-- Level-uniform location of the singularities of the intertwining operators of
compact-finite sections with split torus inducing data, for one covering datum
`π : E → G(𝔸)` with the lift `σ` of `G(F)`. For every parabolic `P` with split torus Levi and
every inducing character `χ`, there are finitely many roots `β` of the unipotent radical, with
nonzero root functionals `B(·, β)`, and sets `Z β ⊆ ℂ` whose closures have empty interior, such
that the intertwining operators of all compact-finite sections for `χ`, of every finite level
and for every Weyl conjugation and conjugate character, have continuations with the one domain
of holomorphy `rootHyperplaneFamilyComplement`, the parameters off the hyperplanes
`B(λ, β) = c` with `c ∈ closure (Z β)`. The hypotheses `IsFiniteCentralCovering π` and
`IsRationalLift π σ` are not part of the property. -/
def CoverTorusIntertwiningSingularitiesFor (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E) : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom] (P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (jU : parabolicUnipotentImage F p iU →* E),
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ (H : Subgroup E) (χ : H →* ℂˣ), IsCoverTorusInducingCharacter π p l σ H χ →
      ∃ (roots : Finset (characterLattice A)) (Z : characterLattice A → Set ℂ),
        (roots : Set (characterLattice A)) ⊆ r.unipotentRoots ∧
        (∀ β ∈ roots, r.rootFunctional hA hT β ≠ 0 ∧ interior (closure (Z β)) = ∅) ∧
        CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hK rho hsmooth hcalc H χ
          (coverCompactFiniteTorusSections hsmooth hcalc rho π
            (parabolicCoverSubgroup σ iU l jU) hK H χ)
          (rootHyperplaneFamilyComplement r hA hT roots Z)

end Langlands.Covering.CentralCover
