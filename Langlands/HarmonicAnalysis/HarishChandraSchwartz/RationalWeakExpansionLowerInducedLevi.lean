import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegular
import Langlands.Representation.Aubert.General.InductionCentralCharacter
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Representation.Jacquet.StandardCasselmanConstantTerm
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # The lower induced representations on the standard Levi points -/

noncomputable section

set_option maxRecDepth 8000

universe u uV uG uW

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.Aubert.General

section CentralElement

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G))

/-- A central element of the ambient group lying in the Levi acts on a normalized induced
representation by the scalar by which it acts on the inducing representation. -/
theorem normalizedInductionFunctor_central_apply
    (A : SmoothRep.{0, uG, uV} ℂ M) (m : M) (hm : (m : G) ∈ Subgroup.center G) (c : ℂ)
    (hc : ∀ v : A, A.representation m v = c • v)
    (f : (normalizedInductionFunctor h hU).obj A) :
    ((normalizedInductionFunctor h hU).obj A).representation (m : G) f = c • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval P (inducingRepresentation h hU A) f (x * (m : G)) =
    c • Induction.eval P (inducingRepresentation h hU A) f x
  rw [Subgroup.mem_center_iff.mp hm x]
  let p : P := ⟨m, h.levi_le m.property⟩
  change Induction.eval P (inducingRepresentation h hU A) f ((p : G) * x) = _
  rw [normalizedInductionFunctor_covariant h hU A f p x,
    closedHalfCharacter_eq_one_of_mem_center U P hU h.le_normalizer p hm,
    Units.val_one, one_smul, h.projection_levi]
  exact hc _

end CentralElement

end Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')

section Representations

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Torus points of the lower ambient group lie in the Levi of the lower cocharacter. -/
theorem torusPoint_mem_lowerLevi (t : rationalPoints T.toGrp) :
    rationalPoints.map (Standard.leviTorusHom i ν (rootSet i ν I')) t ∈
      DynamicOppositeStandardIntertwining.levi χs := by
  have hr : rationalPoints.map (Standard.leviTorusHom i ν (rootSet i ν I')) t ∈
      (SubgroupFunctor.range (Standard.leviTorusHom i ν (rootSet i ν I'))).carrier
        (Over.mk (𝟙 _)) :=
    SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
  exact torusCentralizer_le_dynamicCentralizer _ _ _
    (range_le_torusCentralizer (Standard.leviTorusHom i ν (rootSet i ν I')) _ hr)


omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem rationalPoints_map_comp_apply {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

variable {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A point of the split component `A` of `M'`, read in the rational points of the Levi scheme
`M'`, is the torus point given by `qA`. -/
theorem leviRationalPointHomeomorph_symm_standardComponentHom (a : rationalPoints A.toGrp) :
    (leviRationalPointHomeomorph i ν I').symm (standardComponentHom hA a) =
      rationalPoints.map (Standard.leviTorusHom i ν (rootSet i ν I'))
        (rationalPoints.map qA a) := by
  apply (leviRationalPointHomeomorph i ν I').injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  show rationalPoints.map (qA ≫ i) a = rationalPoints.map (Standard.leviHom i ν (rootSet i ν I'))
    (rationalPoints.map (Standard.leviTorusHom i ν (rootSet i ν I')) (rationalPoints.map qA a))
  rw [← rationalPoints_map_comp_apply, ← rationalPoints_map_comp_apply,
    Standard.leviTorusHom_comp]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A point of the split component `A` of `M'` is central in the rational points of the Levi
scheme `M'`. -/
theorem leviRationalPointHomeomorph_symm_standardComponentHom_mem_center
    (a : rationalPoints A.toGrp) :
    (leviRationalPointHomeomorph i ν I').symm (standardComponentHom hA a) ∈
      Subgroup.center (RationalPoint F 𝐋.X) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply (leviRationalPointHomeomorph i ν I').injective
  rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact (standardComponentHom_commute hA a _).symm

/-- **The split component of `M'` in the lower Levi.** The homomorphism
`A(F) → (s·M)(F)` sending `a` to its image in the rational points of the Levi scheme `M'`, which
lies in the Levi of the lower cocharacter because it is a torus point. -/
def lowerComponentHom :
    rationalPoints A.toGrp →* DynamicOppositeStandardIntertwining.levi χs :=
  ((leviRationalPointHomeomorph i ν I').symm.toMonoidHom.comp
    (standardComponentHom hA)).codRestrict _ fun a => by
      change (leviRationalPointHomeomorph i ν I').symm (standardComponentHom hA a) ∈ _
      rw [leviRationalPointHomeomorph_symm_standardComponentHom]
      exact torusPoint_mem_lowerLevi I' n _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- The value of `lowerComponentHom` in the rational points of `M'` is the inverse image of the
point of `A` under `leviRationalPointHomeomorph`. -/
theorem coe_lowerComponentHom (a : rationalPoints A.toGrp) :
    ((lowerComponentHom I' n hA a : DynamicOppositeStandardIntertwining.levi χs) :
        RationalPoint F 𝐋.X) =
      (leviRationalPointHomeomorph i ν I').symm (standardComponentHom hA a) :=
  rfl

/-- **The split component of `M'` pulled back to `M(F)`.** The composite of `lowerComponentHom`
with the inverse conjugation `e⁻¹ : (s·M)(F) → M(F)`; its values are central in `M(F)`. -/
def lowerComponentCenterHom : rationalPoints A.toGrp →* Subgroup.center 𝐌 :=
  (((eₛ).symm.toMonoidHom.comp (lowerComponentHom I' n hA))).codRestrict _ fun a => by
    change (eₛ).symm (lowerComponentHom I' n hA a) ∈ Subgroup.center 𝐌
    rw [Subgroup.mem_center_iff]
    intro y
    apply (eₛ).injective
    rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp
      (leviRationalPointHomeomorph_symm_standardComponentHom_mem_center I' hA a)
      ((eₛ y : DynamicOppositeStandardIntertwining.levi χs) : RationalPoint F 𝐋.X)

/-- **The character of `A(F)` on the lower induced representation.** For a unitary unramified
character `z` of `M(F)` and a unitary central character `c` of `π`, the product
`a ↦ sz(a') · c(e⁻¹(a'))`, where `a'` is the image of `a` in the lower Levi and
`sz = z ∘ e⁻¹`. -/
def lowerComponentCharacter (z : unitaryUnramifiedCharacters νM)
    (c : UnitaryCentralCharacter π.obj.representation) : rationalPoints A.toGrp →* ℂˣ :=
  ((lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom.comp (lowerComponentHom I' n hA)) *
    c.character.comp (lowerComponentCenterHom hG hi hν I I' hζ n hn hA)

/-- The character `lowerComponentCharacter` is unitary. -/
theorem norm_lowerComponentCharacter (z : unitaryUnramifiedCharacters νM)
    (c : UnitaryCentralCharacter π.obj.representation) (a : rationalPoints A.toGrp) :
    ‖((lowerComponentCharacter hG hi hν I I' hζ n hn π hA z c a : ℂˣ) : ℂ)‖ = 1 := by
  have h1 : ‖(((lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom (lowerComponentHom I' n hA a) : ℂˣ) : ℂ)‖ = 1 :=
    z.property.2 ((eₛ).symm (lowerComponentHom I' n hA a))
  have h2 := c.norm_eq_one (lowerComponentCenterHom hG hi hν I I' hζ n hn hA a)
  change ‖((((lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom (lowerComponentHom I' n hA a)) *
      c.character (lowerComponentCenterHom hG hi hν I I' hζ n hn hA a) : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, h1, h2, mul_one]

/-- **The lower induced representation on the standard Levi points** `M'(F)`: the lower induced
representation `I^{M'}_{M'∩s·P}(s(π ⊗ z))`, transported from the rational points of the Levi
scheme `M'` to the subgroup `M'(F)` of `G(F)` along `leviRationalPointHomeomorph`. -/
abbrev lowerInducedLeviRepresentation (z : unitaryUnramifiedCharacters νM) :
    Representation ℂ (levi i ν I') (lowerInducedRepresentation hG hi hν I I' hζ n hn π z) :=
  (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).representation.comp
    (leviRationalPointHomeomorph i ν I').symm.toMonoidHom

/-- **The split component acts by `lowerComponentCharacter`.** A point `a` of the split
component `A` of `M'` acts on the lower induced representation by the scalar
`lowerComponentCharacter z c a`. -/
theorem lowerInducedLeviRepresentation_standardComponentHom (z : unitaryUnramifiedCharacters νM)
    (c : UnitaryCentralCharacter π.obj.representation) (a : rationalPoints A.toGrp)
    (f : lowerInducedRepresentation hG hi hν I I' hζ n hn π z) :
    lowerInducedLeviRepresentation hG hi hν I I' hζ n hn π z (standardComponentHom hA a) f =
      ((lowerComponentCharacter hG hi hν I I' hζ n hn π hA z c a : ℂˣ) : ℂ) • f := by
  change (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).representation
      ((lowerComponentHom I' n hA a : DynamicOppositeStandardIntertwining.levi χs) :
        RationalPoint F 𝐋.X) f = _
  refine Langlands.Aubert.General.normalizedInductionFunctor_central_apply (decomposition χs)
    (radical_isClosed χs) (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z)
    (lowerComponentHom I' n hA a)
    (leviRationalPointHomeomorph_symm_standardComponentHom_mem_center I' hA a) _
    (fun v => ?_) f
  have h := c.acts (lowerComponentCenterHom hG hi hν I I' hζ n hn hA a) v
  exact (congrArg (fun w => (((lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom (lowerComponentHom I' n hA a) : ℂˣ) : ℂ) • w)
      h).trans (smul_smul _ _ v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- Precomposition with a surjective homomorphism preserves inequivalence. -/
theorem isEmpty_equiv_comp_of_surjective {H K : Type*} [Monoid H] [Monoid K]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W) (f : H →* K)
    (hf : Function.Surjective f) (h : IsEmpty (ρ.Equiv σ)) :
    IsEmpty (Representation.Equiv (ρ.comp f) (σ.comp f)) :=
  ⟨fun e => h.false (Representation.Equiv.mk e.toLinearEquiv fun g => by
    obtain ⟨x, rfl⟩ := hf g
    exact e.isIntertwining' x)⟩

end Representations

section Family

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {qA : A.toGrp ⟶ T.toGrp}
  (hA : IsCompatibleStandardSplitComponent i ν (rootSet i ν I') A qA)
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
/-- **The family `τ_s` at a regular unitary twist** (Waldspurger V.1.1, proof). Assume
`LowerInducedRegularStatement`. For `π` square integrable modulo the split centre, `z` a regular
unitary twist and a system of representatives `n_s` of the Weyl indices, the lower induced
representations `τ_s` on `M'(F)` are admissible, irreducible and pairwise inequivalent, and the
split component `A(F)` of `M'` acts on each `τ_s` by a unitary character. -/
theorem lowerInducedLevi_family_of_regular [BorelSpace (𝐌 ⧸ CM)]
    (hLIR : LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu)
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (z : unitaryUnramifiedCharacters νM) (hz : z ∈ regularUnitaryTwists i ν I π.obj) :
    (∀ s, IsAdmissible (lowerInducedLeviRepresentation hG hi hν I I' hζ (R.normalizer s)
      (R.levi_le s) π z)) ∧
    (∀ s, (lowerInducedLeviRepresentation hG hi hν I I' hζ (R.normalizer s)
      (R.levi_le s) π z).IsIrreducible) ∧
    (∀ s t, s ≠ t → IsEmpty ((lowerInducedLeviRepresentation hG hi hν I I' hζ (R.normalizer s)
      (R.levi_le s) π z).Equiv (lowerInducedLeviRepresentation hG hi hν I I' hζ
        (R.normalizer t) (R.levi_le t) π z))) ∧
    ∃ ψ : WeylIndex i ν (rootSet i ν I) (rootSet i ν I') → rationalPoints A.toGrp →* ℂˣ,
      (∀ s a, ‖((ψ s a : ℂˣ) : ℂ)‖ = 1) ∧
      ∀ s a (w : lowerInducedRepresentation hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π z),
        lowerInducedLeviRepresentation hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π z
          (standardComponentHom hA a) w = ((ψ s a : ℂˣ) : ℂ) • w := by
  have hL := hLIR hsq z hz
  obtain ⟨c, -⟩ := hsq.2
  refine ⟨fun s => ?_, fun s => ?_, fun s t hst => ?_, ?_⟩
  · exact isAdmissible_comp_continuousMulEquiv _ (leviRationalPointHomeomorph i ν I').symm
      ((hL.1 (R.normalizer s) (R.levi_le s)).1)
  · exact Langlands.Induction.isIrreducible_comp_of_surjective _ _
      (leviRationalPointHomeomorph i ν I').symm.surjective
      ((hL.1 (R.normalizer s) (R.levi_le s)).2)
  · exact isEmpty_equiv_comp_of_surjective _ _ _
      (leviRationalPointHomeomorph i ν I').symm.surjective (hL.2.2 R s t hst)
  · exact ⟨fun s => lowerComponentCharacter hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hA
        z c, fun s a => norm_lowerComponentCharacter hG hi hν I I' hζ _ _ π hA z c a,
      fun s a w => lowerInducedLeviRepresentation_standardComponentHom hG hi hν I I' hζ _ _ π
        hA z c a w⟩

end Family

end Langlands.HarishChandraSchwartz.WeakExpansion
