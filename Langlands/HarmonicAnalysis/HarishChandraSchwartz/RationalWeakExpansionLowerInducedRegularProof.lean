import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerInducedRegular
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionDensityNonzero
import Langlands.Representation.Plancherel.DynamicDiscreteSupportConjugacy

/-! # Irreducibility and inequivalence of the lower induced representations at a regular twist -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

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
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'
set_option hygiene false in
local notation "jI'" => Standard.leviHom i ν (rootSet i ν I')

section NormalizerConjugate

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {M : Subgroup Γ}

/-- An equivalence of a representation with its normalizer conjugate, as a linear
automorphism of its space intertwining the action with its conjugate. -/
theorem exists_linearEquiv_of_normalizerConjugate_equiv (τ : SmoothRep.{0, u, uV} ℂ M)
    (g : Subgroup.normalizer (M : Set Γ))
    (h : Nonempty ((normalizerConjugate g τ).representation.Equiv τ.representation)) :
    ∃ E : τ ≃ₗ[ℂ] τ, ∀ (m : M) (v : τ),
      E (τ.representation m v) = τ.representation (normalizerConjugation g m) (E v) := by
  obtain ⟨E₀⟩ := h
  exact ⟨E₀.symm.toLinearEquiv, fun m v =>
    Representation.IntertwiningMap.isIntertwining _ _ E₀.symm.toIntertwiningMap m v⟩

end NormalizerConjugate

section Apply

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn

/-- The twisted lower representation is the twist `π ⊗ z` read through `e⁻¹`. -/
theorem lowerTwistedRepresentation_apply (z : unitaryUnramifiedCharacters νM)
    (m : DynamicOppositeStandardIntertwining.levi χs)
    (v : π.obj) :
    (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z).representation m v =
      (π.obj.twist z.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker νM ⟨z.val, z.property.1⟩)).representation
          ((eₛ).symm m) v :=
  rfl

end Apply

section Conjugator

variable (n₁ n₂ : normalizerPoints i)
  (hn₁ : conjugatedLevi i ν (rootSet i ν I) n₁ ≤ standardLevi i ν (rootSet i ν I'))
  (hn₂ : conjugatedLevi i ν (rootSet i ν I) n₂ ≤ standardLevi i ν (rootSet i ν I'))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))

set_option hygiene false in
local notation "χ₁" => lowerCocharacter i ν (rootSet i ν I') ζ n₁
set_option hygiene false in
local notation "χ₂" => lowerCocharacter i ν (rootSet i ν I') ζ n₂
set_option hygiene false in
local notation "e₁" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n₁ hn₁
set_option hygiene false in
local notation "e₂" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n₂ hn₂

set_option maxHeartbeats 1600000 in
/-- **A conjugator of two twisted lower representations at a regular twist comes from `M`.**
If `g ∈ M'(F)` conjugates the lower Levi of `n₁` onto that of `n₂` and a linear equivalence
intertwines `s₁(π ⊗ z)` with `s₂(π ⊗ z) ∘ Int(g)`, and `π ⊗ z` is regular, then
`n₂⁻¹ g n₁ ∈ M(F)`. -/
theorem conjugator_mem_standardLeviPoints (z : unitaryUnramifiedCharacters νM)
    (hz : z ∈ regularUnitaryTwists i ν I π.obj) (g : RationalPoint F 𝐋.X)
    (hg : ∀ x : RationalPoint F 𝐋.X, x ∈ DynamicOppositeStandardIntertwining.levi χ₁ ↔
      g * x * g⁻¹ ∈ DynamicOppositeStandardIntertwining.levi χ₂)
    (E : (lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z) ≃ₗ[ℂ]
      (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z))
    (hE : ∀ (m : DynamicOppositeStandardIntertwining.levi χ₁)
      (v : lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z),
      E ((lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation m v) =
        (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation
          ⟨g * m * g⁻¹, (hg m).mp m.property⟩ (E v)) :
    (n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G) ∈
      standardLeviPoints i ν (rootSet i ν I) := by
  let σ := π.obj.twist z.val.toMonoidHom
    (unramifiedCharacter_isOpen_ker νM ⟨z.val, z.property.1⟩)
  -- the conjugate of `m ∈ M` by `h = n₂⁻¹ g n₁`, read through the two Levi conjugations
  have hA (m : 𝐌) :
      (((e₂).symm ⟨g * e₁ m * g⁻¹, (hg _).mp (e₁ m).property⟩ : 𝐌) : rationalPoints G) =
        ((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G)) *
          (m : rationalPoints G) *
          ((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹ := by
    rw [lowerLeviConjugation_symm_coe]
    change (n₂ : rationalPoints G)⁻¹ *
      rationalPoints.map jI' (g * (e₁ m : RationalPoint F 𝐋.X) * g⁻¹) * n₂ = _
    rw [map_mul, map_mul, map_inv, map_lowerLeviConjugation]
    group
  have hnorm : ∀ x : rationalPoints G, x ∈ standardLeviPoints i ν (rootSet i ν I) ↔
      (((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹)⁻¹ * x *
        ((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹ ∈
          standardLeviPoints i ν (rootSet i ν I) := by
    intro x
    rw [inv_inv]
    constructor
    · intro hx
      rw [← hA ⟨x, hx⟩]
      exact Subtype.property _
    · intro hx
      let y₂ : DynamicOppositeStandardIntertwining.levi χ₂ := e₂ ⟨_, hx⟩
      have hy : g * (g⁻¹ * (y₂ : RationalPoint F 𝐋.X) * g) * g⁻¹ ∈
          DynamicOppositeStandardIntertwining.levi χ₂ := by
        have : g * (g⁻¹ * (y₂ : RationalPoint F 𝐋.X) * g) * g⁻¹ = y₂ := by group
        rw [this]
        exact y₂.property
      have hy₁ := (hg _).mpr hy
      have hx' : (((e₁).symm ⟨_, hy₁⟩ : 𝐌) : rationalPoints G) = x := by
        rw [lowerLeviConjugation_symm_coe]
        change (n₁ : rationalPoints G)⁻¹ *
          rationalPoints.map jI' (g⁻¹ * (y₂ : RationalPoint F 𝐋.X) * g) * n₁ = x
        rw [map_mul, map_mul, map_inv, map_lowerLeviConjugation]
        group
      rw [← hx']
      exact Subtype.property _
  by_contra hh
  let k : Subgroup.normalizer
      ((standardLeviPoints i ν (rootSet i ν I) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) :=
    ⟨((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹,
      Subgroup.mem_normalizer_iff''.mpr hnorm⟩
  have hk : (k : rationalPoints G) ∉ standardLeviPoints i ν (rootSet i ν I) := by
    intro h
    have h' := (standardLeviPoints i ν (rootSet i ν I)).inv_mem h
    change (((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g *
      (n₁ : rationalPoints G))⁻¹)⁻¹ ∈ standardLeviPoints i ν (rootSet i ν I) at h'
    rw [inv_inv] at h'
    exact hh h'
  refine hz k hk ⟨Representation.Equiv.mk E.symm fun m => LinearMap.ext fun v => ?_⟩
  change E.symm (σ.representation (normalizerConjugation k m) v) =
    σ.representation m (E.symm v)
  have h1 := hE (e₁ m) (E.symm v)
  have hEs : E (E.symm v) = v := E.apply_symm_apply v
  have hc : ((normalizerConjugation k m : 𝐌) : rationalPoints G) =
      (((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹)⁻¹ *
        (m : rationalPoints G) *
        ((n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G))⁻¹ := rfl
  have h2 : (e₂).symm ⟨g * e₁ m * g⁻¹, (hg _).mp (e₁ m).property⟩ = normalizerConjugation k m := by
    apply Subtype.ext
    rw [hA, hc, inv_inv]
  have h4 (w : π.obj) : (lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation
      (e₁ m) w = σ.representation m w := by
    rw [lowerTwistedRepresentation_apply, ContinuousMulEquiv.symm_apply_apply]
  have h5 (w : π.obj) : (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation
      ⟨g * e₁ m * g⁻¹, (hg _).mp (e₁ m).property⟩ w =
      σ.representation (normalizerConjugation k m) w := by
    rw [lowerTwistedRepresentation_apply, h2]
  have h3 : E (σ.representation m (E.symm v)) =
      σ.representation (normalizerConjugation k m) v := by
    refine Eq.trans ?_ (h5 v)
    refine Eq.trans ?_ (congrArg _ hEs)
    refine Eq.trans ?_ h1
    exact (congrArg E (h4 (E.symm v))).symm
  exact (congrArg E.symm h3).symm.trans (E.symm_apply_apply _)

end Conjugator

section Regular

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn

include hG hi hν hζ hn in
/-- A point of `M'(F)` whose conjugate by `n⁻¹` lies in `M(F)` lies in the lower Levi. -/
theorem mem_lowerLevi_of_conjugate_mem (g : RationalPoint F 𝐋.X)
    (key : (n : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n : rationalPoints G) ∈
      standardLeviPoints i ν (rootSet i ν I)) :
    g ∈ DynamicOppositeStandardIntertwining.levi χs := by
  have h1 : g = (eₛ ⟨_, key⟩ : RationalPoint F 𝐋.X) := by
    apply (leviRationalPointHomeomorph i ν I').injective
    apply Subtype.ext
    rw [leviRationalPointHomeomorph_apply_coe, leviRationalPointHomeomorph_apply_coe,
      map_lowerLeviConjugation]
    group
  rw [h1]
  exact Subtype.property _

set_option maxHeartbeats 1600000 in
/-- **Regularity descends to `M'`.** If `π ⊗ z` is regular for the normalizer of `M(F)` in
`G(F)`, then `s(π ⊗ z)` is regular for the normalizer of `(s·M)(F)` in `M'(F)`. -/
theorem lowerTwistedRepresentation_isNormalizerRegular (z : unitaryUnramifiedCharacters νM)
    (hz : z ∈ regularUnitaryTwists i ν I π.obj) :
    IsNormalizerRegular (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z) := by
  intro g' hg' hE₀
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_normalizerConjugate_equiv _ g' hE₀
  have hgn := Subgroup.mem_normalizer_iff''.mp g'.property
  have hg : ∀ x : RationalPoint F 𝐋.X, x ∈ DynamicOppositeStandardIntertwining.levi χs ↔
      (g' : RationalPoint F 𝐋.X)⁻¹ * x * ((g' : RationalPoint F 𝐋.X)⁻¹)⁻¹ ∈
        DynamicOppositeStandardIntertwining.levi χs := by
    intro x
    rw [inv_inv]
    exact hgn x
  have hab (m : DynamicOppositeStandardIntertwining.levi χs) :
      normalizerConjugation g' m = ⟨(g' : RationalPoint F 𝐋.X)⁻¹ * m *
        ((g' : RationalPoint F 𝐋.X)⁻¹)⁻¹, (hg m).mp m.property⟩ := by
    apply Subtype.ext
    change (g' : RationalPoint F 𝐋.X)⁻¹ * m * g' = (g' : RationalPoint F 𝐋.X)⁻¹ * m *
      ((g' : RationalPoint F 𝐋.X)⁻¹)⁻¹
    rw [inv_inv]
  have key := conjugator_mem_standardLeviPoints hG hi hν I I' hζ n n hn hn π z hz
    (g' : RationalPoint F 𝐋.X)⁻¹ hg E (fun m v => (hE m v).trans
      (congrArg (fun y => (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z).representation
        y (E v)) (hab m)))
  have h2 := mem_lowerLevi_of_conjugate_mem hG hi hν I I' hζ n hn _ key
  have h3 := (DynamicOppositeStandardIntertwining.levi χs).inv_mem h2
  rw [inv_inv] at h3
  exact hg' h3

/-- The lower induced representation is admissible. -/
theorem lowerInducedRepresentation_isAdmissible (z : unitaryUnramifiedCharacters νM) :
    (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).IsAdmissible :=
  DynamicRegularUnitaryInduction.normalizedInduction_isAdmissible χs _ hM' χs rfl
    ((SmoothRep.isAdmissible_twist_iff _ _ _).mpr
      (lowerRepresentation hG hi hν I I' hζ n hn π).property.2)

end Regular

section Main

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

set_option maxHeartbeats 1600000 in
include hs in
/-- **Irreducibility of the lower induced representation at a regular unitary twist**
(Waldspurger IV.2.2(i) applied in `M'`). -/
theorem lowerInducedRepresentation_isIrreducible
    (n : normalizerPoints i)
    (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (z : unitaryUnramifiedCharacters νM) (hz : z ∈ regularUnitaryTwists i ν I π.obj) :
    (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).IsIrreducible := by
  have h := DynamicRegularUnitaryInduction.normalizedInduction_isIrreducible_of_unitary_regular
    (lowerCocharacter i ν (rootSet i ν I') ζ n)
    (lowerRepresentation hG hi hν I I' hζ n hn π).obj
    (lowerCentral hG hi hν I I' hζ n hn CM)
    (hCN := lowerCentral_normal hG hi hν I I' hζ n hn CM)
    (lowerCentral_le_center hG hi hν I I' hζ n hn CM hCM)
    (mC := lowerQuotientMeasurableSpace hG hi hν I I' hζ n hn CM)
    (bC := lowerQuotientBorelSpace hG hi hν I I' hζ n hn CM)
    (lowerMeasure hG hi hν I I' hζ n hn CM mu)
    (hmu := lowerMeasure_isHaarMeasure hG hi hν I I' hζ n hn CM mu) hM'
    (lowerRepresentation_isSquareIntegrable hG hi hν I I' hζ n hn CM hCM mu π hsq)
    (lowerRepresentation hG hi hν I I' hζ n hn π).property.1
    (lowerCentral_isActualSplitCenter hG hi hν I I' hζ n hn sc hs)
    (lowerCocharacter i ν (rootSet i ν I') ζ n) rfl
    (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn ⟨z.val, z.property.1⟩)
    (fun _ => z.property.2 _)
    (lowerTwistedRepresentation_isNormalizerRegular hG hi hν I I' hζ n hn π z hz)
  exact h

set_option maxHeartbeats 1600000 in
/-- The twisted lower representation is square integrable modulo the conjugated centre. -/
theorem lowerTwistedRepresentation_isSquareIntegrable
    (n : normalizerPoints i)
    (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (z : unitaryUnramifiedCharacters νM) :
    IsSquareIntegrableModCentralSubgroup (lowerCentral hG hi hν I I' hζ n hn CM)
      (lowerCentral_le_center hG hi hν I I' hζ n hn CM hCM)
      (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z).representation
      (lowerMeasure hG hi hν I I' hζ n hn CM mu) :=
  isSquareIntegrableModCentralSubgroup_unitaryTwist
    (lowerCentral hG hi hν I I' hζ n hn CM) (lowerCentral_le_center hG hi hν I I' hζ n hn CM hCM)
    (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ _) (fun _ => z.property.2 _)
    (lowerMeasure hG hi hν I I' hζ n hn CM mu)
    (lowerRepresentation_isSquareIntegrable hG hi hν I I' hζ n hn CM hCM mu π hsq)

/-- The twisted lower representation is irreducible. -/
theorem lowerTwistedRepresentation_isIrreducible
    (n : normalizerPoints i)
    (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
    (z : unitaryUnramifiedCharacters νM) :
    (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z).IsIrreducible :=
  (SmoothRep.isIrreducible_twist_iff _ _ _).mpr
    (lowerRepresentation hG hi hν I I' hζ n hn π).property.1

set_option maxHeartbeats 1600000 in
include hs in
/-- **A conjugator in `M'(F)` between equivalent lower induced representations.** -/
theorem exists_lowerConjugator
    (n₁ n₂ : normalizerPoints i)
    (hn₁ : conjugatedLevi i ν (rootSet i ν I) n₁ ≤ standardLevi i ν (rootSet i ν I'))
    (hn₂ : conjugatedLevi i ν (rootSet i ν I) n₂ ≤ standardLevi i ν (rootSet i ν I'))
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (z : unitaryUnramifiedCharacters νM) (hz : z ∈ regularUnitaryTwists i ν I π.obj)
    (Eq : (lowerInducedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation.Equiv
      (lowerInducedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation) :
    ∃ g : RationalPoint F 𝐋.X, ∃ hg : ∀ x : RationalPoint F 𝐋.X,
        x ∈ DynamicOppositeStandardIntertwining.levi (lowerCocharacter i ν (rootSet i ν I') ζ n₁) ↔
          g * x * g⁻¹ ∈
            DynamicOppositeStandardIntertwining.levi (lowerCocharacter i ν (rootSet i ν I') ζ n₂),
      ∃ E : (lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z) ≃ₗ[ℂ]
          (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z),
        ∀ (m : DynamicOppositeStandardIntertwining.levi
            (lowerCocharacter i ν (rootSet i ν I') ζ n₁))
          (v : lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z),
          E ((lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation m v) =
            (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation
              ⟨g * m * g⁻¹, (hg m).mp m.property⟩ (E v) := by
  have hirr : ((normalizedInductionFunctor
      (DynamicOppositeStandardIntertwining.decomposition
        (lowerCocharacter i ν (rootSet i ν I') ζ n₁))
      (radical_isClosed (lowerCocharacter i ν (rootSet i ν I') ζ n₁))).obj
      (lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z)).IsIrreducible :=
    lowerInducedRepresentation_isIrreducible hG hi hν I I' hζ sc hs π mu n₁ hn₁ hsq z hz
  have h := DynamicDiscreteSupportConjugacy.exists_conjugation_of_normalizedInduction_embedding
    (G := 𝐋) hM'
    (lowerCocharacter i ν (rootSet i ν I') ζ n₁) (lowerCocharacter i ν (rootSet i ν I') ζ n₂)
    (lowerTwistedRepresentation hG hi hν I I' hζ n₁ hn₁ π z)
    (lowerTwistedRepresentation hG hi hν I I' hζ n₂ hn₂ π z)
    (lowerCentral hG hi hν I I' hζ n₁ hn₁ CM)
    (hCN₁ := lowerCentral_normal hG hi hν I I' hζ n₁ hn₁ CM)
    (lowerCentral_le_center hG hi hν I I' hζ n₁ hn₁ CM hCM)
    (mC₁ := lowerQuotientMeasurableSpace hG hi hν I I' hζ n₁ hn₁ CM)
    (bC₁ := lowerQuotientBorelSpace hG hi hν I I' hζ n₁ hn₁ CM)
    (lowerMeasure hG hi hν I I' hζ n₁ hn₁ CM mu)
    (hmu₁ := lowerMeasure_isHaarMeasure hG hi hν I I' hζ n₁ hn₁ CM mu)
    (lowerCentral hG hi hν I I' hζ n₂ hn₂ CM)
    (hCN₂ := lowerCentral_normal hG hi hν I I' hζ n₂ hn₂ CM)
    (lowerCentral_le_center hG hi hν I I' hζ n₂ hn₂ CM hCM)
    (mC₂ := lowerQuotientMeasurableSpace hG hi hν I I' hζ n₂ hn₂ CM)
    (bC₂ := lowerQuotientBorelSpace hG hi hν I I' hζ n₂ hn₂ CM)
    (lowerMeasure hG hi hν I I' hζ n₂ hn₂ CM mu)
    (hmu₂ := lowerMeasure_isHaarMeasure hG hi hν I I' hζ n₂ hn₂ CM mu)
    (lowerCentral_isActualSplitCenter hG hi hν I I' hζ n₁ hn₁ sc hs)
    (lowerCentral_isActualSplitCenter hG hi hν I I' hζ n₂ hn₂ sc hs)
    (lowerTwistedRepresentation_isSquareIntegrable hG hi hν I I' hζ sc hs π mu n₁ hn₁ hsq z)
    (lowerTwistedRepresentation_isSquareIntegrable hG hi hν I I' hζ sc hs π mu n₂ hn₂ hsq z)
    (lowerTwistedRepresentation_isIrreducible hG hi hν I I' hζ π n₁ hn₁ z)
    (lowerTwistedRepresentation_isIrreducible hG hi hν I I' hζ π n₂ hn₂ z)
    hirr
    Eq.toIntertwiningMap Eq.injective
  exact h

include hG hi hν hζ in
/-- If `n₂⁻¹ g n₁ ∈ M(F)` for some `g ∈ M'(F)`, then `n₂ n₁⁻¹` represents an element of
`W^{M'}`. -/
theorem weyl_mem_lowerWeylSubgroup_of_conjugator
    (n₁ n₂ : normalizerPoints i)
    (hn₁ : conjugatedLevi i ν (rootSet i ν I) n₁ ≤ standardLevi i ν (rootSet i ν I'))
    (g : RationalPoint F 𝐋.X)
    (key : (n₂ : rationalPoints G)⁻¹ * rationalPoints.map jI' g * (n₁ : rationalPoints G) ∈
      standardLeviPoints i ν (rootSet i ν I)) :
    (QuotientGroup.mk n₂ : relativeWeylGroup i) * (QuotientGroup.mk n₁)⁻¹ ∈
      lowerWeylSubgroup i ν (rootSet i ν I') := by
  have hprod : (n₂ : rationalPoints G) * (n₁ : rationalPoints G)⁻¹ =
      rationalPoints.map jI' (g * (lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I')
        hG hi hν (rootSet_subset i ν I) ζ hζ n₁ hn₁
          ⟨_, (standardLeviPoints i ν (rootSet i ν I)).inv_mem key⟩ : RationalPoint F 𝐋.X)) := by
    rw [map_mul, map_lowerLeviConjugation]
    group
  have hmem : ((n₂ * n₁⁻¹ : normalizerPoints i) : rationalPoints G) ∈
      standardLeviPoints i ν (rootSet i ν I') := by
    change (n₂ : rationalPoints G) * (n₁ : rationalPoints G)⁻¹ ∈
      standardLeviPoints i ν (rootSet i ν I')
    rw [hprod]
    exact (leviRationalPointHomeomorph i ν I' _).property
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact (mem_standardRelativeWeylGroup_iff i ν).mpr ⟨n₂ * n₁⁻¹, hmem, rfl⟩

include hs in
/-- **Equivalent lower induced representations at a regular twist have the same Weyl index.**
If the lower induced representations of two admissible normalizer elements `n₁`, `n₂` are
equivalent at a regular unitary twist, then `n₂ n₁⁻¹` represents an element of `W^{M'}`. -/
theorem weyl_mem_lowerWeylSubgroup_of_lowerInduced_equiv
    (n₁ n₂ : normalizerPoints i)
    (hn₁ : conjugatedLevi i ν (rootSet i ν I) n₁ ≤ standardLevi i ν (rootSet i ν I'))
    (hn₂ : conjugatedLevi i ν (rootSet i ν I) n₂ ≤ standardLevi i ν (rootSet i ν I'))
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (z : unitaryUnramifiedCharacters νM) (hz : z ∈ regularUnitaryTwists i ν I π.obj)
    (h : Nonempty ((lowerInducedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation.Equiv
      (lowerInducedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation)) :
    (QuotientGroup.mk n₂ : relativeWeylGroup i) * (QuotientGroup.mk n₁)⁻¹ ∈
      lowerWeylSubgroup i ν (rootSet i ν I') := by
  obtain ⟨Eq⟩ := h
  obtain ⟨g, hg, E, hE⟩ := exists_lowerConjugator hG hi hν I I' hζ sc hs π mu n₁ n₂ hn₁ hn₂
    hsq z hz Eq
  exact weyl_mem_lowerWeylSubgroup_of_conjugator hG hi hν I I' hζ n₁ n₂ hn₁ g
    (conjugator_mem_standardLeviPoints hG hi hν I I' hζ n₁ n₂ hn₁ hn₂ π z hz g hg E hE)

omit [BorelSpace (𝐌 ⧸ CM)] in
/-- `LowerInducedRegularStatement` holds. -/
theorem lowerInducedRegular [BorelSpace (𝐌 ⧸ CM)] :
    LowerInducedRegularStatement hG hi hν I I' hζ sc hs π mu := by
  intro hsq z hz
  refine ⟨fun n hn => ⟨lowerInducedRepresentation_isAdmissible hG hi hν I I' hζ n hn π z,
    lowerInducedRepresentation_isIrreducible hG hi hν I I' hζ sc hs π mu n hn hsq z hz⟩,
    fun n₁ n₂ hn₁ hn₂ h => weyl_mem_lowerWeylSubgroup_of_lowerInduced_equiv hG hi hν I I' hζ
      sc hs π mu n₁ n₂ hn₁ hn₂ hsq z hz h, ?_⟩
  intro R s t hst
  refine ⟨fun Eq => hst ?_⟩
  have h := weyl_mem_lowerWeylSubgroup_of_lowerInduced_equiv hG hi hν I I' hζ sc hs π mu
    (R.normalizer s) (R.normalizer t) (R.levi_le s) (R.levi_le t) hsq z hz ⟨Eq⟩
  rw [R.normalizer_spec t, R.normalizer_spec s] at h
  have h' := (weylIndexMk_eq_iff i ν (rootSet i ν I) (rootSet i ν I') (R.weyl s) (R.weyl t)).mpr h
  rw [R.weyl_spec, R.weyl_spec] at h'
  exact h'

end Main

end Langlands.HarishChandraSchwartz.WeakExpansion
