import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Representation.RealReductive.Bridge.HarrisClozelRepresentation
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryPacketParameters
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryWeyl
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Langlands.Shimura.PEL.HarrisOnePlaceDiscreteSeriesStatement
import Langlands.Shimura.PEL.HarrisKottwitzMatrixCenter
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductInfinitesimal
import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacket

/-!
# The one-place Harris classification from the discrete-series parametrization

See the paired Markdown.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.Archimedean Langlands.Algebra

universe a h

variable {n : ℕ}

/-! ## Weyl conjugacy -/

/-- Weyl conjugacy of forms on the compact Cartan subalgebra `clozelCartan n` is an equivalence
relation. -/
theorem isWeylConjugate_clozelCartan_equivalence (hn : 0 < n) :
    Equivalence ((clozelNoncompactZero n).IsWeylConjugate (clozelCartan n)) := by
  let ν : (clozelCartan n →ₗ[ℝ] ℂ) → Fin n → ℂ := fun lam j =>
    -Complex.I * lam (clozelCartanElem (Pi.single j 1))
  have key : ∀ lam lam' : clozelCartan n →ₗ[ℝ] ℂ,
      (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) lam lam' ↔
        ∃ σ : Equiv.Perm (Fin n), (∀ k, (σ k).val < n - 1 ↔ k.val < n - 1) ∧
          ν lam = ν lam' ∘ σ := by
    intro lam lam'
    have h := isWeylConjugate_cartanForm_iff hn (ν lam) (ν lam')
    rwa [← eq_cartanForm lam, ← eq_cartanForm lam'] at h
  refine ⟨fun lam => (key lam lam).mpr ⟨1, fun k => Iff.rfl, rfl⟩, fun {a b} hab => ?_,
    fun {a b c} hab hbc => ?_⟩
  · obtain ⟨σ, hσ, he⟩ := (key a b).mp hab
    refine (key b a).mpr ⟨σ⁻¹, fun k => ?_, ?_⟩
    · simpa using (hσ (σ⁻¹ k)).symm
    · rw [he]
      funext k
      simp
  · obtain ⟨σ, hσ, he⟩ := (key a b).mp hab
    obtain ⟨τ, hτ, he'⟩ := (key b c).mp hbc
    refine (key a c).mpr ⟨τ * σ, fun k => (hτ (σ k)).trans (hσ k), ?_⟩
    rw [he, he']
    rfl

/-! ## The centre of the Harris group -/

/-- An element of the centre of `HarrisUnitaryGroup n Unit ()` is a scalar `t • 1` with `t` on
the unit circle. -/
theorem exists_circle_eq_smul_one_of_mem_center (hn : 0 < n)
    (z : Subgroup.center (HarrisUnitaryGroup n Unit ())) :
    ∃ t : Circle, (z.val.val : Unit → Matrix (Fin n) (Fin n) ℂ) () = (t : ℂ) • 1 := by
  obtain ⟨w, hw⟩ := exists_harrisSignatureCircleScalar_eq_of_mem_center (I := Unit) () hn z.2
  refine ⟨w (), ?_⟩
  have h := congrArg (fun u => u.val.val) (harrisSignatureCircleScalar_component n () w ())
  rw [← hw, ← Algebra.algebraMap_eq_smul_one]
  exact h

/-- `clozelNoncompactUnitaryZeroGroupEquiv n` carries the centre into the centre. -/
theorem clozelNoncompactUnitaryZeroGroupEquiv_mem_center
    (z : Subgroup.center (HarrisUnitaryGroup n Unit ())) :
    clozelNoncompactUnitaryZeroGroupEquiv n z.val ∈
      Subgroup.center (clozelNoncompactUnitary n).zeroGroup := by
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  obtain ⟨g', rfl⟩ := (clozelNoncompactUnitaryZeroGroupEquiv n).surjective g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 g']

/-! ## The centre of the enveloping algebra -/

/-- `harrisMatrixPlaceLie n Unit ()` is bijective: with one place it reindexes the only
matrix factor. -/
theorem harrisMatrixPlaceLie_unit_bijective :
    Function.Bijective (harrisMatrixPlaceLie n Unit ()) := by
  have happ : ∀ X, (harrisMatrixPlaceLie n Unit () X).matrices () =
      Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n)) X := fun X => by
    rw [harrisMatrixPlaceLie_apply, HarrisUnitaryLieAlgebra.matrices_mk, Pi.single_eq_same]
  constructor
  · intro X Y hXY
    have := happ X
    rw [hXY, happ Y] at this
    exact ((Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).injective this).symm
  · intro Y
    refine ⟨(Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).symm (Y.matrices ()), ?_⟩
    have h := happ ((Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).symm (Y.matrices ()))
    rw [AlgEquiv.apply_symm_apply] at h
    funext u
    cases u
    exact h

/-- Lifting a representation composed with a Lie homomorphism is lifting it after the induced
map of enveloping algebras. -/
theorem lift_comp_eq_lift_map {L L' W : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L']
    [LieAlgebra ℂ L'] [AddCommGroup W] [Module ℂ W] (π : L' →ₗ⁅ℂ⁆ Module.End ℂ W)
    (f : L →ₗ⁅ℂ⁆ L') (x : UniversalEnvelopingAlgebra ℂ L) :
    UniversalEnvelopingAlgebra.lift ℂ (π.comp f) x =
      UniversalEnvelopingAlgebra.lift ℂ π (LieEnvelopingEquiv.map f x) := by
  have hlift : UniversalEnvelopingAlgebra.lift ℂ (π.comp f) =
      (UniversalEnvelopingAlgebra.lift ℂ π).comp (LieEnvelopingEquiv.map f) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]
  rw [hlift, AlgHom.comp_apply]

/-- Every central element of the enveloping algebra of `HarrisUnitaryLieAlgebra n Unit` is the
image of a central element of `U(𝔤𝔩_n(ℂ))` under `harrisMatrixPlaceLie n Unit ()`. -/
theorem exists_map_harrisMatrixPlaceLie_eq
    (Z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Unit))) :
    ∃ z : VermaGL.center n,
      LieEnvelopingEquiv.map (harrisMatrixPlaceLie n Unit ()) (z : VermaGL.glU n) = Z := by
  let pe := LieEquiv.ofBijective (harrisMatrixPlaceLie n Unit ()) harrisMatrixPlaceLie_unit_bijective
  refine ⟨LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping pe).symm Z, ?_⟩
  rw [LieEnvelopingEquiv.center_apply]
  exact (LieEnvelopingEquiv.enveloping pe).apply_symm_apply (Z : _)

/-! ## The Harish-Chandra space is nonzero -/

/-- The Harish-Chandra space of an irreducible unitary representation of the group of
`clozelNoncompactZero n` is nonzero: it is dense in the nonzero Hilbert space. -/
theorem nontrivial_harishChandraSpace
    (δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup)
    (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary) :
    Nontrivial (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet) := by
  have hadm : IsAdmissibleLC δ.toFrechet.action (clozelNoncompactZero n).maximalCompact :=
    (clozelNoncompactZero n).isAdmissible_of_isIrreducible_isUnitary δ hirr hunit
  have hdense :
      (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet).topologicalClosure = ⊤ := by
    have h := topologicalClosure_inf_kFiniteVectors (clozelNoncompactZero n) δ.toFrechet ⊤
      isClosed_univ fun _ _ _ => trivial
    rwa [top_inf_eq, ← harishChandraSpace_eq_kFiniteVectors _ _ hadm] at h
  have : Nontrivial δ.toFrechet.Space := hirr.1
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  have hH0 : harishChandraSpace (clozelNoncompactZero n) δ.toFrechet = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨x, hx⟩ : harishChandraSpace (clozelNoncompactZero n) δ.toFrechet) 0)
  have hbot : (⊥ : Submodule ℂ δ.toFrechet.Space).topologicalClosure = ⊥ :=
    le_bot_iff.1 (Submodule.topologicalClosure_minimal _ le_rfl (by
      rw [Submodule.bot_coe]
      exact isClosed_singleton))
  rw [hH0, hbot] at hdense
  exact bot_ne_top hdense

/-! ## The infinitesimal character -/

/-- Two Lie actions of the Harris Lie algebra have a common infinitesimal character as soon as
`Z(𝔤𝔩_n(ℂ))` acts on both, through the index-reversing matrix place, by the same scalars. -/
theorem hasCommonInfinitesimalCharacter_of_harrisMatrixPlace
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ψ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W} (c : VermaGL.center n → ℂ)
    (hξ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n Unit ())) z = c z • 1)
    (hψ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ψ.comp (harrisMatrixPlaceLie n Unit ())) z = c z • 1) :
    HasCommonInfinitesimalCharacter ξ ψ := by
  intro Z
  obtain ⟨z, hzZ⟩ := exists_map_harrisMatrixPlaceLie_eq Z
  exact ⟨c z, (congrArg (UniversalEnvelopingAlgebra.lift ℂ ξ) hzZ).symm.trans
      ((lift_comp_eq_lift_map _ _ _).symm.trans (hξ z)),
    (congrArg (UniversalEnvelopingAlgebra.lift ℂ ψ) hzZ).symm.trans
      ((lift_comp_eq_lift_map _ _ _).symm.trans (hψ z))⟩

/-- If two Lie actions of the Harris Lie algebra on nonzero spaces have a common infinitesimal
character, then the scalars by which `Z(𝔤𝔩_n(ℂ))` acts on them through the index-reversing matrix
place agree. -/
theorem eq_of_hasCommonInfinitesimalCharacter
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] [AddCommGroup W] [Module ℂ W]
    [Nontrivial W]
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ψ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : HasCommonInfinitesimalCharacter ξ ψ) {c d : VermaGL.center n → ℂ}
    (hψ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ψ.comp (harrisMatrixPlaceLie n Unit ())) z = d z • 1)
    (hξ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n Unit ())) z = c z • 1)
    (z : VermaGL.center n) : d z = c z := by
  obtain ⟨e, h1, h2⟩ := hasCommonInfinitesimalCharacter_harrisMatrixPlace n Unit h () z
  exact (Langlands.Shimura.KottwitzReal.eq_of_smul_one_eq_smul_one ((hψ z).symm.trans h2)).trans
    (Langlands.Shimura.KottwitzReal.eq_of_smul_one_eq_smul_one ((hξ z).symm.trans h1)).symm

/-- **The infinitesimal character of a Harris matrix realization.** Let `δ` be an irreducible
unitary representation of the group of `clozelNoncompactZero n`, with Harish-Chandra module
action `dπ` on which the centre of the enveloping algebra acts through the infinitesimal
character `χ` of a regular parameter `lam`. Let `ξ` be a nonzero Lie module on which
`Z(𝔤𝔩_n(ℂ))` acts, through the index-reversing matrix place, by the lower Verma character of the
reversed weight `wt ∘ rev`. Then `ξ` and the Lie action `harrisClozelLie hirr hunit dπ` of the
Harris Lie algebra have a common infinitesimal character exactly when `lam` is a parameter of
the packet of `wt`. -/
theorem hasCommonInfinitesimalCharacter_harrisClozelLie_iff
    {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [Nontrivial V₀]
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V₀} {wt : Fin n → ℤ}
    (hwt : Antitone wt)
    (hξ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n Unit ())) z =
        VermaShifted.character n (fun p => (wt p.rev : ℂ)) z • 1)
    {δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup}
    (hirr : δ.IsIrreducible) (hunit : δ.IsUnitary)
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet)}
    {lam : clozelCartan n →ₗ[ℝ] ℂ}
    (hreg : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) lam)
    {χ : (clozelNoncompactZero n).envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : (clozelNoncompactZero n).IsInfinitesimalCharacterOfParameter (clozelCartan n)
      ((· ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) ''
        (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) lam)
      (lam ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) 0 χ)
    (hact : ∀ z : (clozelNoncompactZero n).envelopingCenter,
      Langlands.Archimedean.envelopingAction dπ z =
        algebraMap ℂ (Module.End ℂ (harishChandraSpace (clozelNoncompactZero n) δ.toFrechet))
          (χ z)) :
    HasCommonInfinitesimalCharacter ξ (harrisClozelLie hirr hunit dπ) ↔
      IsPacketParameter wt lam := by
  have := nontrivial_harishChandraSpace δ hirr hunit
  have hkey : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ
        ((dπ.comp (harrisClozelLieEquiv n).toLieHom).comp (harrisMatrixPlaceLie n Unit ())) z =
        χ (clozelCenterEquiv z) • 1 := fun z =>
    (lift_harrisMatrixPlaceLie_center dπ z).trans
      ((hact (clozelCenterEquiv z)).trans (Algebra.algebraMap_eq_smul_one _))
  rw [← infinitesimalCharacter_eq_weight_iff_of_isRegular hwt hreg hχ]
  refine (commonCharacter_conj_iff ξ (dπ.comp (harrisClozelLieEquiv n).toLieHom)
    (harrisClozelFiniteEquiv δ hirr hunit).symm).trans ⟨fun hc z => ?_, fun hz => ?_⟩
  · exact (eq_of_hasCommonInfinitesimalCharacter hc hkey hξ z)
  · exact hasCommonInfinitesimalCharacter_of_harrisMatrixPlace _ hξ
      fun z => (hkey z).trans (congrArg (fun c : ℂ => c • (1 : Module.End ℂ _)) (hz z))

/-- A member of the packet of `wt` in matrix coordinates has, as a representation of the group
of `clozelNoncompactZero n`, a parameter of the packet of `wt`: any regular parameter `lam` whose
infinitesimal character `χ` acts on a Harish-Chandra module of it is a packet parameter. -/
theorem isPacketParameter_of_isHarrisMatrixPacketMember
    {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀] [Nontrivial V₀]
    {μ : Measure (HarrisUnitaryGroup n Unit ())}
    {η : Subgroup.center (HarrisUnitaryGroup n Unit ()) →* ℂˣ}
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V₀} {wt : Fin n → ℤ}
    (hwt : Antitone wt)
    (hξ : ∀ z : VermaGL.center n,
      UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n Unit ())) z =
        VermaShifted.character n (fun p => (wt p.rev : ℂ)) z • 1)
    {T : HarrisMatrixRealRepresentation.{0, h} n Unit ()}
    (hT : IsHarrisMatrixPacketMember n Unit () μ η ξ T)
    {ρ : Representation ℂ (clozelNoncompactZero n).maximalCompact
      (harishChandraSpace (clozelNoncompactZero n) (harrisClozelRepresentation T).toFrechet)}
    {dπ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ
      (harishChandraSpace (clozelNoncompactZero n) (harrisClozelRepresentation T).toFrechet)}
    (hHC : IsHarishChandraModuleOf (clozelNoncompactZero n) (harrisClozelRepresentation T).toFrechet
      ρ dπ)
    {lam : clozelCartan n →ₗ[ℝ] ℂ}
    (hreg : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) lam)
    {χ : (clozelNoncompactZero n).envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : (clozelNoncompactZero n).IsInfinitesimalCharacterOfParameter (clozelCartan n)
      ((· ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) ''
        (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) lam)
      (lam ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) 0 χ)
    (hact : ∀ z : (clozelNoncompactZero n).envelopingCenter,
      Langlands.Archimedean.envelopingAction dπ z =
        algebraMap ℂ (Module.End ℂ (harishChandraSpace (clozelNoncompactZero n)
          (harrisClozelRepresentation T).toFrechet)) (χ z)) :
    IsPacketParameter wt lam := by
  have hirr := harrisClozelRepresentation_isIrreducible T
  have hunit : (harrisClozelRepresentation T).IsUnitary := fun g x y =>
    hT.1.1 ((clozelNoncompactUnitaryZeroGroupEquiv n).symm g) x y
  have hlie : harrisClozelLie hirr hunit dπ = T.lie :=
    harrisClozelLie_eq hirr hunit hHC (lie := T.lie) T.differentiates
  refine (hasCommonInfinitesimalCharacter_harrisClozelLie_iff hwt hξ hirr hunit hreg hχ hact).mp ?_
  rw [hlie]
  exact hT.2.2

/-! ## The central character -/

/-- **The central character of a packet member.** Let `δ` be a representation of the group of
`clozelNoncompactZero n` on which the centre acts through a character `ξc` of the compact Cartan
subgroup with differential `lam - ρ_lam`, for a parameter `lam` of the packet of `wt`. Then an
element of the centre of `HarrisUnitaryGroup n Unit ()` with matrix `t • 1` acts by
`t ^ ∑ p, wt p`; so the transported action has every central character `η` with this
property. -/
theorem harrisClozelAction_center_of_isPacketParameter (hn : 0 < n)
    {wt : Fin n → ℤ} (hwt : Antitone wt)
    {η : Subgroup.center (HarrisUnitaryGroup n Unit ()) →* ℂˣ}
    (hcent : ∀ (t : Circle) (z : Subgroup.center (HarrisUnitaryGroup n Unit ())),
      (z.val.val : Unit → Matrix (Fin n) (Fin n) ℂ) () = (t : ℂ) • 1 →
        η z = Circle.toUnits t ^ (∑ p, wt p))
    {lam : clozelCartan n →ₗ[ℝ] ℂ} (hp : IsPacketParameter wt lam)
    (hZ : Subgroup.center (clozelNoncompactUnitary n).zeroGroup ≤
      (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n))
    {ξc : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ}
    (hξc : (clozelNoncompactZero n).IsCharacterDifferential (clozelCartan n) ξc
      (lam - RealReductiveGroup.rho
        ((clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) lam)))
    {δ : HilbertRepresentation.{0, h} (clozelNoncompactUnitary n).zeroGroup}
    (hδ : ∀ (z : Subgroup.center (clozelNoncompactUnitary n).zeroGroup) (x : δ.Space),
      δ.action (z : (clozelNoncompactUnitary n).zeroGroup) x =
        ((ξc ⟨z, hZ z.property⟩ : ℂˣ) : ℂ) • x)
    (z : Subgroup.center (HarrisUnitaryGroup n Unit ())) (x : δ.Space) :
    harrisClozelAction δ z.val x = (η z : ℂ) • x := by
  obtain ⟨t, ht⟩ := exists_circle_eq_smul_one_of_mem_center hn z
  let z' : Subgroup.center (clozelNoncompactUnitary n).zeroGroup :=
    ⟨clozelNoncompactUnitaryZeroGroupEquiv n z.val,
      clozelNoncompactUnitaryZeroGroupEquiv_mem_center z⟩
  have h2 := hp.character_of_scalar hwt hξc ⟨z', hZ z'.property⟩ t ht
  calc harrisClozelAction δ z.val x
      = δ.action (z' : (clozelNoncompactUnitary n).zeroGroup) x := rfl
    _ = ((ξc ⟨z', hZ z'.property⟩ : ℂˣ) : ℂ) • x := hδ z' x
    _ = (η z : ℂ) • x := by rw [h2, hcent t z ht]

/-! ## The classification -/

/-- **The one-place Harris classification from the discrete-series parametrization.** If the
discrete-series parametrization `DiscreteSeriesParametrizationStatement` holds for the groups
`U(n - 1, 1)` (the real reductive groups `clozelNoncompactUnitary n`, `0 < n`), then the
one-place Harris classification `HarrisOnePlaceDiscreteSeriesStatement` holds: the bounded
equivalence classes of members of the matrix packet of an antitone weight `wt` are in bijection
with the real Weyl cosets. -/
def HarrisOnePlaceFromParametrizationStatement : Prop :=
  (∀ n : ℕ, 0 < n →
      DiscreteSeriesParametrizationStatement.{0, 0, h} (clozelNoncompactUnitary n)) →
    HarrisOnePlaceDiscreteSeriesStatement.{a, h}

set_option maxHeartbeats 400000 in
/-- Proof of `HarrisOnePlaceFromParametrizationStatement`: the parameter of a packet member,
read through the bridge to `clozelNoncompactZero n`, gives the bijection with the Weyl classes of
packet parameters, `packetParameterClassesEquiv`. -/
theorem harrisOnePlaceFromParametrization :
    HarrisOnePlaceFromParametrizationStatement.{a, h} := by
  intro hDS n hn V₀ _ _ _ μ _ η ξ wt hwt hcent hξ
  obtain ⟨hcov, hreal, hequiv, hinf, hZ, hcentc⟩ :=
    hDS n hn (clozelNoncompactUnitary_isInnerType n)
      (connectedSpace_clozelNoncompactUnitary_zeroGroup hn) (μ.map (harrisClozelZeroEquiv n))
      (ContinuousMulEquiv.isHaarMeasure_map μ (harrisClozelZeroEquiv n)) (clozelCartan n)
      (isCompactCartan_clozelCartan (n := n))
  -- the parameter of a packet member
  have hmem : ∀ T : {R : HarrisMatrixRealRepresentation.{0, h} n Unit () //
      IsHarrisMatrixPacketMember n Unit () μ η ξ R},
      ∃ lam : {lam : clozelCartan n →ₗ[ℝ] ℂ // IsPacketParameter wt lam},
        (clozelNoncompactZero n).IsDiscreteSeriesOfParameter (clozelCartan n) lam
          (μ.map (harrisClozelZeroEquiv n)) (harrisClozelRepresentation T.val) := by
    rintro ⟨T, hT⟩
    have hds : IsDiscreteSeries (clozelNoncompactZero n) (harrisClozelRepresentation T)
        (μ.map (harrisClozelZeroEquiv n)) :=
      (isDiscreteSeries_clozelNoncompactZero_iff _ μ).mpr hT.1
    obtain ⟨lam, hreg, hlam⟩ := hcov _ (harrisClozelRepresentation_isIrreducible T) hds
    obtain ⟨ρ, dπ, χ, hHC, hχ, hact⟩ := hinf lam _ hlam
    exact ⟨⟨lam, isPacketParameter_of_isHarrisMatrixPacketMember hwt hξ hT hHC hreg.2 hχ hact⟩,
      hlam⟩
  choose par hpar using hmem
  have hweyl : Equivalence (fun p q : {lam : clozelCartan n →ₗ[ℝ] ℂ // IsPacketParameter wt lam} =>
      (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) p q) :=
    ⟨fun p => (isWeylConjugate_clozelCartan_equivalence hn).refl p,
      fun h => (isWeylConjugate_clozelCartan_equivalence hn).symm h,
      fun h h' => (isWeylConjugate_clozelCartan_equivalence hn).trans h h'⟩
  let Φ : HarrisMatrixPacketClasses.{0, a, h} n Unit () μ η ξ →
      Quot (fun p q : {lam : clozelCartan n →ₗ[ℝ] ℂ // IsPacketParameter wt lam} =>
        (clozelNoncompactZero n).IsWeylConjugate (clozelCartan n) p q) :=
    Quotient.lift (fun T => Quot.mk _ (par T)) fun T T' hTT' =>
      Quot.sound ((hequiv _ _ _ _ (hpar T) (hpar T')).mp
        ((harrisClozelRepresentation_isEquivalent_iff T.val T'.val).mpr hTT'))
  have hinj : Function.Injective Φ := by
    intro c c'
    refine Quotient.inductionOn₂ c c' fun T T' hΦ => ?_
    have h : Quot.mk _ (par T) = Quot.mk _ (par T') := hΦ
    apply Quotient.sound
    exact (harrisClozelRepresentation_isEquivalent_iff T.val T'.val).mp
      ((hequiv _ _ _ _ (hpar T) (hpar T')).mpr (hweyl.eqvGen_iff.mp (Quot.eqvGen_exact h)))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨lam, hp⟩⟩
    obtain ⟨δ, hδ⟩ := hreal lam (hp.isHarishChandraParameter hwt)
    obtain ⟨ρ, dπ, χ, hHC, hχ, hact⟩ := hinf lam δ hδ
    obtain ⟨ξc, -, hξc, hcδ⟩ := hcentc lam δ hδ
    have hirr : δ.IsIrreducible := hδ.2.2.2.2.1
    have hds := hδ.2.2.2.2.2.1
    have hunit : δ.IsUnitary := isUnitary_of_isUnitaryOnZeroGroup hds.1
    have hT : IsHarrisMatrixPacketMember n Unit () μ η ξ
        (harrisClozelMatrixRepresentation hirr hunit hHC) :=
      ⟨(isDiscreteSeries_clozelNoncompactZero_iff δ μ).mp hds,
        harrisClozelAction_center_of_isPacketParameter hn hwt hcent hp hZ hξc hcδ,
        (hasCommonInfinitesimalCharacter_harrisClozelLie_iff hwt hξ hirr hunit
          (hp.isHarishChandraParameter hwt).2 hχ hact).mpr hp⟩
    refine ⟨Quotient.mk _ ⟨_, hT⟩, (Quot.sound ?_ :
      Quot.mk _ (par ⟨_, hT⟩) = Quot.mk _ ⟨lam, hp⟩)⟩
    exact (hequiv _ _ _ _ (hpar ⟨_, hT⟩) hδ).mp
      (harrisClozelRepresentation_harrisClozelMatrixRepresentation_isEquivalent hirr hunit hHC)
  exact ⟨(Equiv.ofBijective Φ ⟨hinj, hsurj⟩).trans (packetParameterClassesEquiv hn hwt)⟩

end Langlands.RealReductive
