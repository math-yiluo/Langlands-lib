import Langlands.Representation.Classification.ConjugateMultisegmentSocle
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Unitary.ConjugateEquiv

/-! # Complex conjugation of Langlands data -/

noncomputable section

namespace Langlands

open CategoryTheory GeneralLinear MeasureTheory

universe uG uF uV

section Coefficients

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- Conjugate the values of a smooth functional on the conjugate representation. -/
private def pullbackConjFunctional (ℓ : SmoothDual (ConjSpace.rep ρ)) : SmoothDual ρ :=
  ⟨{ toFun := fun v => starRingEnd ℂ (ℓ.val (ConjSpace.equiv V v))
     map_add' := fun v w => by simp only [map_add]
     map_smul' := fun c v => by
       simp only [map_smulₛₗ, map_mul, smul_eq_mul, Complex.conj_conj, RingHom.id_apply] }, by
    obtain ⟨K, hK⟩ := ℓ.property
    refine ⟨K, fun k => LinearMap.ext fun v => ?_⟩
    exact congrArg (fun f : Module.Dual ℂ (ConjSpace V) =>
      starRingEnd ℂ (f (ConjSpace.equiv V v))) (hK k)⟩

/-- A unitary central character conjugates with its representation. -/
private def conjugateCentralCharacter (c : UnitaryCentralCharacter ρ) :
    UnitaryCentralCharacter (ConjSpace.rep ρ) where
  character := (Units.map (starRingEnd ℂ).toMonoidHom).comp c.character
  isOpen_ker := by
    have hker : ((Units.map (starRingEnd ℂ).toMonoidHom).comp c.character).ker =
        c.character.ker := by
      ext z
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
      constructor
      · intro hz
        apply Units.ext
        apply (starRingEnd ℂ).injective
        simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hz
      · intro hz
        rw [hz, map_one]
    rw [hker]
    exact c.isOpen_ker
  norm_eq_one z := by
    change ‖starRingEnd ℂ (c.character z : ℂ)‖ = 1
    rw [Complex.norm_conj, c.norm_eq_one]
  acts z v := by
    rw [ConjSpace.rep_apply, c.acts, map_smulₛₗ, LinearEquiv.apply_symm_apply]
    rfl

private theorem coefficientNorm_conjugate (c : UnitaryCentralCharacter ρ)
    (ℓ : SmoothDual (ConjSpace.rep ρ)) (v : ConjSpace V) :
    (conjugateCentralCharacter c).coefficientNorm ℓ v =
      c.coefficientNorm (pullbackConjFunctional ℓ) ((ConjSpace.equiv V).symm v) := by
  funext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change ‖ℓ.val (ConjSpace.rep ρ g v)‖ = ‖starRingEnd ℂ (ℓ.val (ConjSpace.rep ρ g v))‖
  rw [Complex.norm_conj]

variable [MeasurableSpace (G ⧸ Subgroup.center G)]

/-- The descended absolute smooth matrix coefficients preserve their `L^(2+ε)` bounds. -/
private theorem temperedModCenter_conjugate {μ : Measure (G ⧸ Subgroup.center G)}
    [μ.IsHaarMeasure] (h : IsTemperedModCenter ρ μ) :
    IsTemperedModCenter (ConjSpace.rep ρ) μ := by
  obtain ⟨ha, c, hc⟩ := h
  refine ⟨isAdmissible_conjRep ha, conjugateCentralCharacter c, fun ℓ v ε hε => ?_⟩
  rw [coefficientNorm_conjugate]
  exact hc _ _ ε hε

/-- The descended absolute smooth matrix coefficients preserve their `L²` bounds. -/
private theorem squareIntegrableModCenter_conjugate [IsTopologicalGroup G]
    [BorelSpace (G ⧸ Subgroup.center G)] {μ : Measure (G ⧸ Subgroup.center G)}
    [μ.IsHaarMeasure] (h : IsSquareIntegrableModCenter ρ μ) :
    IsSquareIntegrableModCenter (ConjSpace.rep ρ) μ := by
  obtain ⟨ha, c, hc⟩ := h
  refine ⟨isAdmissible_conjRep ha, conjugateCentralCharacter c, fun ℓ v => ?_⟩
  rw [coefficientNorm_conjugate]
  exact hc _ _

end Coefficients

namespace Classification

variable {G : Type uG} [Group G] {V V' W W' : Type uV}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- A linear equivalence of the quotient representation transports the quotient relation. -/
theorem IsIrreducibleQuotient.of_targetEquiv {ρ : Representation ℂ G V}
    {π : Representation ℂ G W} {π' : Representation ℂ G W'} (h : IsIrreducibleQuotient ρ π)
    (e : π.Equiv π') : IsIrreducibleQuotient ρ π' := by
  obtain ⟨hπ, q, hq⟩ := h
  exact ⟨(CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hπ,
    e.toIntertwiningMap.comp q, e.toLinearEquiv.surjective.comp hq⟩

/-- Conjugate-linear equivalences on source and target transport a surjective intertwiner. -/
theorem IsIrreducibleQuotient.of_conjEquiv {ρ : Representation ℂ G V}
    {ρ' : Representation ℂ G V'} {π : Representation ℂ G W} {π' : Representation ℂ G W'}
    (N : V ≃ₗ⋆[ℂ] V') (hN : ∀ g v, N (ρ g v) = ρ' g (N v))
    (M : W ≃ₗ⋆[ℂ] W') (hM : ∀ g w, M (π g w) = π' g (M w))
    (h : IsIrreducibleQuotient ρ π) : IsIrreducibleQuotient ρ' π' := by
  obtain ⟨hπ, q, hq⟩ := h
  have hNs (g : G) (v : V') : N.symm (ρ' g v) = ρ g (N.symm v) := by
    apply N.injective
    rw [N.apply_symm_apply, hN, N.apply_symm_apply]
  let q' : ρ'.IntertwiningMap π' :=
    { toFun := fun v => M (q (N.symm v))
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun c v => by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ, Complex.conj_conj, RingHom.id_apply]
      isIntertwining' := fun g => LinearMap.ext fun v => by
        change M (q (N.symm (ρ' g v))) = π' g (M (q (N.symm v)))
        rw [hNs, Representation.IntertwiningMap.isIntertwining, hM] }
  exact ⟨isIrreducible_of_conjEquiv M hM hπ, q',
    M.surjective.comp (hq.comp N.symm.surjective)⟩

end Classification

namespace PadicField.TopologicalData

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n F.Carrier) V}

private theorem isTempered_conjugate (h : T.IsTempered ρ) : T.IsTempered (ConjSpace.rep ρ) := by
  let := T.topology
  let := T.centralQuotientMeasurableSpace n
  intro μ hμ
  exact temperedModCenter_conjugate (h μ)

private theorem isSquareIntegrable_conjugate (h : T.IsSquareIntegrable ρ) :
    T.IsSquareIntegrable (ConjSpace.rep ρ) := by
  let := T.topology
  have := T.generalLinearTopologicalGroup n
  let := T.centralQuotientMeasurableSpace n
  have := T.centralQuotientBorelSpace n
  intro μ hμ
  exact squareIntegrableModCenter_conjugate (h μ)

private theorem isEssentiallySquareIntegrable_conjugate (h : T.IsEssentiallySquareIntegrable ρ) :
    T.IsEssentiallySquareIntegrable (ConjSpace.rep ρ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, (isSquareIntegrable_iff_of_equiv (T := T) ?_).mp (isSquareIntegrable_conjugate hs)⟩
  exact ConjSpace.conjTwistEquiv (T.determinantPowerCharacter n (-s))
    (T.conj_determinantPowerCharacter n (-s)) ρ

private def conjugateUnitaryExponent (a : UnitaryExponentData (T.determinantNorm n) ρ) :
    UnitaryExponentData (T.determinantNorm n) (ConjSpace.rep ρ) where
  exponent := a.exponent
  form := a.form.conjugateComap (ConjSpace.equiv V).symm.toLinearMap
    (ConjSpace.equiv V).symm.injective fun g v => by
      change (ConjSpace.equiv V).symm
        ((T.determinantPowerCharacter n (-a.exponent) g : ℂ) • ConjSpace.rep ρ g v) =
        (T.determinantPowerCharacter n (-a.exponent) g : ℂ) • ρ g ((ConjSpace.equiv V).symm v)
      rw [map_smulₛₗ, T.conj_determinantPowerCharacter, ConjSpace.rep_apply,
        LinearEquiv.symm_apply_apply]

namespace TemperedLanglandsDatum

variable (d : TemperedLanglandsDatum.{uV,uF} T n)

/-- Conjugate the tempered blocks and keep the real exponents and their order. -/
def conj : TemperedLanglandsDatum.{uV,uF} T n where
  shape := d.shape
  blocks i := letI := T.topology; (d.blocks i).conj
  irreducible i := letI := T.topology; SmoothRep.isIrreducible_conj (d.irreducible i)
  tempered i := letI := T.topology; isTempered_conjugate (d.tempered i)
  exponent := d.exponent
  strictAnti := d.strictAnti

private theorem exists_standardModule_conjEquiv : letI := T.topology
    ∃ N : d.standardModule ≃ₗ⋆[ℂ] d.conj.standardModule,
      ∀ g v, N (d.standardModule.representation g v) =
        d.conj.standardModule.representation g (N v) := by
  let := T.topology
  apply T.exists_productConjEquiv d.shape (T.twistedBlocks d.shape d.blocks d.exponent)
    (T.twistedBlocks d.shape d.conj.blocks d.exponent) (fun i => (d.blocks i).conjEquiv)
  intro i g v
  change (d.blocks i).conjEquiv ((T.determinantPowerCharacter (d.shape.size i) (d.exponent i) g : ℂ) •
      (d.blocks i).representation g v) =
    (T.determinantPowerCharacter (d.shape.size i) (d.exponent i) g : ℂ) •
      (d.blocks i).conj.representation g ((d.blocks i).conjEquiv v)
  rw [map_smulₛₗ, T.conj_determinantPowerCharacter]
  rfl

/-- Conjugation of the standard module agrees with the module of conjugate data. -/
theorem standardModule_conj : letI := T.topology
    Nonempty ((ConjSpace.rep d.standardModule.representation).Equiv
      d.conj.standardModule.representation) := by
  let := T.topology
  obtain ⟨N, hN⟩ := d.exists_standardModule_conjEquiv
  exact ⟨ConjSpace.repEquiv N hN⟩

/-- A Langlands quotient conjugates along with the standard module. -/
theorem IsLanglandsQuotient.conj {d : TemperedLanglandsDatum.{uV,uF} T n}
    {π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : d.IsLanglandsQuotient π) : letI := T.topology; d.conj.IsLanglandsQuotient π.conj := by
  let := T.topology
  obtain ⟨N, hN⟩ := d.exists_standardModule_conjEquiv
  exact Classification.IsIrreducibleQuotient.of_conjEquiv N hN π.conjEquiv π.conjEquiv_action h

end TemperedLanglandsDatum

namespace SquareIntegrableLanglandsDatum

/-- Conjugate the essentially square-integrable blocks, preserving the exponents. -/
def conj (d : SquareIntegrableLanglandsDatum.{uV,uF} T n) :
    SquareIntegrableLanglandsDatum.{uV,uF} T n where
  shape := d.shape
  blocks i := letI := T.topology; (d.blocks i).conj
  irreducible i := letI := T.topology; SmoothRep.isIrreducible_conj (d.irreducible i)
  essentiallySquareIntegrable i := letI := T.topology
    isEssentiallySquareIntegrable_conjugate (d.essentiallySquareIntegrable i)
  unitaryExponent i := letI := T.topology; conjugateUnitaryExponent (d.unitaryExponent i)
  antitone := d.antitone

/-- The conjugate induced module surjects onto the conjugate quotient. -/
theorem IsLanglandsQuotient.conj {d : SquareIntegrableLanglandsDatum.{uV,uF} T n}
    {π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : d.IsLanglandsQuotient π) : letI := T.topology; d.conj.IsLanglandsQuotient π.conj := by
  let := T.topology
  obtain ⟨N, hN⟩ := T.exists_productConjEquiv d.shape d.blocks d.conj.blocks
    (fun i => (d.blocks i).conjEquiv) (fun i => (d.blocks i).conjEquiv_action)
  exact Classification.IsIrreducibleQuotient.of_conjEquiv N hN π.conjEquiv π.conjEquiv_action h

end SquareIntegrableLanglandsDatum

end PadicField.TopologicalData

end Langlands
