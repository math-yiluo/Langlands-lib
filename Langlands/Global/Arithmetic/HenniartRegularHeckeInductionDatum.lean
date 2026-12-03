import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionExact
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-! # Regular Hecke induction realizing a local Weil class, with its spaced Harris datum

The theorems `exists_regularHeckeInduction_realizeExactTC` and
`exists_regularHeckeInduction_realizeExactTC_at` over a base of even real degree, with the
spaced forms of the character realization and of Proposition 4.8 as inputs, and with the
reciprocity family, the two local characters and the spaced exact-stabilizer datum of
Harris's Proposition 4.8 that produce the Hecke character also returned. -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open NumberField Langlands.Weil.Local Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.LocalFactor.CommonClosure Langlands.VirtualRepresentation Langlands.Automorphic
open GeneralPosition
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

private theorem exists_regularHeckeInduction_datum_with_character_property
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hccre : LocalClassField.CommonClosureReciprocityExistence.{uK})
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀] [CompactSpace (AdeleQuotient F₀)]
    (F' : Extension K) {E' Lg : Type} [Field E'] [Field Lg] [NumberField E'] [NumberField Lg]
    [IsCMField E'] [IsCMField Lg] [Algebra F₀ E'] [Algebra F₀ Lg] [Algebra E' Lg]
    (K₀ : IntermediateField ℚ F₀) (P Ps : Harris.PlaceDatum K F' F₀ E' Lg)
    (φ : FiniteCompletion E' P.v' ≃+* F'.field) (φs : FiniteCompletion E' Ps.v' ≃+* F'.field)
    (θ : (Lg ≃ₐ[F₀] Lg) ≃*
      ((galoisClosure K F').field ≃ₐ[K.Carrier] (galoisClosure K F').field))
    (hconf : Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ)
    (extra : ReciprocityFamily K → FieldCharacter K F' → Prop)
    (hRealize : ∀ (e : ReciprocityFamily K), NormalizedReciprocity K e →
      ∀ χ₀ : FieldCharacter K F',
        ∃ (χ χs : FieldCharacter K F') (ξ : HeckeCharacter E'),
          Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ ∧
          Harris.IsRelativelySpaced F₀ ξ ∧ extra e χs ∧
          ∀ u : F'.fieldˣ, (fieldData K F').discreteValuation (u : F'.field) = 1 →
            χ u = χ₀ u)
    (hEven : Harris.HasEvenRealDegree F₀)
    (h : residuePrime P.v = p)
    (f : letI := (padicFieldAt P.v h).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt P.v h).Carrier)
    (hf : letI := (padicFieldAt P.v h).algebra
      ∀ x : FiniteCompletion F₀ P.v, f.symm x = P.iso x)
    (L : Extension (padicField P.v))
    (hL : ∀ y : localWeilGroup K,
      completionWeilTransport P.v h K f y ∈ weilSubgroup (padicField P.v) L ↔
        y ∈ weilSubgroup K F')
    (η : weilSubgroup (padicField P.v) L →ₜ* ℂˣ) (hη : ∀ a, ‖(η a : ℂ)‖ = 1) :
    ∃ (e : ReciprocityFamily K) (χ χs : FieldCharacter K F') (ξ : HeckeCharacter E') (r : ℕ)
      (π : CuspidalOperatorRealization.IsoClass F₀ r)
      (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField P.v P.v')) (z : ℂˣ),
      NormalizedReciprocity K e ∧
      Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ ∧
      extra e χs ∧
      Harris.IsRelativelyRegular F₀ ξ ∧ Harris.IsConjugateInverse ξ ∧
      π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ ∧
      LocalClassField.GeometricWeilReciprocityRelation (towerPadicField P.v P.v')
        (towerPadicField P.v P.v').canonicalTopologicalData eu ∧ ‖(z : ℂ)‖ = 1 ∧
      haveI := weilSubgroup_finiteIndex (padicField P.v) L
      ExactGrothendieckGroup.continuousTwist (localUnramifiedCharacter (padicField P.v) z)
        (ExactGrothendieckGroup.continuousInduceAlong (completionWeilMap P.v P.v')
          (extensionWeilMap_isOpenEmbedding _ _ _)
          (ExactGrothendieckGroup.characterClass.{0, uW}
            (LocalFactor.RankOne.weilCharacter (towerPadicField P.v P.v') eu
              (quasicharacterAt P.v' (residuePrime_eq P.v P.v') (ξ.finiteComponent P.v'))))) =
        ExactGrothendieckGroup.continuousInduce (weilSubgroup (padicField P.v) L)
          (weilSubgroup_open _ L) (ExactGrothendieckGroup.characterClass.{0, uW} η) := by
  have hconf' := hconf
  obtain ⟨hST, -, -, -, -, -, -, -, -, hplaces, -, -, hφsc, -, -, hφP, hφT, -, -⟩ := hconf'
  have : IsScalarTower F₀ E' Lg := hST
  have : Subsingleton (AdelicFunctoriality.FinitePlacesAbove E' P.v) :=
    Harris.finitePlacesAbove_subsingleton (L := Lg) P.v
      (hplaces P.v (List.mem_cons_self ..)).2
  -- The image of `W_{E'_{P.v'}}` is conjugate to `W_L`.
  have hφ' : letI := (padicFieldAt P.v h).algebra
      ∀ x : P.v.adicCompletion F₀,
        φ (algebraMap (P.v.adicCompletion F₀) (P.v'.adicCompletion E') x) =
          algebraMap K.Carrier F'.field (f.symm x) := by
    intro x
    rw [hf x]
    exact hφP x
  obtain ⟨g, hg⟩ := exists_conj_completionWeilMap_range P.v P.v' h K f F' φ hφ' L hL
  have := weilSubgroup_finiteIndex (padicField P.v) L
  have hY := ExactGrothendieckGroup.continuousInduce_characterClass_eq_along_conj.{0, 0, uW}
    (completionWeilMap P.v P.v') (extensionWeilMap_isOpenEmbedding _ _ _)
    (weilSubgroup (padicField P.v) L) (weilSubgroup_open _ L) g hg η
  set η' := η.comp (ExactGrothendieckGroup.conjCodRestrict (completionWeilMap P.v P.v')
    (weilSubgroup (padicField P.v) L) g hg) with hη'def
  have hη' : ∀ w, ‖(η' w : ℂ)‖ = 1 := fun w => hη _
  -- The character `χ₀` of `F'ˣ` transported from the field character of `η'`.
  obtain ⟨eu, heu, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness _
    (towerPadicField P.v P.v') (towerPadicField P.v P.v').canonicalTopologicalData
  let θu := LocalFactor.RankOne.fieldCharacter (towerPadicField P.v P.v') eu η'
  let θc : (P.v'.adicCompletion E')ˣ →ₜ* ℂˣ :=
    LocalFactor.PadicAbelian.quasicharacterCongr
      (padicFieldAt_topology_eq P.v' (residuePrime_eq P.v P.v')).symm θu
  let χ₀ : FieldCharacter K F' :=
    letI := (fieldData K F').topology
    θc.comp ⟨Units.map φ.symm.toRingHom.toMonoidHom,
      Units.continuous_iff.mpr ⟨hφsc.comp Units.continuous_val,
        hφsc.comp Units.continuous_coe_inv⟩⟩
  obtain ⟨e, he⟩ := hccre p K K.canonicalTopologicalData
  obtain ⟨χ, χs, ξ, hdatum, hspaced, hextra, hunits⟩ :=
    hRealize e he χ₀
  have hsdatum : Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ :=
    ⟨hdatum, hEven, hspaced⟩
  obtain ⟨r, π, hπ, -, -, -⟩ := hHarris K F' F₀ E' Lg e χ χs K₀ P Ps ξ he hsdatum
  have hdatum' := hdatum
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, hconj, hcomp, -⟩ := hdatum'
  -- The component of `ξ` at `P.v'` agrees with the field character of `η'` on units.
  have hξu : ξ.IsUnitary := HeckeConjugateInverse.isUnitary_of_isConjugateInverse ξ hconj
  have hψ : ∀ a, ‖(ξ.finiteComponent P.v' a : ℂ)‖ = 1 := fun a => hξu _
  have hunr : ∀ a : (P.v'.adicCompletion E')ˣ, Valued.v (a : P.v'.adicCompletion E') = 1 →
      ξ.finiteComponent P.v' a =
        LocalFactor.RankOne.fieldCharacter (towerPadicField P.v P.v') eu η' a := by
    intro a ha
    rw [hcomp a (Units.map φ.toRingHom.toMonoidHom a) (hφT a),
      hunits (Units.map φ.toRingHom.toMonoidHom a)
        (discreteValuation_eq_one_of_valued_eq_one F' P.v' φ hφsc ha)]
    change θu (Units.map φ.symm.toRingHom.toMonoidHom
      (Units.map φ.toRingHom.toMonoidHom a)) = θu a
    congr 1
    ext
    simp
  obtain ⟨z, hz, hwc⟩ := exists_weilCharacter_eq_mul_unramified P.v P.v' eu heu η' hη'
    (ξ.finiteComponent P.v') hψ hunr
  refine ⟨e, χ, χs, ξ, r, π, eu, z⁻¹, he, hsdatum, hextra, hreg, hconj, hπ, heu, by simpa using hz, ?_⟩
  have hlu : (localUnramifiedCharacter (padicField P.v) z⁻¹).comp
      (completionWeilMap P.v P.v') *
        (η' * (localUnramifiedCharacter (padicField P.v) z).comp (completionWeilMap P.v P.v')) =
      η' := by
    ext w
    change ((z⁻¹ ^ (localDegree (padicField P.v) (completionWeilMap P.v P.v' w)).toAdd *
      (η' w * z ^ (localDegree (padicField P.v) (completionWeilMap P.v P.v' w)).toAdd) :
        ℂˣ) : ℂ) = (η' w : ℂ)
    rw [inv_zpow, ← mul_assoc, mul_comm _ (η' w), mul_assoc, inv_mul_cancel, mul_one]
  rw [hwc, ExactGrothendieckGroup.continuousTwist_continuousInduceAlong,
    ExactGrothendieckGroup.continuousTwist_characterClass, hlu, hY]

/-- Over a base of even real degree, the Hecke character with its spaced exact-stabilizer
Harris datum and its weak cuspidal automorphic induction realizing one prescribed Weil
induction, with the local correction recorded separately. -/
theorem exists_regularHeckeInduction_datum
    (hRealize : HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uK, 0, 0, 0})
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hccre : LocalClassField.CommonClosureReciprocityExistence.{uK})
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀] [CompactSpace (AdeleQuotient F₀)]
    (F' : Extension K) {E' Lg : Type} [Field E'] [Field Lg] [NumberField E'] [NumberField Lg]
    [IsCMField E'] [IsCMField Lg] [Algebra F₀ E'] [Algebra F₀ Lg] [Algebra E' Lg]
    (K₀ : IntermediateField ℚ F₀) (P Ps : Harris.PlaceDatum K F' F₀ E' Lg)
    (φ : FiniteCompletion E' P.v' ≃+* F'.field) (φs : FiniteCompletion E' Ps.v' ≃+* F'.field)
    (θ : (Lg ≃ₐ[F₀] Lg) ≃*
      ((galoisClosure K F').field ≃ₐ[K.Carrier] (galoisClosure K F').field))
    (hconf : Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ)
    (hEven : Harris.HasEvenRealDegree F₀)
    (h : residuePrime P.v = p)
    (f : letI := (padicFieldAt P.v h).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt P.v h).Carrier)
    (hf : letI := (padicFieldAt P.v h).algebra
      ∀ x : FiniteCompletion F₀ P.v, f.symm x = P.iso x)
    (L : Extension (padicField P.v))
    (hL : ∀ y : localWeilGroup K,
      completionWeilTransport P.v h K f y ∈ weilSubgroup (padicField P.v) L ↔
        y ∈ weilSubgroup K F')
    (η : weilSubgroup (padicField P.v) L →ₜ* ℂˣ) (hη : ∀ a, ‖(η a : ℂ)‖ = 1) :
    ∃ (e : ReciprocityFamily K) (χ χs : FieldCharacter K F') (ξ : HeckeCharacter E') (r : ℕ)
      (π : CuspidalOperatorRealization.IsoClass F₀ r)
      (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField P.v P.v')) (z : ℂˣ),
      NormalizedReciprocity K e ∧
      Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ ∧
      Harris.IsRelativelyRegular F₀ ξ ∧ Harris.IsConjugateInverse ξ ∧
      π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ ∧
      LocalClassField.GeometricWeilReciprocityRelation (towerPadicField P.v P.v')
        (towerPadicField P.v P.v').canonicalTopologicalData eu ∧ ‖(z : ℂ)‖ = 1 ∧
      haveI := weilSubgroup_finiteIndex (padicField P.v) L
      ExactGrothendieckGroup.continuousTwist (localUnramifiedCharacter (padicField P.v) z)
        (ExactGrothendieckGroup.continuousInduceAlong (completionWeilMap P.v P.v')
          (extensionWeilMap_isOpenEmbedding _ _ _)
          (ExactGrothendieckGroup.characterClass.{0, uW}
            (LocalFactor.RankOne.weilCharacter (towerPadicField P.v P.v') eu
              (quasicharacterAt P.v' (residuePrime_eq P.v P.v') (ξ.finiteComponent P.v'))))) =
        ExactGrothendieckGroup.continuousInduce (weilSubgroup (padicField P.v) L)
          (weilSubgroup_open _ L) (ExactGrothendieckGroup.characterClass.{0, uW} η) := by
  have hRealize' (e : ReciprocityFamily K) (he : NormalizedReciprocity K e) :
      ∀ χ₀ : FieldCharacter K F',
        ∃ (χ χs : FieldCharacter K F') (ξ : HeckeCharacter E'),
          Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ ∧
          Harris.IsRelativelySpaced F₀ ξ ∧ True ∧
          ∀ u : F'.fieldˣ, (fieldData K F').discreteValuation (u : F'.field) = 1 →
            χ u = χ₀ u := by
    intro χ₀
    obtain ⟨χ, χs, ξ, hdatum, hspace, hχ⟩ := hRealize K F' F₀ E' Lg K₀ P Ps φ φs θ hconf e he χ₀
    exact ⟨χ, χs, ξ, hdatum, hspace, trivial, hχ⟩
  obtain ⟨e, χ, χs, ξ, r, π, eu, z, he, hdatum, -, hreg, hconj, hπ, heu, hz, heq⟩ :=
    exists_regularHeckeInduction_datum_with_character_property.{uK, uW, uP}
      hHarris hccre K F' K₀ P Ps φ φs θ hconf (fun _ _ => True) hRealize' hEven h f hf L hL η hη
  exact ⟨e, χ, χs, ξ, r, π, eu, z, he, hdatum, hreg, hconj, hπ, heu, hz, heq⟩

/-- The distinguished-place induction with a supplied property of the auxiliary
character retained from the realization of the Harris datum. -/
theorem exists_regularHeckeInduction_datum_at_with_character_property
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hccre : LocalClassField.CommonClosureReciprocityExistence.{uK})
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F : Type} [Field F] [NumberField F] [IsCMField F] [CompactSpace (AdeleQuotient F)]
    (v : FinitePlace F) (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hι : letI := K.canonicalTopology; Continuous ι)
    (hιs : letI := K.canonicalTopology; Continuous ι.symm) (h : residuePrime v = p)
    (B : Extension K) {D Lg : Type} [Field D] [Field Lg] [NumberField D] [NumberField Lg]
    [IsCMField D] [IsCMField Lg] [Algebra F D] [Algebra F Lg] [Algebra D Lg]
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K B F D Lg)
    (φ : FiniteCompletion D P.v' ≃+* B.field) (φs : FiniteCompletion D Ps.v' ≃+* B.field)
    (θ : (Lg ≃ₐ[F] Lg) ≃*
      ((galoisClosure K B).field ≃ₐ[K.Carrier] (galoisClosure K B).field))
    (hconf : Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ)
    (extra : ReciprocityFamily K → FieldCharacter K B → Prop)
    (hRealize : ∀ (e : ReciprocityFamily K), NormalizedReciprocity K e →
      ∀ χ₀ : FieldCharacter K B,
        ∃ (χ χs : FieldCharacter K B) (ξ : HeckeCharacter D),
          Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ ∧
          Harris.IsRelativelySpaced F ξ ∧ extra e χs ∧
          ∀ u : B.fieldˣ, (fieldData K B).discreteValuation (u : B.field) = 1 →
            χ u = χ₀ u)
    (hEven : Harris.HasEvenRealDegree F) (hPv : P.v = v)
    (hPiso : ∀ x : F, P.iso (algebraMap F (FiniteCompletion F P.v) x) =
      ι (algebraMap F (FiniteCompletion F v) x))
    (A : Extension (padicField v))
    (hA : ∀ y : localWeilGroup K,
      completionWeilTransport v h K (completionAlgEquivOfContinuous v K h ι hιs) y ∈
          weilSubgroup (padicField v) A ↔ y ∈ weilSubgroup K B)
    (η : weilSubgroup (padicField v) A →ₜ* ℂˣ) (hη : ∀ a, ‖(η a : ℂ)‖ = 1) :
    ∃ (e : ReciprocityFamily K) (χ χs : FieldCharacter K B)
      (u : FinitePlace D) (_ : u.asIdeal.LiesOver v.asIdeal)
      (_ : Subsingleton (AdelicFunctoriality.FinitePlacesAbove D v))
      (ξ : HeckeCharacter D) (r : ℕ) (π : CuspidalOperatorRealization.IsoClass F r)
      (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u)) (z : ℂˣ),
      NormalizedReciprocity K e ∧
      Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ ∧
      extra e χs ∧
      Harris.IsRelativelyRegular F ξ ∧ Harris.IsConjugateInverse ξ ∧
      π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ ∧
      LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
        (towerPadicField v u).canonicalTopologicalData eu ∧ ‖(z : ℂ)‖ = 1 ∧
      haveI := weilSubgroup_finiteIndex (padicField v) A
      ExactGrothendieckGroup.continuousTwist (localUnramifiedCharacter (padicField v) z)
        (ExactGrothendieckGroup.continuousInduceAlong (completionWeilMap v u)
          (extensionWeilMap_isOpenEmbedding _ _ _)
          (ExactGrothendieckGroup.characterClass.{0, uW}
            (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
              (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))) =
        ExactGrothendieckGroup.continuousInduce (weilSubgroup (padicField v) A)
          (weilSubgroup_open _ A) (ExactGrothendieckGroup.characterClass.{0, uW} η) := by
  subst hPv
  have hcont : letI := K.canonicalTopology; Continuous P.iso := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ, -⟩ := hconf
    exact (hQ P (List.mem_cons_self ..)).2.1
  have hext := completion_ringHom_ext P.v K ι.toRingHom P.iso.toRingHom hι hcont
    (fun x => (hPiso x).symm)
  have hf : letI := (padicFieldAt P.v h).algebra
      ∀ x : FiniteCompletion F P.v,
        (completionAlgEquivOfContinuous P.v K h ι hιs).symm x = P.iso x := by
    intro x
    rw [completionAlgEquivOfContinuous_symm_apply]
    exact congrArg (fun f : FiniteCompletion F P.v →+* K.Carrier => f x) hext
  have hconf' := hconf
  obtain ⟨hST, -, -, -, -, -, -, -, -, hplaces, -⟩ := hconf'
  have : IsScalarTower F D Lg := hST
  have hsub : Subsingleton (AdelicFunctoriality.FinitePlacesAbove D P.v) :=
    Harris.finitePlacesAbove_subsingleton (L := Lg) P.v
      (hplaces P.v (List.mem_cons_self ..)).2
  obtain ⟨e, χ, χs, ξ, r, π, eu, z, he, hdatum, hextra, hreg, hconj, hπ, heu, hz, heq⟩ :=
    exists_regularHeckeInduction_datum_with_character_property.{uK, uW, uP} hHarris hccre K B
      K₀ P Ps φ φs θ hconf extra hRealize hEven h _ hf A hA η hη
  exact ⟨e, χ, χs, P.v', P.liesOver_v', hsub, ξ, r, π, eu, z, he, hdatum, hextra, hreg, hconj, hπ, heu,
    hz, heq⟩

/-- The regular induction at the distinguished place of a common-base family over a base
of even real degree, with its spaced exact-stabilizer Harris datum, its unique inducing
place and the unramified correction. -/
theorem exists_regularHeckeInduction_datum_at
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hRealize : HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uK, 0, 0, 0})
    (hccre : LocalClassField.CommonClosureReciprocityExistence.{uK})
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F : Type} [Field F] [NumberField F] [IsCMField F] [CompactSpace (AdeleQuotient F)]
    (v : FinitePlace F) (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hι : letI := K.canonicalTopology; Continuous ι)
    (hιs : letI := K.canonicalTopology; Continuous ι.symm) (h : residuePrime v = p)
    (B : Extension K) {D Lg : Type} [Field D] [Field Lg] [NumberField D] [NumberField Lg]
    [IsCMField D] [IsCMField Lg] [Algebra F D] [Algebra F Lg] [Algebra D Lg]
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K B F D Lg)
    (φ : FiniteCompletion D P.v' ≃+* B.field) (φs : FiniteCompletion D Ps.v' ≃+* B.field)
    (θ : (Lg ≃ₐ[F] Lg) ≃*
      ((galoisClosure K B).field ≃ₐ[K.Carrier] (galoisClosure K B).field))
    (hconf : Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ)
    (hEven : Harris.HasEvenRealDegree F) (hPv : P.v = v)
    (hPiso : ∀ x : F, P.iso (algebraMap F (FiniteCompletion F P.v) x) =
      ι (algebraMap F (FiniteCompletion F v) x))
    (A : Extension (padicField v))
    (hA : ∀ y : localWeilGroup K,
      completionWeilTransport v h K (completionAlgEquivOfContinuous v K h ι hιs) y ∈
          weilSubgroup (padicField v) A ↔ y ∈ weilSubgroup K B)
    (η : weilSubgroup (padicField v) A →ₜ* ℂˣ) (hη : ∀ a, ‖(η a : ℂ)‖ = 1) :
    ∃ (e : ReciprocityFamily K) (χ χs : FieldCharacter K B)
      (u : FinitePlace D) (_ : u.asIdeal.LiesOver v.asIdeal)
      (_ : Subsingleton (AdelicFunctoriality.FinitePlacesAbove D v))
      (ξ : HeckeCharacter D) (r : ℕ) (π : CuspidalOperatorRealization.IsoClass F r)
      (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u)) (z : ℂˣ),
      NormalizedReciprocity K e ∧
      Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ ∧
      Harris.IsRelativelyRegular F ξ ∧ Harris.IsConjugateInverse ξ ∧
      π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ ∧
      LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
        (towerPadicField v u).canonicalTopologicalData eu ∧ ‖(z : ℂ)‖ = 1 ∧
      haveI := weilSubgroup_finiteIndex (padicField v) A
      ExactGrothendieckGroup.continuousTwist (localUnramifiedCharacter (padicField v) z)
        (ExactGrothendieckGroup.continuousInduceAlong (completionWeilMap v u)
          (extensionWeilMap_isOpenEmbedding _ _ _)
          (ExactGrothendieckGroup.characterClass.{0, uW}
            (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
              (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))) =
        ExactGrothendieckGroup.continuousInduce (weilSubgroup (padicField v) A)
          (weilSubgroup_open _ A) (ExactGrothendieckGroup.characterClass.{0, uW} η) := by
  have hRealize' (e : ReciprocityFamily K) (he : NormalizedReciprocity K e) :
      ∀ χ₀ : FieldCharacter K B,
        ∃ (χ χs : FieldCharacter K B) (ξ : HeckeCharacter D),
          Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ ∧
          Harris.IsRelativelySpaced F ξ ∧ True ∧
          ∀ u : B.fieldˣ, (fieldData K B).discreteValuation (u : B.field) = 1 →
            χ u = χ₀ u := by
    intro χ₀
    obtain ⟨χ, χs, ξ, hdatum, hspace, hχ⟩ := hRealize K B F D Lg K₀ P Ps φ φs θ hconf e he χ₀
    exact ⟨χ, χs, ξ, hdatum, hspace, trivial, hχ⟩
  obtain ⟨e, χ, χs, u, hu, hsub, ξ, r, π, eu, z, he, hdatum, -, hreg, hconj, hπ, heu, hz, heq⟩ :=
    exists_regularHeckeInduction_datum_at_with_character_property.{uK, uW, uP}
      hHarris hccre K v ι hι hιs h B K₀ P Ps φ φs θ hconf (fun _ _ => True) hRealize'
      hEven hPv hPiso A hA η hη
  exact ⟨e, χ, χs, u, hu, hsub, ξ, r, π, eu, z, he, hdatum, hreg, hconj, hπ, heu, hz, heq⟩

end Langlands.Global
