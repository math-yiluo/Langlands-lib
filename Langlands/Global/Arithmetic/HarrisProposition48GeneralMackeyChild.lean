import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyChild

/-!
# Exact-stabilizer Mackey children at an arbitrary proper intermediate field

For a Proposition 4.8 problem `Q` satisfying the one-place hypotheses with Harris's
condition (4.12), every intermediate field `K` of `L/E` with `[K : E] > 1` and every
automorphism `a` give an actual auxiliary Mackey child satisfying the same hypotheses,
of smaller induction degree. The Library's constructions
`MackeyChild.CompletedBase.exists_auxiliaryMackeyChild` and
`Proposition48Problem.exists_auxiliaryExactStabilizerMackeyChild` assume that `[K : E]` is
prime, and use it only for the inequality of induction degrees; here that inequality is
proved from `1 < [K : E]`.
-/

noncomputable section

universe uF uV

namespace Langlands.Global.Harris

namespace MackeyChild

open NumberField

variable {Q : Proposition48Problem.{uF}} {D : IntermediateField Q.E Q.L}
  {a : Q.L ≃ₐ[Q.E] Q.L}

/-- The induction degree of a Mackey child at a proper intermediate field is smaller than
that of the parent. -/
theorem degree_lt_of_one_lt (hp : 1 < Module.finrank Q.E D) :
    Module.finrank D (closure Q D a) < Q.inductionDegree := by
  have hle : Module.finrank D (closure Q D a) ≤ Module.finrank D Q.L :=
    IntermediateField.finrank_le_of_le_right (show closure Q D a ≤ ⊤ from le_top)
      |>.trans_eq IntermediateField.finrank_top'
  apply hle.trans_lt
  rw [Proposition48Problem.inductionDegree, ← Module.finrank_mul_finrank Q.E D Q.L]
  simpa only [one_mul] using
    (mul_lt_mul_of_pos_right hp (Module.finrank_pos (R := D) (M := Q.L)))

end MackeyChild

namespace MackeyChild.CompletedBase

open NumberField AdelicFunctoriality LocalFactor.CommonClosure GeneralPosition
open scoped NumberField

variable {Q : Proposition48Problem.{uF}} {D : IntermediateField Q.E Q.L}
  {T : Extension Q.F} (A : CompletedBase Q D T) (a : Q.L ≃ₐ[Q.E] Q.L)

/-- `exists_auxiliaryMackeyChild` for an intermediate field `D` with `[D : E] > 1`
instead of prime degree. -/
theorem exists_auxiliaryMackeyChild_of_one_lt [IsGalois Q.E Q.L]
    (hUnique : HasUniquePlaceAbove Q.L Q.Ps.v) (hDeg : 1 < Module.finrank Q.E D)
    {b : ℕ} (hParent : Q.IsAuxiliaryValidAtParity b)
    (e : ReciprocityFamily (T.asPadicField (p := Q.p)))
    (η : FieldCharacter (T.asPadicField (p := Q.p)) (A.localInducing a))
    (he : NormalizedReciprocity (T.asPadicField (p := Q.p)) e)
    (hGeneral : IsInGeneralPosition (T.asPadicField (p := Q.p)) (A.localInducing a)
      (weilCharacter (T.asPadicField (p := Q.p)) e (A.localInducing a) η))
    (hComponent : (A.place a hUnique).HasComponent (Q.mackeyCharacter D a) η) :
    ∃ R : Proposition48Problem.{uF}, Q.IsAuxiliaryMackeyChild D a R ∧
      R.IsAuxiliaryValidAtParity b ∧ Module.finrank R.E R.E' = Q.mackeyRank D a ∧
      R.inductionDegree < Q.inductionDegree := by
  obtain ⟨-, hSplit, -, hNormal, hp, -, -, -, -, hAlg, hReg, hConj, -⟩ := hParent
  let : IsNormalClosure Q.E Q.E' Q.L := hNormal
  let : IsCMField Q.L := CMRealization.isCMField_of_normalClosure Q.E Q.E' Q.L
  let : IsCMField D := CMRealization.isCMField_intermediateField D
  let : IsCMField (Q.mackeyField D a) :=
    CMRealization.isCMField_intermediateField (Q.mackeyField D a)
  let : IsCMField (inducingField Q D a) := this
  let : IsGalois D Q.L := IsGalois.tower_top_of_isGalois Q.E D Q.L
  let : IsCMField (closure Q D a) :=
    CMRealization.isCMField_intermediateField (closure Q D a)
  let R : Proposition48Problem.{uF} :=
    { p := Q.p
      F := T.asPadicField (p := Q.p)
      F' := A.localInducing a
      E := D
      E' := inducingField Q D a
      L := closure Q D a
      compact := compactSpace_adeleQuotient D
      e := e
      χ := η
      χs := η
      K₀ := quadraticField Q D
      P := A.place a hUnique
      Ps := A.place a hUnique
      ξ := Q.mackeyCharacter D a }
  refine ⟨R, ?_, ?_, rfl, degree_lt_of_one_lt hDeg⟩
  · refine ⟨RingEquiv.refl D, RingEquiv.refl (Q.mackeyField D a),
      (closure Q D a).val.toRingHom, rfl, fun _ => rfl, fun _ => rfl,
      quadraticField_range Q D, ?_, ?_, ?_⟩
    · change Q.mackeyCharacter D a = (Q.mackeyCharacter D a).comp
        (ContinuousMonoidHom.toContinuousMonoidHom (ideleClassEquiv (RingEquiv.refl _)))
      rw [ideleClassEquiv_refl]
      rfl
    all_goals
      change ((finitePlaceEquiv (RingEquiv.refl D)) (basePlace Q D)).asIdeal.LiesOver Q.Ps.v.asIdeal
      rw [finitePlaceEquiv_refl, Equiv.refl_apply]
      exact basePlace_liesOver Q D
  · obtain ⟨hAlg', hReg', hConj'⟩ := mackeyCharacter_inherits Q D a b hAlg hReg hConj
    exact ⟨he, quadraticField_split Q D hSplit, inferInstance, isNormalClosure,
      prime_mem_basePlace Q D hp, A.place_compatible a hUnique,
      uniqueAbove_basePlace Q D a hUnique, uniqueAbove_conjPlace Q D a hUnique,
      hGeneral, hAlg', hReg', hConj', hComponent⟩

end MackeyChild.CompletedBase

section Stabilizer

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open AdelicFunctoriality LocalClassField LocalClassField.FiniteArtinTransport
open scoped NumberField FiniteExtension

private theorem globalUnitComponent_comap {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (ξ : HeckeCharacter L) (v : FinitePlace K)
    (z : Kˣ) :
    globalUnitComponent (HeckeCharacter.comap e ξ) v z =
      globalUnitComponent ξ (finitePlaceEquiv e.symm v) (Units.map e.toMonoidHom z) := by
  let w := finitePlaceEquiv e.symm v
  have hv : finitePlaceEquiv e w = v := by
    change ((finitePlaceEquiv e.symm).trans (finitePlaceEquiv e)) v = v
    rw [← finitePlaceEquiv_trans, e.self_trans_symm, finitePlaceEquiv_refl, Equiv.refl_apply]
  calc
    _ = globalUnitComponent (HeckeCharacter.comap e ξ) (finitePlaceEquiv e w) z :=
      congrArg (fun q => globalUnitComponent (HeckeCharacter.comap e ξ) q z) hv.symm
    _ = _ := by
      change (HeckeCharacter.comap e ξ).finiteComponent (finitePlaceEquiv e w)
          (Units.map (algebraMap K ((finitePlaceEquiv e w).adicCompletion K)).toMonoidHom z) =
        ξ.finiteComponent w (Units.map (algebraMap L (w.adicCompletion L)).toMonoidHom
          (Units.map e.toMonoidHom z))
      rw [HeckeCharacter.comap_finiteComponent]
      exact congrArg (ξ.finiteComponent w) (Units.ext (finiteCompletionEquiv_coe e w (z : K)))

private theorem mackeyUnitComponent (Q R : Proposition48Problem.{uF})
    (D : IntermediateField Q.E Q.L) (a : Gal(Q.L/Q.E))
    (e : R.E ≃+* D) (e' : R.E' ≃+* Q.mackeyField D a)
    (he : ∀ x : R.E, (e' (algebraMap R.E R.E' x) : Q.L) = (e x : Q.L))
    (hξ : R.ξ = HeckeCharacter.comap e' (Q.mackeyCharacter D a))
    (hv : (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal)
    (hQ : HasUniquePlaceAbove Q.L Q.Ps.v) (z : R.E'ˣ) :
    let A := Q.conjugateField a
    let C := Q.mackeyField D a
    let k : Q.E' ≃+* A := (Q.conjugateEmbedding a).equivFieldRange.toRingEquiv
    letI : Algebra A C := (IntermediateField.inclusion
      (show A ≤ C from le_sup_right)).toAlgebra
    globalUnitComponent R.ξ R.Ps.v' z = globalUnitComponent Q.ξ Q.Ps.v'
      (Units.map k.symm.toMonoidHom (normUnits A C (Units.map e'.toMonoidHom z))) := by
  intro A C k
  let vD := finitePlaceEquiv e.symm R.Ps.v
  let vC : FinitePlace C := finitePlaceEquiv e'.symm R.Ps.v'
  let vA : FinitePlace A := finitePlaceEquiv k.symm Q.Ps.v'
  let : Algebra D C := (IntermediateField.inclusion (show D ≤ C from le_sup_left)).toAlgebra
  let : Algebra A C := (IntermediateField.inclusion (show A ≤ C from le_sup_right)).toAlgebra
  let : IsScalarTower Q.E D C := .of_algebraMap_eq' rfl
  let : IsScalarTower Q.E A C := .of_algebraMap_eq' rfl
  let : vD.asIdeal.LiesOver Q.Ps.v.asIdeal := hv
  have heinv (x : D) : e'.symm (algebraMap D C x) = algebraMap R.E R.E' (e.symm x) := by
    apply e'.injective
    rw [e'.apply_symm_apply]
    apply Subtype.ext
    change (x : Q.L) = (e' (algebraMap R.E R.E' (e.symm x)) : Q.L)
    simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  let : vC.asIdeal.LiesOver vD.asIdeal :=
    finitePlaceEquiv_liesOver e.symm e'.symm heinv R.Ps.v R.Ps.v'
  let : vC.asIdeal.LiesOver Q.Ps.v.asIdeal :=
    Ideal.LiesOver.trans vC.asIdeal vD.asIdeal Q.Ps.v.asIdeal
  let hA : vA.asIdeal.LiesOver Q.Ps.v.asIdeal := by
    change (finitePlaceEquiv k.symm Q.Ps.v').asIdeal.LiesOver Q.Ps.v.asIdeal
    have hOver := finitePlaceEquiv_liesOver (K := Q.E) (L := A) (RingEquiv.refl Q.E)
      k.symm (Q.conjugateEmbedding a).equivFieldRange.symm.commutes Q.Ps.v Q.Ps.v'
    rw [finitePlaceEquiv_refl, Equiv.refl_apply] at hOver
    exact hOver
  let w := vC.under (𝓞 A)
  let hCw : vC.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hw : w.asIdeal.LiesOver Q.Ps.v.asIdeal :=
    Ideal.LiesOver.tower_bot vC.asIdeal w.asIdeal Q.Ps.v.asIdeal
  let : Subsingleton (FinitePlacesAbove A Q.Ps.v) := finitePlacesAbove_subsingleton Q.Ps.v hQ
  have hwA : w = vA := congrArg Subtype.val
    (Subsingleton.elim (⟨w, hw⟩ : FinitePlacesAbove A Q.Ps.v) ⟨vA, hA⟩)
  let hCA : vC.asIdeal.LiesOver vA.asIdeal := hwA ▸ hCw
  have hCunique : HasUniquePlaceAbove C vA := by
    let : Subsingleton (FinitePlacesAbove C Q.Ps.v) := finitePlacesAbove_subsingleton Q.Ps.v hQ
    intro q q' hq hq'
    let := hq
    let := hq'
    have hqE := Ideal.LiesOver.trans q.asIdeal vA.asIdeal Q.Ps.v.asIdeal
    have hq'E := Ideal.LiesOver.trans q'.asIdeal vA.asIdeal Q.Ps.v.asIdeal
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨q, hqE⟩ : FinitePlacesAbove C Q.Ps.v) ⟨q', hq'E⟩)
  let zC : Cˣ := Units.map e'.toMonoidHom z
  have hnorm : globalUnitComponent (Q.mackeyCharacter D a) vC zC =
      globalUnitComponent (Q.conjugateCharacter a) vA (normUnits A C zC) := by
    have h := HeckeCharacter.normComp_finiteComponent (K := A) (L := C) (Q.conjugateCharacter a) vA
      ⟨vC, hCA⟩ (Units.map (algebraMap C (vC.adicCompletion C)).toMonoidHom zC)
    exact h.trans (congrArg ((Q.conjugateCharacter a).finiteComponent vA)
      (localUnitNorm_globalUnits (K := A) (L := C) vA vC hCunique zC))
  rw [hξ]
  exact (globalUnitComponent_comap e' _ R.Ps.v' z).trans
    (hnorm.trans (globalUnitComponent_comap k.symm Q.ξ vA (normUnits A C zC) |>.trans (by
      have hvA : finitePlaceEquiv k vA = Q.Ps.v' := by
        change ((finitePlaceEquiv k.symm).trans (finitePlaceEquiv k)) Q.Ps.v' = Q.Ps.v'
        rw [← finitePlaceEquiv_trans, k.self_trans_symm, finitePlaceEquiv_refl, Equiv.refl_apply]
      simp only [RingEquiv.symm_symm, hvA, zC])))

private theorem normUnits_tower (K M L : Type*) [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional K L] [FiniteDimensional M L] (z : Lˣ) :
    normUnits K M (normUnits M L z) = normUnits K L z :=
  Units.ext (Algebra.norm_norm (R := K) (S := M) (a := (z : L)))

private theorem mackeyGlobalStabilizer (Q R : Proposition48Problem.{uF})
    [Normal Q.E Q.L] (D : IntermediateField Q.E Q.L) (a : Gal(Q.L/Q.E))
    (e : R.E ≃+* D) (e' : R.E' ≃+* Q.mackeyField D a) (j : R.L →+* Q.L)
    (he : ∀ x : R.E, (e' (algebraMap R.E R.E' x) : Q.L) = (e x : Q.L))
    (hj : ∀ x : R.E', j (algebraMap R.E' R.L x) = (e' x : Q.L))
    (hξ : R.ξ = HeckeCharacter.comap e' (Q.mackeyCharacter D a))
    (hv : (finitePlaceEquiv e.symm R.Ps.v).asIdeal.LiesOver Q.Ps.v.asIdeal)
    (hQ : HasUniquePlaceAbove Q.L Q.Ps.v)
    (hParent : ∀ τ : Gal(Q.L/Q.E),
      (∀ z : Q.Lˣ, globalUnitComponent Q.ξ Q.Ps.v'
          (normUnits Q.E' Q.L (Units.map τ.toRingEquiv.toMonoidHom z)) =
        globalUnitComponent Q.ξ Q.Ps.v' (normUnits Q.E' Q.L z)) →
      ∀ x : Q.E', τ (algebraMap Q.E' Q.L x) = algebraMap Q.E' Q.L x)
    (σ : Gal(R.L/R.E)) :
    (∀ z : R.Lˣ, globalUnitComponent R.ξ R.Ps.v'
        (normUnits R.E' R.L (Units.map σ.toRingEquiv.toMonoidHom z)) =
      globalUnitComponent R.ξ R.Ps.v' (normUnits R.E' R.L z)) ↔
    ∀ x : R.E', σ (algebraMap R.E' R.L x) = algebraMap R.E' R.L x := by
  constructor
  swap
  · intro hfix z
    let σ' : Gal(R.L/R.E') := { σ.toRingEquiv with commutes' := hfix }
    exact congrArg (globalUnitComponent R.ξ R.Ps.v')
      (Units.ext (Algebra.norm_eq_of_algEquiv σ' (z : R.L)))
  intro hσ
  let A := Q.conjugateField a
  let C := Q.mackeyField D a
  let k := (Q.conjugateEmbedding a).equivFieldRange.toRingEquiv
  let : Algebra A C := (IntermediateField.inclusion (show A ≤ C from le_sup_right)).toAlgebra
  let : IsScalarTower A C Q.L := .of_algebraMap_eq' rfl
  let : Algebra Q.E R.E := (e.symm.toRingHom.comp (algebraMap Q.E D)).toAlgebra
  let : Algebra R.L Q.L := j.toAlgebra
  let : Algebra R.E Q.L := (j.comp (algebraMap R.E R.L)).toAlgebra
  let : Algebra R.E' Q.L := (j.comp (algebraMap R.E' R.L)).toAlgebra
  let : IsScalarTower R.E R.L Q.L := .of_algebraMap_eq' rfl
  let : IsScalarTower R.E' R.L Q.L := .of_algebraMap_eq' rfl
  have hE (x : R.E) : algebraMap R.E Q.L x = (e x : Q.L) := by
    change j (algebraMap R.E R.L x) = _
    rw [IsScalarTower.algebraMap_apply R.E R.E' R.L, hj, he]
  let : IsScalarTower Q.E R.E Q.L := .of_algebraMap_eq fun x => by
    rw [hE]
    change algebraMap Q.E Q.L x = ((e (e.symm (algebraMap Q.E D x)) : D) : Q.L)
    rw [e.apply_symm_apply]
    rfl
  let : Normal R.E Q.L := Normal.tower_top_of_normal Q.E R.E Q.L
  let τ := σ.liftNormal Q.L
  let τE := τ.restrictScalars Q.E
  have hτ (x : R.L) : τE (j x) = j (σ x) := σ.liftNormal_commutes Q.L x
  have hNormLift (z : Q.Lˣ) :
      normUnits R.L Q.L (Units.map τE.toRingEquiv.toMonoidHom z) =
        Units.map σ.toRingEquiv.toMonoidHom (normUnits R.L Q.L z) :=
    normUnits_map σ.toRingEquiv τE.toRingEquiv (RingHom.ext fun x => (hτ x).symm) z
  let parent (z : Q.Lˣ) := globalUnitComponent Q.ξ Q.Ps.v' (normUnits Q.E' Q.L z)
  let child (z : R.Lˣ) := globalUnitComponent R.ξ R.Ps.v' (normUnits R.E' R.L z)
  have hChar (z : Q.Lˣ) : child (normUnits R.L Q.L z) =
      parent (Units.map a.symm.toRingEquiv.toMonoidHom z) := by
    have heNorm : Units.map e'.toMonoidHom (normUnits R.E' Q.L z) = normUnits C Q.L z :=
      (normUnits_map e' (RingEquiv.refl Q.L) (RingHom.ext fun x => (hj x).symm) z).symm
    have haNorm : Units.map k.symm.toMonoidHom (normUnits A Q.L z) =
        normUnits Q.E' Q.L (Units.map a.symm.toRingEquiv.toMonoidHom z) :=
      (normUnits_map k.symm a.symm.toRingEquiv (RingHom.ext fun x => by
        change algebraMap Q.E' Q.L (k.symm x) = a.symm (x : Q.L)
        apply a.injective
        rw [a.apply_symm_apply]
        exact congrArg (fun x : A => (x : Q.L)) (k.apply_symm_apply x)) z).symm
    change globalUnitComponent R.ξ R.Ps.v' (normUnits R.E' R.L (normUnits R.L Q.L z)) =
      globalUnitComponent Q.ξ Q.Ps.v' (normUnits Q.E' Q.L (Units.map a.symm.toRingEquiv.toMonoidHom z))
    rw [normUnits_tower]
    exact (mackeyUnitComponent Q R D a e e' he hξ hv hQ (normUnits R.E' Q.L z)).trans (by
      rw [heNorm, normUnits_tower]
      exact congrArg (globalUnitComponent Q.ξ Q.Ps.v') haNorm)
  have hLift (z : Q.Lˣ) : parent (Units.map a.symm.toRingEquiv.toMonoidHom
      (Units.map τE.toRingEquiv.toMonoidHom z)) = parent (Units.map a.symm.toRingEquiv.toMonoidHom z) := by
    rw [← hChar, ← hChar, hNormLift]
    exact hσ _
  let γ := (a.trans τE).trans a.symm
  have hγ (z : Q.Lˣ) : parent (Units.map γ.toRingEquiv.toMonoidHom z) = parent z := by
    refine (hLift (Units.map a.toRingEquiv.toMonoidHom z)).trans (congrArg parent ?_)
    exact Units.ext (a.symm_apply_apply (z : Q.L))
  have hfix := hParent γ hγ
  have hA : τE ∈ A.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    change τE (a (algebraMap Q.E' Q.L x)) = a (algebraMap Q.E' Q.L x)
    have hx := congrArg a (hfix x)
    change a (a.symm (τE (a (algebraMap Q.E' Q.L x)))) = a (algebraMap Q.E' Q.L x) at hx
    simpa only [a.apply_symm_apply] using hx
  have hD : τE ∈ D.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hx := τ.commutes (e.symm ⟨y, hy⟩)
    rw [hE, e.apply_symm_apply] at hx
    exact hx
  have hC : τE ∈ C.fixingSubgroup := by
    change τE ∈ (D ⊔ A).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
    exact ⟨hD, hA⟩
  intro x
  apply j.injective
  rw [← hτ, hj]
  rw [IntermediateField.mem_fixingSubgroup_iff] at hC
  exact hC _ (e' x).property

end Stabilizer

section Lift

open NumberField AdelicFunctoriality LocalClassField LocalFactor.CommonClosure
open GeneralPosition Weil.Local Langlands.ClassFieldTheory.Global
open scoped FiniteExtension Pointwise

namespace Proposition48Problem

set_option maxHeartbeats 600000 in
private theorem exists_compatibleWeilLift (Q : Proposition48Problem.{uF})
    [IsGalois Q.E Q.L] (hP : Q.Ps.IsCompatible) (hUnique : HasUniquePlaceAbove Q.L Q.Ps.v)
    (a : Q.L ≃ₐ[Q.E] Q.L) :
    ∃ (σ : FiniteCompletion Q.L Q.Ps.vTilde ≃+* FiniteCompletion Q.L Q.Ps.vTilde)
      (g : localWeilGroup Q.F),
      Continuous σ ∧
      (∀ y : Q.L, σ (algebraMap Q.L (FiniteCompletion Q.L Q.Ps.vTilde) y) =
        algebraMap Q.L (FiniteCompletion Q.L Q.Ps.vTilde) (a.symm y)) ∧
      ∀ y, (Q.Ps.isoTilde (σ y) : AlgebraicClosure Q.F.Carrier) =
        (localProjection Q.F g).symm (Q.Ps.isoTilde y) := by
  let e := MackeyCompletion.autEquiv Q.Ps.v Q.Ps.vTilde hUnique
  let σ := e.symm a.symm
  let M := galoisClosure Q.F Q.F'
  let : CharZero Q.F.Carrier := Algebra.charZero_of_charZero (Padic Q.p) Q.F.Carrier
  let : IsGalois Q.F.Carrier M.field := by
    change IsGalois Q.F.Carrier
      (IntermediateField.normalClosure Q.F.Carrier Q.F'.field (AlgebraicClosure Q.F.Carrier))
    infer_instance
  let s : Gal(M.field/Q.F.Carrier) :=
    { (Q.Ps.isoTilde.symm.trans σ.toRingEquiv).trans Q.Ps.isoTilde with
      commutes' := fun x => by
        obtain ⟨y, rfl⟩ := Q.Ps.iso.surjective x
        rw [← hP.1 y]
        change Q.Ps.isoTilde (σ (Q.Ps.isoTilde.symm (Q.Ps.isoTilde
          (algebraMap (FiniteCompletion Q.E Q.Ps.v) (FiniteCompletion Q.L Q.Ps.vTilde) y)))) = _
        rw [Q.Ps.isoTilde.symm_apply_apply, σ.commutes]
        rfl }
  have hSurj : Function.Surjective (fun w : localWeilGroup Q.F =>
      (localProjection Q.F w).restrictNormal M.field) :=
    denseRange_discrete.mp <|
      (AlgEquiv.restrictNormalHom_surjective (K₁ := M.field)
        (AlgebraicClosure Q.F.Carrier)).denseRange.comp (localProjection_denseRange Q.F)
        (InfiniteGalois.restrictNormalHom_continuous M.field)
  obtain ⟨w, hw⟩ := hSurj s
  refine ⟨σ.toRingEquiv, w⁻¹, continuous_localAut Q.Ps.v Q.Ps.vTilde σ, ?_, ?_⟩
  · intro y
    have h := (MackeyCompletion.autEquiv_apply Q.Ps.v Q.Ps.vTilde hUnique σ y).symm
    change σ (algebraMap Q.L (FiniteCompletion Q.L Q.Ps.vTilde) y) =
      algebraMap Q.L (FiniteCompletion Q.L Q.Ps.vTilde) (e (e.symm a.symm) y) at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  · intro y
    have h := AlgEquiv.restrictNormal_commutes (localProjection Q.F w) M.field (Q.Ps.isoTilde y)
    change (localProjection Q.F w).restrictNormal M.field = s at hw
    rw [hw] at h
    calc
      _ = (s (Q.Ps.isoTilde y) : AlgebraicClosure Q.F.Carrier) := by
        change (Q.Ps.isoTilde (σ y) : AlgebraicClosure Q.F.Carrier) =
          Q.Ps.isoTilde (σ (Q.Ps.isoTilde.symm (Q.Ps.isoTilde y)))
        rw [Q.Ps.isoTilde.symm_apply_apply]
      _ = (show Gal(AlgebraicClosure Q.F.Carrier/Q.F.Carrier) from
        localProjection Q.F w) (Q.Ps.isoTilde y) := h
      _ = _ := by rw [map_inv]; rfl

set_option maxHeartbeats 1600000 in
/-- For a problem satisfying the one-place exact-stabilizer hypotheses, every
intermediate field `D` with `[D : E] > 1` and every `E`-automorphism `a` of `L` give an
auxiliary Mackey child satisfying the same hypotheses at the same parity, of smaller
induction degree. -/
theorem exists_auxiliaryExactStabilizerMackeyChild_of_one_lt (Q : Proposition48Problem.{uF})
    (D : IntermediateField Q.E Q.L) (a : Q.L ≃ₐ[Q.E] Q.L)
    (hDeg : 1 < Module.finrank Q.E D) {b : ℕ}
    (hQ : Q.IsAuxiliaryExactStabilizerValidAtParity b) :
    ∃ R : Proposition48Problem.{uF}, Q.IsAuxiliaryMackeyChild D a R ∧
      R.IsAuxiliaryExactStabilizerValidAtParity b ∧
      Module.finrank R.E R.E' = Q.mackeyRank D a ∧
      R.inductionDegree < Q.inductionDegree := by
  have hQ' := hQ
  obtain ⟨he, -, hTower, hNormal, -, hP, hUnique, -, hExact, -, -, -, hχ⟩ := hQ'
  let : IsScalarTower Q.E Q.E' Q.L := hTower
  let : IsGalois Q.E Q.L := Q.isGalois_of_isNormalClosure hNormal
  let T := Q.completedStage hP D
  let A := MackeyChild.CompletedBase.of_tower Q D T (Q.stageField_le hP D)
    (Q.mem_completedStage hP D)
  obtain ⟨σ, g, hσ, hσa, hστ⟩ := Q.exists_compatibleWeilLift hP hUnique a
  let τ := localProjection Q.F g
  let TP := T.asPadicField (p := Q.p)
  let C := A.localInducing a
  let U : Extension Q.F := ⟨T.field ⊔ (Q.F'.conj τ).field, inferInstance⟩
  have hU : A.parentInducingField a = U.field :=
    A.parentInducingField_eq a hUnique hP τ σ hσ hσa hστ
  let f := A.parentInducingEquivTo a U hU
  have hf (x : C.field) : (f x : AlgebraicClosure Q.F.Carrier) =
      intermediateClosureEquiv Q.F T (x : AlgebraicClosure T.field) :=
    A.parentInducingEquiv_apply a x
  have hle : (Q.F'.conj τ).field ≤ U.field := le_sup_right
  let η := mackeyFieldCharacter Q.F T U C f hf Q.F' g hle Q.χs
  have hη := mackeyFieldCharacter_apply Q.F T U C f hf Q.F' g hle Q.χs
  have hComponent := A.place_hasComponent a hUnique hP τ σ hσ hσa hστ U hU hle hχ η hη
  obtain ⟨e, heT⟩ := commonClosureReciprocityExistence Q.p TP TP.canonicalTopologicalData
  let : IsNormalClosure Q.E Q.E' Q.L := hNormal
  let : IsCMField Q.L := CMRealization.isCMField_of_normalClosure Q.E Q.E' Q.L
  let : IsCMField D := CMRealization.isCMField_intermediateField D
  let : IsCMField (Q.mackeyField D a) :=
    CMRealization.isCMField_intermediateField (Q.mackeyField D a)
  let : IsCMField (MackeyChild.inducingField Q D a) := this
  let : IsGalois D Q.L := IsGalois.tower_top_of_isGalois Q.E D Q.L
  let : IsCMField (MackeyChild.closure Q D a) :=
    CMRealization.isCMField_intermediateField (MackeyChild.closure Q D a)
  let R : Proposition48Problem.{uF} :=
    { p := Q.p
      F := TP
      F' := C
      E := D
      E' := MackeyChild.inducingField Q D a
      L := MackeyChild.closure Q D a
      compact := compactSpace_adeleQuotient D
      e := e
      χ := η
      χs := η
      K₀ := MackeyChild.quadraticField Q D
      P := A.place a hUnique
      Ps := A.place a hUnique
      ξ := Q.mackeyCharacter D a }
  have hParent := (Q.Ps.exactWeilStabilizer_iff_global hP hUnique Q.e he Q.ξ Q.χs hχ).mp hExact
  have hξ : R.ξ = HeckeCharacter.comap (RingEquiv.refl _) (Q.mackeyCharacter D a) := by
    change Q.mackeyCharacter D a = (Q.mackeyCharacter D a).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (ideleClassEquiv (RingEquiv.refl _)))
    rw [ideleClassEquiv_refl]
    rfl
  have hv : (finitePlaceEquiv (RingEquiv.refl D).symm R.Ps.v).asIdeal.LiesOver
      Q.Ps.v.asIdeal := by
    change ((finitePlaceEquiv (RingEquiv.refl D)) (MackeyChild.basePlace Q D)).asIdeal.LiesOver
      Q.Ps.v.asIdeal
    rw [finitePlaceEquiv_refl, Equiv.refl_apply]
    exact MackeyChild.basePlace_liesOver Q D
  have hRnormal : IsNormalClosure R.E R.E' R.L := MackeyChild.isNormalClosure
  let : Normal R.E R.L := IsNormalClosure.normal (K := R.E')
  let : IsGalois R.E R.L := ⟨⟩
  let : IsScalarTower R.E R.E' R.L := inferInstanceAs
    (IsScalarTower D (MackeyChild.inducingField Q D a) (MackeyChild.closure Q D a))
  have hRexact : GeneralPosition.HasExactWeilStabilizer R.F R.F' (weilCharacter R.F e R.F' η) :=
    (R.Ps.exactWeilStabilizer_iff_global (A.place_compatible a hUnique)
      (MackeyChild.uniqueAbove_basePlace Q D a hUnique) e heT R.ξ η hComponent).mpr
      (mackeyGlobalStabilizer Q R D a (RingEquiv.refl _) (RingEquiv.refl _)
        (MackeyChild.closure Q D a).val.toRingHom (fun _ => rfl) (fun _ => rfl) hξ hv hUnique
        (fun τ => (hParent τ).mp))
  have hGeneral := generalPositionOfExactStabilizer Q.p TP C _ hRexact
  obtain ⟨R', hChild, hValid, hrank, hdeg⟩ :=
    A.exists_auxiliaryMackeyChild_of_one_lt a hUnique hDeg hQ.isAuxiliaryValidAtParity e η heT
      hGeneral hComponent
  exact ⟨R', hChild,
    proposition48ExactStabilizerMackeyInheritance Q R' b b D a hQ hChild hValid, hrank, hdeg⟩

end Proposition48Problem

end Lift

end Langlands.Global.Harris
