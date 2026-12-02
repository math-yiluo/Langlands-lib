import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerProof

/-!
# Exact Weil stabilizer over the Galois closure of a compositum

Harris (1998), condition (4.12), asks that the stabilizer in `W_F` of `χ̃ = χ ∘ N_{F̃/F'}`
be exactly `W_{F'}`, where `F̃` is the Galois closure of `F'/F`. This module states the same
condition with `F̃` replaced by the Galois closure `M'` of a compositum `F'·T`, for a second
finite extension `T` of `F` in the common algebraic closure. Since `W_{M'} ⊆ W_{F̃}`, the
condition over `M'` implies (4.12). The auxiliary characters of the Library's proof of
Harris's Lemma 4.7 (`auxiliaryCharacterFirstOrder`) satisfy it for every `T`: their exact
unit-norm stabilizer is proved over an arbitrary finite Galois extension, and the transport
to the Weil side uses only that the extension is Galois.
-/

noncomputable section

universe u

namespace Langlands.Global.GeneralPosition

open LocalFactor.CommonClosure Weil.Local

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The compositum `F'·T` of two finite extensions in the common algebraic closure. -/
def compositum (F' T : Extension F) : Extension F :=
  ⟨F'.field ⊔ T.field, inferInstance⟩

/-- The Galois closure `M'` of the compositum `F'·T` over `F`. -/
def jointClosure (F' T : Extension F) : Extension F :=
  galoisClosure F (compositum F F' T)

theorem le_jointClosure_left (F' T : Extension F) :
    F'.field ≤ (jointClosure F F' T).field :=
  le_sup_left.trans (le_galoisClosure F (compositum F F' T))

theorem le_jointClosure_right (F' T : Extension F) :
    T.field ≤ (jointClosure F F' T).field :=
  le_sup_right.trans (le_galoisClosure F (compositum F F' T))

/-- The Galois closure of `F'` lies in the Galois closure of `F'·T`. -/
theorem galoisClosure_le_jointClosure (F' T : Extension F) :
    (galoisClosure F F').field ≤ (jointClosure F F' T).field :=
  IntermediateField.normalClosure_mono _ _ (show F'.field ≤ (compositum F F' T).field from
    le_sup_left)

/-- `W_{M'}` is normal in `W_F`, because `M'/F` is Galois. -/
instance jointClosure_normal (F' T : Extension F) :
    (weilSubgroup F (jointClosure F F' T)).Normal :=
  galoisClosure_normal F (compositum F F' T)

/-- The restriction of a character of `W_{F'}` to `W_{M'}`. -/
def jointClosureRestriction (F' T : Extension F) (χ : weilSubgroup F F' →ₜ* ℂˣ) :
    weilSubgroup F (jointClosure F F' T) →* ℂˣ :=
  χ.toMonoidHom.comp (Subgroup.inclusion
    (weilSubgroup_antitone F F' (jointClosure F F' T) (le_jointClosure_left F F' T)))

/-- Harris's condition (4.12) over the Galois closure `M'` of `F'·T`: the stabilizer of the
restriction of `χ` to `W_{M'}` in `W_F`, acting by `g(χ)(x) = χ(g⁻¹ x g)`, is exactly
`W_{F'}`. -/
def HasExactWeilStabilizerOver (F' T : Extension F) (χ : weilSubgroup F F' →ₜ* ℂˣ) : Prop :=
  ∀ g : localWeilGroup F,
    (jointClosureRestriction F F' T χ).comp (MulAut.conjNormal g⁻¹).toMonoidHom =
        jointClosureRestriction F F' T χ ↔
      g ∈ weilSubgroup F F'

/-- Conjugation by an element of `W_{F'}` fixes the restriction of a character of `W_{F'}`
to any normal subgroup `W_M ⊆ W_{F'}`. -/
theorem restriction_conj_eq_of_mem (F' M : Extension F) (hM : F'.field ≤ M.field)
    [(weilSubgroup F M).Normal] (χ : weilSubgroup F F' →ₜ* ℂˣ)
    (g : localWeilGroup F) (hg : g ∈ weilSubgroup F F') :
    (χ.toMonoidHom.comp (Subgroup.inclusion (weilSubgroup_antitone F F' M hM))).comp
        (MulAut.conjNormal g⁻¹).toMonoidHom =
      χ.toMonoidHom.comp (Subgroup.inclusion (weilSubgroup_antitone F F' M hM)) := by
  apply MonoidHom.ext
  intro x
  let h := weilSubgroup_antitone F F' M hM
  let gE : weilSubgroup F F' := ⟨g, hg⟩
  have harg : Subgroup.inclusion h ((MulAut.conjNormal g⁻¹) x) =
      gE⁻¹ * Subgroup.inclusion h x * gE := by
    apply Subtype.ext
    change g⁻¹ * (x : localWeilGroup F) * (g⁻¹)⁻¹ = g⁻¹ * (x : localWeilGroup F) * g
    rw [inv_inv]
  change χ (Subgroup.inclusion h ((MulAut.conjNormal g⁻¹) x)) =
    χ (Subgroup.inclusion h x)
  rw [harg, map_mul, map_mul, map_inv]
  calc
    _ = χ (Subgroup.inclusion h x) * ((χ gE)⁻¹ * χ gE) := by ac_rfl
    _ = χ (Subgroup.inclusion h x) := by rw [inv_mul_cancel, mul_one]

private theorem restrict_stable {G : Type*} [Group G] {H M N : Subgroup G}
    [M.Normal] [N.Normal] (hMN : M ≤ N) (hNH : N ≤ H) (χ : H →* ℂˣ) (g : G)
    (hstab : (χ.comp (Subgroup.inclusion hNH)).comp (MulAut.conjNormal g⁻¹).toMonoidHom =
      χ.comp (Subgroup.inclusion hNH)) :
    (χ.comp (Subgroup.inclusion (hMN.trans hNH))).comp (MulAut.conjNormal g⁻¹).toMonoidHom =
      χ.comp (Subgroup.inclusion (hMN.trans hNH)) := by
  apply MonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hstab (Subgroup.inclusion hMN x)
  change χ (Subgroup.inclusion hNH (MulAut.conjNormal g⁻¹ (Subgroup.inclusion hMN x))) =
    χ (Subgroup.inclusion hNH (Subgroup.inclusion hMN x)) at hx
  have hconj : Subgroup.inclusion hNH (MulAut.conjNormal g⁻¹ (Subgroup.inclusion hMN x)) =
      Subgroup.inclusion (hMN.trans hNH) (MulAut.conjNormal g⁻¹ x) :=
    Subtype.ext rfl
  have hincl : Subgroup.inclusion hNH (Subgroup.inclusion hMN x) =
      Subgroup.inclusion (hMN.trans hNH) x :=
    Subtype.ext rfl
  change χ (Subgroup.inclusion (hMN.trans hNH) (MulAut.conjNormal g⁻¹ x)) =
    χ (Subgroup.inclusion (hMN.trans hNH) x)
  rw [← hconj, ← hincl]
  exact hx

/-- The exact stabilizer over the Galois closure of `F'·T` implies Harris's (4.12). -/
theorem HasExactWeilStabilizerOver.hasExactWeilStabilizer {F' T : Extension F}
    {χ : weilSubgroup F F' →ₜ* ℂˣ} (h : HasExactWeilStabilizerOver F F' T χ) :
    HasExactWeilStabilizer F F' χ := by
  intro g
  constructor
  · intro hstab
    apply (h g).mp
    exact restrict_stable
      (weilSubgroup_antitone F (galoisClosure F F') (jointClosure F F' T)
        (galoisClosure_le_jointClosure F F' T))
      (galoisClosure_weilSubgroup_le F F') χ.toMonoidHom g hstab
  · intro hg
    exact restriction_conj_eq_of_mem F F' (galoisClosure F F') (le_galoisClosure F F') χ g hg

end Langlands.Global.GeneralPosition

namespace Langlands.Global

open LocalFactor.CommonClosure GeneralPosition LocalClassField Weil.Local HarrisDatum

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem reciprocityUnits_norm_over
    (e : ReciprocityFamily F) (he : NormalizedReciprocity F e)
    (E M : Extension F) (h : E.field ≤ M.field)
    (x : weilSubgroup F M) :
    reciprocityUnits F e E (Subgroup.inclusion (weilSubgroup_antitone F E M h) x) =
      E.unitsNorm M h (reciprocityUnits F e M x) := by
  let := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have hn := he.1.1 E M h
  exact DFunLike.congr_fun hn (abelianizationProjection _ x)

private theorem reciprocityUnits_field_eq_over
    (e : ReciprocityFamily F) (A B : Extension F) (h : A.field = B.field)
    (x : weilSubgroup F A) (y : weilSubgroup F B)
    (hxy : (x : localWeilGroup F) = (y : localWeilGroup F)) :
    ((reciprocityUnits F e A x : A.field) : AlgebraicClosure F.Carrier) =
      ((reciprocityUnits F e B y : B.field) : AlgebraicClosure F.Carrier) := by
  have hAB : A = B := Subtype.ext h
  subst B
  have hxy' : x = y := Subtype.ext hxy
  subst y
  rfl

private theorem reciprocityUnits_conj_normal_over
    (e : ReciprocityFamily F) (he : NormalizedReciprocity F e)
    (M : Extension F) [Normal F.Carrier M.field] [(weilSubgroup F M).Normal]
    (w : localWeilGroup F) (x : weilSubgroup F M) :
    reciprocityUnits F e M ((MulAut.conjNormal w) x) =
      Units.map ((Weil.projection (localResidueDegree F) w).restrictNormal
        M.field).toRingEquiv.toMonoidHom (reciprocityUnits F e M x) := by
  let := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let σ : AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier :=
    Weil.projection (localResidueDegree F) w
  have hM : (M.conj σ).field = M.field :=
    IntermediateField.normal_iff_forall_map_eq'.mp inferInstance σ
  have hc := DFunLike.congr_fun (he.1.2.2.1 w M) (abelianizationProjection _ x)
  have hc' : reciprocityUnits F e (M.conj σ)
      (M.weilConjugation (localResidueDegree F) w x) =
      M.unitsConjugation σ (reciprocityUnits F e M x) := hc
  apply Units.ext
  apply Subtype.ext
  calc
    ((reciprocityUnits F e M ((MulAut.conjNormal w) x) : M.field) :
        AlgebraicClosure F.Carrier) =
      ((reciprocityUnits F e (M.conj σ)
        (M.weilConjugation (localResidueDegree F) w x) : (M.conj σ).field) :
        AlgebraicClosure F.Carrier) :=
      reciprocityUnits_field_eq_over F e M (M.conj σ) hM.symm _ _ rfl
    _ = σ ((reciprocityUnits F e M x : M.field) : AlgebraicClosure F.Carrier) := by
      rw [hc']
      rfl
    _ = ((Units.map (σ.restrictNormal M.field).toRingEquiv.toMonoidHom
        (reciprocityUnits F e M x) : M.field) : AlgebraicClosure F.Carrier) :=
      (AlgEquiv.restrictNormal_commutes σ M.field _).symm

private theorem unitsNorm_restrict_over
    (E M : Extension F) (h : E.field ≤ M.field) (z : M.fieldˣ) :
    Units.map (IntermediateField.restrictAlgEquiv h).toRingEquiv.toMonoidHom
        (E.unitsNorm M h z) =
      Units.map (Algebra.norm (IntermediateField.restrict h)) z := by
  let : Algebra E.field M.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F.Carrier E.field M.field := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional E.field M.field :=
    FiniteDimensional.right F.Carrier E.field M.field
  apply Units.ext
  change (IntermediateField.restrictAlgEquiv h)
      (Algebra.norm E.field (z : M.field)) =
    Algebra.norm (IntermediateField.restrict h) (z : M.field)
  apply Algebra.norm_eq_of_ringEquiv (IntermediateField.restrictAlgEquiv h).toRingEquiv
  ext x
  rfl

private theorem normCharacter_restrict_over
    (E M : Extension F) (h : E.field ≤ M.field) (χ : E.fieldˣ →* ℂˣ)
    (z : M.fieldˣ) :
    (χ.comp (Units.mapEquiv (IntermediateField.restrictAlgEquiv h).toMulEquiv).symm.toMonoidHom)
      (Units.map (Algebra.norm (IntermediateField.restrict h)) z) =
      χ (E.unitsNorm M h z) := by
  let a := Units.mapEquiv (IntermediateField.restrictAlgEquiv h).toMulEquiv
  have hn : a (E.unitsNorm M h z) =
      Units.map (Algebra.norm (IntermediateField.restrict h)) z :=
    unitsNorm_restrict_over F E M h z
  change χ (a.symm (Units.map (Algebra.norm (IntermediateField.restrict h)) z)) = _
  rw [← hn, a.symm_apply_apply]

private theorem restrictNormal_mem_fixing_iff_over
    (E M : Extension F) [Normal F.Carrier M.field] (h : E.field ≤ M.field)
    (σ : AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier) :
    σ.restrictNormal M.field ∈ (IntermediateField.restrict h).fixingSubgroup ↔
      σ ∈ E.field.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ x hx
    let y : E.field := ⟨x, hx⟩
    let yL := IntermediateField.restrictAlgEquiv h y
    have hfix := hσ (yL : M.field) yL.property
    have hc := congrArg (fun t : M.field => (t : AlgebraicClosure F.Carrier)) hfix
    rw [AlgEquiv.restrictNormal_apply] at hc
    exact hc
  · intro hσ x hx
    apply Subtype.ext
    rw [AlgEquiv.restrictNormal_apply]
    exact hσ (x : AlgebraicClosure F.Carrier) ((IntermediateField.mem_restrict h x).mp hx)

set_option maxHeartbeats 1000000 in
/-- The exact unit-norm stabilizer over the Galois closure `M'` of `F'·T` implies the exact
Weil stabilizer over `M'`, through the norm and conjugation reciprocity squares. This is the
argument of `unitNormWeilStabilizerTransport` with `M'` in place of the Galois closure of
`F'`. -/
theorem hasExactWeilStabilizerOver_of_unitNorm (F' T : Extension F)
    (e : ReciprocityFamily F) (he : NormalizedReciprocity F e) :
    letI := (fieldData F F').topology
    ∀ χ : FieldCharacter F F',
      let M := jointClosure F F' T
      let h := le_jointClosure_left F F' T
      let L := IntermediateField.restrict h
      let a := Units.mapEquiv (IntermediateField.restrictAlgEquiv h).toMulEquiv
      let χL := χ.toMonoidHom.comp a.symm.toMonoidHom
      letI := (M.asPadicField (p := p)).canonicalNormedField
      HasExactUnitNormStabilizer L χL →
        HasExactWeilStabilizerOver F F' T (weilCharacter F e F' χ) := by
  let := (fieldData F F').topology
  let := Algebra.charZero_of_charZero (Padic p) F.Carrier
  intro χ
  let M := jointClosure F F' T
  let h := le_jointClosure_left F F' T
  let L := IntermediateField.restrict h
  let a := Units.mapEquiv (IntermediateField.restrictAlgEquiv h).toMulEquiv
  let χL := χ.toMonoidHom.comp a.symm.toMonoidHom
  let := (M.asPadicField (p := p)).canonicalNormedField
  have : IsGalois F.Carrier M.field := by
    change IsGalois F.Carrier
      (IntermediateField.normalClosure F.Carrier (compositum F F' T).field
        (AlgebraicClosure F.Carrier))
    infer_instance
  change HasExactUnitNormStabilizer L χL →
    HasExactWeilStabilizerOver F F' T (weilCharacter F e F' χ)
  intro hunit g
  constructor
  · intro hstab
    let σ := (Weil.projection (localResidueDegree F) g⁻¹).restrictNormal M.field
    have hχnorm (x : weilSubgroup F M) :
        jointClosureRestriction F F' T (weilCharacter F e F' χ) x =
          χ (F'.unitsNorm M h (reciprocityUnits F e M x)) :=
      congrArg χ (reciprocityUnits_norm_over F e he F' M h x)
    have hall (z : M.fieldˣ) :
        χL (Units.map (Algebra.norm L) (Units.map σ.toRingEquiv.toMonoidHom z)) =
          χL (Units.map (Algebra.norm L) z) := by
      obtain ⟨x, rfl⟩ := reciprocityUnits_surjective F e M z
      rw [normCharacter_restrict_over F F' M h χ.toMonoidHom,
        normCharacter_restrict_over F F' M h χ.toMonoidHom]
      rw [← reciprocityUnits_conj_normal_over F e he M g⁻¹ x]
      have hx := DFunLike.congr_fun hstab x
      change jointClosureRestriction F F' T (weilCharacter F e F' χ)
          ((MulAut.conjNormal g⁻¹) x) =
        jointClosureRestriction F F' T (weilCharacter F e F' χ) x at hx
      rw [hχnorm, hχnorm] at hx
      exact hx
    have hfix : σ ∈ L.fixingSubgroup := (hunit σ).mp (fun z _ => hall z)
    have hg_inv : g⁻¹ ∈ weilSubgroup F F' :=
      (restrictNormal_mem_fixing_iff_over F F' M h
        (Weil.projection (localResidueDegree F) g⁻¹)).mp hfix
    exact (weilSubgroup F F').inv_mem_iff.mp hg_inv
  · intro hg
    exact restriction_conj_eq_of_mem F F' M h (weilCharacter F e F' χ) g hg

set_option maxHeartbeats 1000000 in
/-- An auxiliary character `χs₀` of `F'ˣ` such that every character agreeing with it on the
norm-one units has exact Weil stabilizer over the Galois closure of `F'·T`, for every
normalized reciprocity family. This is `exists_exactWeilStabilizer_of_unitAgreement` with the
auxiliary character of `auxiliaryCharacterFirstOrder` taken over the Galois closure of `F'·T`
instead of the Galois closure of `F'`. -/
theorem exists_exactWeilStabilizerOver_of_unitAgreement (F' T : Extension F) :
    ∃ χs₀ : FieldCharacter F F', ∀ (e : ReciprocityFamily F), NormalizedReciprocity F e →
      ∀ χs : FieldCharacter F F',
        (∀ u : F'.fieldˣ, (F'.asPadicField (p := p)).canonicalNorm (u : F'.field) = 1 →
          χs u = χs₀ u) →
        HasExactWeilStabilizerOver F F' T (weilCharacter F e F' χs) := by
  let := (fieldData F F').topology
  let := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let M := jointClosure F F' T
  let h := le_jointClosure_left F F' T
  let L := IntermediateField.restrict h
  let a := Units.mapEquiv (IntermediateField.restrictAlgEquiv h).toMulEquiv
  let := (M.asPadicField (p := p)).algebra
  let : IsScalarTower (Padic p) F.Carrier M.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (M.asPadicField (p := p)).canonicalNormedField
  have : IsGalois F.Carrier M.field := by
    change IsGalois F.Carrier
      (IntermediateField.normalClosure F.Carrier (compositum F F' T).field
        (AlgebraicClosure F.Carrier))
    infer_instance
  obtain ⟨χL, -, -, hstab⟩ := auxiliaryCharacterFirstOrder p F (M.asPadicField (p := p)) L 0
  let c : F'.fieldˣ →ₜ* Lˣ :=
    ⟨a.toMonoidHom, (Langlands.Global.restrictAlgEquiv_continuous F F' M h).units_map _⟩
  refine ⟨χL.comp c, fun e he χs hagree => ?_⟩
  -- Spectral norms are invariant under `F`-automorphisms of `M`.
  have hσ : ∀ (σ : M.field ≃ₐ[F.Carrier] M.field) (x : M.field), ‖σ x‖ = ‖x‖ := by
    intro σ x
    exact (spectralNorm_eq_of_equiv (σ.restrictScalars (Padic p)) x).symm
  -- Norms from `M` to `L` of norm-one elements have norm one.
  have hN : ∀ z : M.fieldˣ, ‖(z : M.field)‖ = 1 →
      ‖((Algebra.norm L (z : M.field) : L) : M.field)‖ = 1 := by
    intro z hz
    change ‖algebraMap L M.field (Algebra.norm L (z : M.field))‖ = 1
    rw [Algebra.norm_eq_prod_automorphisms, _root_.norm_prod]
    refine Finset.prod_eq_one fun σ _ => ?_
    change ‖(σ.restrictScalars F.Carrier) (z : M.field)‖ = 1
    rw [hσ, hz]
  have hagreeL : ∀ y : Lˣ, ‖((y : L) : M.field)‖ = 1 →
      χL.toMonoidHom y = (χs.toMonoidHom.comp a.symm.toMonoidHom) y := by
    intro y hy
    have hy' : (F'.asPadicField (p := p)).canonicalNorm ((a.symm y : F'.fieldˣ) : F'.field) = 1 := by
      rw [← Langlands.Global.restrictAlgEquiv_norm F F' M h]
      have hv : (IntermediateField.restrictAlgEquiv h) ((a.symm y : F'.fieldˣ) : F'.field) =
          (y : L) := congrArg (fun z : Lˣ => (z : L)) (a.apply_symm_apply y)
      rw [hv]
      exact hy
    change χL y = χs (a.symm y)
    rw [hagree _ hy']
    change χL y = χL (a (a.symm y))
    rw [a.apply_symm_apply]
  have hunit : HasExactUnitNormStabilizer L (χs.toMonoidHom.comp a.symm.toMonoidHom) :=
    hasExactUnitNormStabilizer_congr L _ _ hagreeL hN hσ hstab
  exact hasExactWeilStabilizerOver_of_unitNorm F F' T e he χs hunit

end Langlands.Global
