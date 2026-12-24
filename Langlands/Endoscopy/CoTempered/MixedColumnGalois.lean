import Langlands.Endoscopy.CoTempered.MixedColumnMatch
import Langlands.Correspondence.SupercuspidalGaloisEquivariance
import Langlands.Weil.Local.FiniteGaloisCommonClosure

/-! # Conjugate-dual Weil columns under the pinned twist, quadratic case

For a row with a quadratic lift, the pinned twist of `GL_N(E)` matches the supercuspidal
representation attached to a Weil column with the one attached to its conjugate dual. With the
untwisted case of `Langlands.Endoscopy.CoTempered.MixedColumnMatch` this gives
`RowContext.matched_weilDual`, the hypothesis `hmatch` of `GeometricColumn.weilColumns`, for
every supercuspidal correspondence. -/

noncomputable section

namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem eq_of_ne_one_of_card_two {G : Type*} [Group G] (h : Nat.card G = 2) {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  by_contra hab
  have h1 : (1 : G) ≠ a := Ne.symm ha
  have h2 : (1 : G) ≠ b := Ne.symm hb
  have h3 : b ≠ a := Ne.symm hab
  have hinj : Function.Injective ![(1 : G), a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hle := Finite.card_le_of_injective' hinj (fun h0 => by omega)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

variable (s : QuadraticWeilLift F E)

private theorem isQuadratic (s : QuadraticWeilLift F E) :
    Algebra.IsQuadraticExtension F.Carrier E.field :=
  ⟨s.degree⟩

/-- The quadratic field is Galois over the base for the algebra of its literal inclusion. -/
theorem isGalois (s : QuadraticWeilLift F E) :
    letI := extensionAlgebra F (E.asPadicField (p := p)) (intermediateEmbedding F E)
    IsGalois F.Carrier (E.asPadicField (p := p)).Carrier := by
  have := s.isQuadratic
  have := Algebra.charZero_of_charZero (Padic p) F.Carrier
  rw [FiniteGaloisTower.extensionAlgebra_intermediateEmbedding]
  infer_instance

/-- The Galois group of the quadratic field has two elements. -/
theorem card_gal (s : QuadraticWeilLift F E) :
    letI := extensionAlgebra F (E.asPadicField (p := p)) (intermediateEmbedding F E)
    Nat.card ((E.asPadicField (p := p)).Carrier ≃ₐ[F.Carrier]
      (E.asPadicField (p := p)).Carrier) = 2 := by
  have := s.isQuadratic
  have := Algebra.charZero_of_charZero (Padic p) F.Carrier
  rw [FiniteGaloisTower.extensionAlgebra_intermediateEmbedding, IsGalois.card_aut_eq_finrank]
  exact s.degree

/-- The cyclic step of degree two given by the quadratic field of the lift, with the literal
inclusion of the base field. -/
abbrev cyclicStep : Henniart.Numerical.CyclicPrimeStep.{u} p where
  base := F
  top := E.asPadicField (p := p)
  embedding := intermediateEmbedding F E
  isGalois := s.isGalois
  card_prime := (congrArg Nat.Prime s.card_gal).mpr Nat.prime_two

/-- The element of the base Weil group whose conjugation corresponds to the action of the
lift on the standalone Weil group of the quadratic field. -/
def conjugator : localWeilGroup F :=
  (galoisConjugationWeil F (intermediateClosureCorrection F E)).symm s.w⁻¹

/-- Conjugation by `conjugator` on the standalone Weil group is the action `x ↦ w⁻¹ x w`. -/
theorem standaloneWeilEquiv_conjugation (y : localWeilGroup (E.asPadicField (p := p))) :
    standaloneWeilEquiv F E (finiteGaloisWeilConjugation F (E.asPadicField (p := p))
      (intermediateEmbedding F E) s.isGalois s.conjugator y) =
      s.action (standaloneWeilEquiv F E y) := by
  apply Subtype.ext
  rw [action_val]
  change galoisConjugationWeil F (intermediateClosureCorrection F E)
      (extensionWeilMap F _ (intermediateEmbedding F E) (finiteGaloisWeilConjugation F _
        (intermediateEmbedding F E) s.isGalois s.conjugator y)) =
    s.w⁻¹ * galoisConjugationWeil F (intermediateClosureCorrection F E)
      (extensionWeilMap F _ (intermediateEmbedding F E) y) * s.w
  rw [extensionWeilMap_finiteGaloisWeilConjugation, map_mul, map_mul, map_inv, conjugator,
    ContinuousMulEquiv.apply_symm_apply, inv_inv]

/-- The image of `conjugator` in the Galois group of the quadratic field. -/
def galoisElement : s.cyclicStep.Gal :=
  finiteGaloisQuotient F (E.asPadicField (p := p)) (intermediateEmbedding F E) s.isGalois
    s.conjugator

/-- The Galois element is nontrivial, since the lift lies outside the Weil group of the
quadratic field. -/
theorem galoisElement_ne_one : s.galoisElement ≠ 1 := by
  intro h
  have hk : s.conjugator ∈ (finiteGaloisQuotient F (E.asPadicField (p := p))
      (intermediateEmbedding F E) s.isGalois).toMonoidHom.ker := h
  rw [finiteGaloisQuotient_ker] at hk
  obtain ⟨y, hy⟩ := hk
  apply s.outside
  have hw : (standaloneWeilEquiv F E y : localWeilGroup F) = s.w⁻¹ := by
    change galoisConjugationWeil F (intermediateClosureCorrection F E)
      (extensionWeilMap F _ (intermediateEmbedding F E) y) = s.w⁻¹
    rw [show extensionWeilMap F _ (intermediateEmbedding F E) y = s.conjugator from hy,
      conjugator, ContinuousMulEquiv.apply_symm_apply]
  have hm := (standaloneWeilEquiv F E y).property
  rw [hw] at hm
  exact inv_mem_iff.mp hm

private theorem galoisElement_commutes (r : F.Carrier) :
    s.galoisElement (algebraMap F.Carrier E.field r) = algebraMap F.Carrier E.field r :=
  letI := s.cyclicStep.algebra
  s.galoisElement.commutes r

/-- The Galois element as a ring automorphism of the quadratic field. -/
def galoisRingEquiv : (E.asPadicField (p := p)).Carrier ≃+* (E.asPadicField (p := p)).Carrier :=
  letI : Algebra (Padic p) (E.asPadicField (p := p)).Carrier := (E.asPadicField (p := p)).algebra
  (s.cyclicStep.galoisAutomorphism s.galoisElement).toRingEquiv

/-- The Galois element acts on the quadratic field as its unique nontrivial automorphism. -/
theorem galoisElement_apply (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ ≠ 1) (x : E.field) :
    s.galoisElement x = σ x := by
  let q : E.field ≃ₐ[F.Carrier] E.field :=
    AlgEquiv.ofRingEquiv (f := s.galoisRingEquiv) s.galoisElement_commutes
  have hq : q ≠ 1 := by
    intro h
    apply s.galoisElement_ne_one
    exact letI := s.cyclicStep.algebra
      AlgEquiv.ext fun z => DFunLike.congr_fun h z
  have := s.isQuadratic
  have hGal : IsGalois F.Carrier E.field := by
    have h := s.isGalois
    rw [FiniteGaloisTower.extensionAlgebra_intermediateEmbedding] at h
    exact h
  have hcard : Nat.card (E.field ≃ₐ[F.Carrier] E.field) = 2 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact s.degree
  exact DFunLike.congr_fun (eq_of_ne_one_of_card_two hcard hq hσ) x

end Langlands.Endoscopy.Parameter.QuadraticWeilLift

namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence AssemblyWellDefined PadicField.TopologicalData
open GeneralLinear Shimura.KottwitzDual
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

namespace GeometricColumn
variable {b : IrreducibleBasis.{u,0} (weilSubgroup F E)} (s : QuadraticWeilLift F E)
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- Conjugation by the lift, on the standalone Weil group of the quadratic field. -/
abbrev conjugation :
    localWeilGroup (E.asPadicField (p := p)) ≃ₜ* localWeilGroup (E.asPadicField (p := p)) :=
  finiteGaloisWeilConjugation F (E.asPadicField (p := p)) (intermediateEmbedding F E)
    s.isGalois s.conjugator

private theorem representative_conjugateDual_character
    (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (w : weilSubgroup F E) :
    (representative (s.conjugateDual b)).representation.character w =
      (representative b).representation.character (s.action w)⁻¹ := by
  have h : (s.conjugateDual b).2.val = Quotient.mk _ (continuousIrreducibleDual
      (continuousIrreducibleRestrict s.continuousAction (Quotient.out b.2.val))) := by
    change continuousIrreducibleDualClass
      (continuousIrreducibleRestrictClass s.continuousAction b.2.val) = _
    conv_lhs => rw [← Quotient.out_eq b.2.val]
    rfl
  obtain ⟨e⟩ := Quotient.exact ((Quotient.out_eq _).trans h)
  unfold representative
  rw [Representation.char_iso e, ← map_inv s.action w]
  exact Representation.char_dual _ w

/-- The dual of the conjugate of a geometric representative represents the conjugate-dual
class. -/
def conjugateDual (B : GeometricColumn.{u,t} b) : GeometricColumn.{u,t} (s.conjugateDual b) where
  X := (continuousIrreducibleDual
    (continuousIrreducibleRestrict (conjugation s) ⟨B.X, B.regular⟩)).val
  regular := (continuousIrreducibleDual
    (continuousIrreducibleRestrict (conjugation s) ⟨B.X, B.regular⟩)).property
  trace w := by
    rw [representative_conjugateDual_character, ← B.trace, map_inv, inv_inv]
    have h : (standaloneWeilEquiv F E).symm (s.action w) =
        conjugation s ((standaloneWeilEquiv F E).symm w) := by
      apply (standaloneWeilEquiv F E).injective
      rw [ContinuousMulEquiv.apply_symm_apply, s.standaloneWeilEquiv_conjugation,
        ContinuousMulEquiv.apply_symm_apply]
    rw [h]
    refine (Representation.char_dual _ _).trans ?_
    rw [inv_inv]
    rfl

/-- The datum of the conjugate-dual representative is the datum of the dual of the
Weil conjugate. -/
theorem datum_conjugateDual (B : GeometricColumn.{u,t} b) :
    (B.conjugateDual s).datum c₀ = cuspidalDatumOf _ c₀ (d := B.X.rank - 1)
      (continuousIrreducibleDualEquiv _ (Henniart.Numerical.weilConjugate s.cyclicStep
        s.conjugator (irreducibleClassOf _ B.X B.regular))) := by
  have aux {d d' : ℕ} {a : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d.succPNat}
      {a' : IrreducibleWeilClass.{u,t} (E.asPadicField (p := p)) d'.succPNat}
      (he : d = d') (ha : a.val = a'.val) :
      cuspidalDatumOf _ c₀ a = cuspidalDatumOf _ c₀ a' := by
    subst d'
    rw [Subtype.ext ha]
  exact aux (congrArg (· - 1) (rank_dual _)) rfl

end GeometricColumn

namespace RowContext
variable (r : RowContext.{u,t,l} F E)
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- With a quadratic lift the pinned twist matches each Weil column with its conjugate
dual. -/
theorem matched_conjugateDual (s : QuadraticWeilLift F E) (hl : r.lift = some s)
    (h₀ : IsSupercuspidalCorrespondence _ c₀) {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (B : GeometricColumn.{u,t} b) (C : GeometricColumn.{u,t} (s.conjugateDual b)) :
    r.Matched (B.datum c₀) (C.datum c₀) := by
  let := (fieldData F E).topology
  have hσ : r.σ ≠ 1 := fun h => absurd (hl.symm.trans (r.trivial.mp h)) (Option.some_ne_none s)
  have hq := s.galoisElement_apply r.σ hσ
  rw [C.datum_eq c₀ (B.conjugateDual s), B.datum_conjugateDual s c₀]
  set d := B.X.rank - 1
  set σ := irreducibleClassOf _ B.X B.regular
  have hc := Henniart.Extension.galoisConjugate_of_isSupercuspidalCorrespondence s.cyclicStep
    h₀ d s.conjugator σ
  have hcls : cuspidalDatumOf _ c₀ (continuousIrreducibleDualEquiv _
      (Henniart.Numerical.weilConjugate s.cyclicStep s.conjugator σ)) =
      ⟨d + 1, Nat.succ_pos d, supercuspidalDual _
        (s.cyclicStep.galoisConjugate s.galoisElement d (c₀ d.succPNat σ))⟩ := by
    unfold cuspidalDatumOf
    rw [(supercuspidalDualCompatibility_iff _ c₀).mp h₀.2.1, hc]
    rfl
  rw [hcls]
  refine ⟨rfl, ?_⟩
  let R := (B.datum c₀).representative
  let T : (fieldData F E).CuspidalDatum.{max u l,u} :=
    ⟨d + 1, Nat.succ_pos d, supercuspidalDual _
      (s.cyclicStep.galoisConjugate s.galoisElement d (c₀ d.succPNat σ))⟩
  change Nonempty (T.representative.obj.representation.Equiv
    (R.obj.representation.comp (glTwist r.σ (d + 1) r.square).toMonoidHom))
  let := (fieldData F E).generalLinearTopologicalGroup (d + 1)
  have hG : CompactOpenCofinal (GeneralLinear (d + 1) E.field) :=
    GeneralLinear.compactOpen_cofinal _ (fieldData F E) (d + 1)
  have hsc : GeneralLinear.SupercuspidalContragredientClosed.{u, max u l}
      (F := E.field) (n := d + 1) :=
    (fieldData F E).supercuspidalContragredientClosed
      GeneralLinear.supercuspidalContragredient (d + 1)
  have hR : R.isoClass = (B.datum c₀).cls := (B.datum c₀).isRepresentedBy_representative
  have hT : T.representative.isoClass = T.cls := T.isRepresentedBy_representative
  have hg₁ : Continuous s.galoisRingEquiv :=
    VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv _ _
      (s.cyclicStep.galoisAutomorphism s.galoisElement)
  have hg₂ : Continuous s.galoisRingEquiv.symm :=
    letI : Algebra (Padic p) (E.asPadicField (p := p)).Carrier :=
      (E.asPadicField (p := p)).algebra
    VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv _ _
      (s.cyclicStep.galoisAutomorphism s.galoisElement).symm
  let P := SupercuspidalRep.fieldPullback (σ := s.galoisRingEquiv) (hσ := hg₁) (hσs := hg₂) R
  have hP : P.isoClass = s.cyclicStep.galoisConjugate s.galoisElement d (c₀ d.succPNat σ) :=
    congrArg (SupercuspidalClass.fieldPullback s.galoisRingEquiv hg₁ hg₂) hR
  have h1 : GeneralLinear.SupercuspidalClass.contragredient hG hsc P.isoClass =
      T.representative.isoClass :=
    (congrArg (GeneralLinear.SupercuspidalClass.contragredient hG hsc) hP).trans hT.symm
  obtain ⟨e₁⟩ := (GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff
    hG hsc P T.representative).mp h1
  obtain ⟨e₂⟩ := twist_equiv_smoothContragredient (F := F) (E := E) (Nat.succ_pos d)
    P.obj.representation P.property.2.1 P.property.1
  have ht : (glTwist r.σ (d + 1) r.square).toMonoidHom =
      (fieldEquiv (d + 1) s.galoisRingEquiv hg₁ hg₂).toMonoidHom.comp
        (Shimura.KottwitzDual.twist (d + 1) E.field) := by
    ext x : 1
    change Shimura.KottwitzDual.twist (d + 1) E.field (BaseChange.entrywiseAut r.σ (d + 1) x) =
      fieldEquiv (d + 1) s.galoisRingEquiv hg₁ hg₂ (Shimura.KottwitzDual.twist (d + 1) E.field x)
    rw [← entrywiseAut_twist]
    ext i j
    rw [BaseChange.entrywiseAut_apply_apply, fieldEquiv_apply]
    exact congrArg Subtype.val (hq _).symm
  rw [ht]
  exact ⟨e₁.symm.trans e₂.symm⟩

/-- The pinned twist matches each Weil column with its column under the infinitesimal
involution `weilDual`, for any supercuspidal correspondence. -/
theorem matched_weilDual (h₀ : IsSupercuspidalCorrespondence _ c₀)
    {b : IrreducibleBasis.{u,0} (weilSubgroup F E)} (B : GeometricColumn.{u,t} b)
    (C : GeometricColumn.{u,t} (r.weilDual b)) :
    r.Matched (B.datum c₀) (C.datum c₀) := by
  cases hl : r.lift with
  | none => exact r.matched_weilDual_of_lift_none c₀ hl h₀.2.1 B C
  | some s =>
    have hb : r.weilDual b = s.conjugateDual b := by
      unfold weilDual
      rw [hl]
    revert C
    rw [hb]
    intro C
    exact r.matched_conjugateDual c₀ s hl h₀ B C

end RowContext
end Langlands.Endoscopy.CoTempered.MixedOperators
