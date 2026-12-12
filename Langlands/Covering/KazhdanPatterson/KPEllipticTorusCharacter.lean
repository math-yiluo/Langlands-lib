import Langlands.BaseChange.CharacterDiscriminantCentralTranslation
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.BaseChange.WeylTorusRepresentativeFiniteness
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement

/-! # Character products on the preimages of elliptic tori -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory _root_.Topology _root_.Polynomial
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

universe u uA uE uV uW

/-- Every regular point of the centralizer of a regular elliptic element is elliptic. -/
theorem isRegularElliptic_of_regular_mem_centralizer {F : Type u} [Field F] {r : ℕ}
    (hr : 0 < r) {g x : GeneralLinear r F} (hg : IsRegularElliptic g)
    (hx : IsRegularSemisimple x) (hmem : x ∈ glCentralizer g) :
    IsRegularElliptic x := by
  have hcomm : Commute x g := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hmem
    exact hmem
  obtain ⟨_, _, hi, he⟩ := regularMatrixCentralizerAlgebra F r g.val hg.1
  obtain ⟨b, hb⟩ := (he x.val).mpr (hcomm.map (Units.coeHom _))
  let : Fact (Irreducible g.val.charpoly) := ⟨hg.2⟩
  have hint : IsIntegral F b :=
    (isIntegral_algHom_iff _ hi).mp (hb.symm ▸ x.val.isIntegral)
  have hm := minpoly.irreducible hint
  have hxdiv : x.val.charpoly ∣ minpoly F b := by
    have hix := (regularMatrixCentralizerAlgebra F r x.val hx).2.2.1
    refine AdjoinRoot.mk_eq_zero.mp (hix ?_)
    rw [charpolyRootEvaluation_mk, map_zero, ← hb]
    exact minpoly.aeval_algHom F (charpolyRootEvaluation g.val) b
  have hxunit : ¬ IsUnit x.val.charpoly := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    exact hr.ne' hdeg
  exact ⟨hx, ((hm.dvd_iff.mp hxdiv).resolve_left hxunit).irreducible hm⟩

/-- The elliptic members of a representative set of rational maximal tori form a finite set. -/
theorem finite_elliptic_torus_representatives {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
    {S : Set (WeylTorus F r)} (hS : WeylTorus.IsRepresentativeSet S) :
    {T : S | ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val.val}.Finite := by
  have : Finite S := (WeylTorus.finite_of_isRepresentativeSet F r S hS).to_subtype
  exact Set.toFinite _

section CharacterProduct

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
  {E : Type uE} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
  (p : E →* GeneralLinear r F) (hp : Function.Surjective p) (T : WeylTorus F r)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ E V} {π : Representation ℂ E W}
  {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}
  (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
  (hc : cρ.character = cπ.character) (Θρ Θπ : E → ℂ)
  (hΘρ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue ρ hρ t (Θρ t))
  (hΘπ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue π hπ t (Θπ t))

local notation "L" => T.val.comap p
local notation "Z" => Subgroup.subgroupOf (Subgroup.center E) L

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
  [TotallyDisconnectedSpace E] in
include hp in
private theorem regularElliptic_cover_center_mul_iff (z : Subgroup.center E) (t : E) :
    IsRegularElliptic (p (z * t)) ↔ IsRegularElliptic (p t) := by
  have hz : p z ∈ Subgroup.center (GeneralLinear r F) :=
    Subgroup.map_center_le_center hp ⟨(z : E), z.property, rfl⟩
  let zp : Subgroup.center (GeneralLinear r F) := ⟨p z, hz⟩
  rw [map_mul]
  refine ⟨fun h => ?_, fun h => isRegularElliptic_center_mul h zp⟩
  have hi := isRegularElliptic_center_mul h zp⁻¹
  change IsRegularElliptic ((p z)⁻¹ * (p z * p t)) at hi
  simpa [← mul_assoc] using hi

open Classical in
private def weightedCharacterProduct (t : L) : ℂ :=
  if IsRegularElliptic (p t.val) then
    (T.integrationWeight ⟨p t.val, t.property⟩ : ℂ) * Θρ t.val * star (Θπ t.val)
  else 0

include hp hc hΘρ hΘπ in
private theorem weightedCharacterProduct_center_mul (z : Z) (t : L) :
    weightedCharacterProduct p T Θρ Θπ (z.val * t) = weightedCharacterProduct p T Θρ Θπ t := by
  classical
  let zE : Subgroup.center E := ⟨z.val.val, z.property⟩
  have hz : p zE ∈ Subgroup.center (GeneralLinear r F) :=
    Subgroup.map_center_le_center hp ⟨(zE : E), zE.property, rfl⟩
  have he := regularElliptic_cover_center_mul_iff p hp zE t.val
  have hweight : T.integrationWeight ⟨p (zE * t.val), (z.val * t).property⟩ =
      T.integrationWeight ⟨p t.val, t.property⟩ := by
    change LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (p (zE * t.val))) /
        Nat.card T.RationalWeylGroup =
      LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (p t.val)) /
        Nat.card T.RationalWeylGroup
    rw [map_mul, weylDiscriminant_center_mul ⟨p zE, hz⟩]
  by_cases ht : IsRegularElliptic (p t.val)
  · have hzt := he.mpr ht
    have hvalρ : Θρ (zE * t.val) = (cρ.character zE : ℂ) * Θρ t.val :=
      (hΘρ _ hzt).unique (hasCharacterValue_mul_left_of_scalar (hΘρ _ ht) (cρ.acts zE))
    have hvalπ : Θπ (zE * t.val) = (cπ.character zE : ℂ) * Θπ t.val :=
      (hΘπ _ hzt).unique (hasCharacterValue_mul_left_of_scalar (hΘπ _ ht) (cπ.acts zE))
    unfold weightedCharacterProduct
    change (if IsRegularElliptic (p (zE * t.val)) then
      (T.integrationWeight ⟨p (zE * t.val), (z.val * t).property⟩ : ℂ) *
        Θρ (zE * t.val) * star (Θπ (zE * t.val)) else 0) = _
    rw [ite_eq_left hzt, ite_eq_left ht, hweight, hvalρ, hvalπ, hc]
    let a : ℂ := cπ.character zE
    have ha : a * star a = 1 := by
      change a * (starRingEnd ℂ) a = 1
      rw [mul_comm, Complex.conj_mul', cπ.norm_eq_one zE]
      norm_num
    calc
      _ = (a * star a) *
          ((T.integrationWeight ⟨p t.val, t.property⟩ : ℂ) * Θρ t.val * star (Θπ t.val)) := by
        rw [star_mul]
        ring
      _ = _ := by rw [ha, one_mul]
  · unfold weightedCharacterProduct
    exact (ite_eq_right (ht ∘ he.mp)).trans (ite_eq_right ht).symm

/-- The discriminant-weighted product of two regular elliptic character values with a
common unitary central character, extended by zero on the torus preimage and descended to
its quotient by the center of the covering group. -/
def ellipticTorusCharacterProduct : L ⧸ Z → ℂ :=
  Quotient.lift (weightedCharacterProduct p T Θρ Θπ) (by
    intro t s hts
    let z : Z := ⟨t⁻¹ * s, QuotientGroup.leftRel_apply.mp hts⟩
    have hz : z.val * t = s := by
      apply Subtype.ext
      have hcomm := Subgroup.mem_center_iff.mp z.property t.val
      change t.val * z.val.val = z.val.val * t.val at hcomm
      change z.val.val * t.val = s.val
      rw [← hcomm]
      simp [z]
    rw [← hz, weightedCharacterProduct_center_mul p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ])

open Classical in
theorem ellipticTorusCharacterProduct_mk (t : L) :
    ellipticTorusCharacterProduct p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ (QuotientGroup.mk t) =
      if IsRegularElliptic (p t.val) then
        (T.integrationWeight ⟨p t.val, t.property⟩ : ℂ) * Θρ t.val * star (Θπ t.val)
      else 0 := rfl

/-- The weighted character product is Borel measurable on the central quotient of the
torus preimage. -/
theorem measurable_ellipticTorusCharacterProduct (hcont : Continuous p)
    [MeasurableSpace (L ⧸ Z)] [BorelSpace (L ⧸ Z)] :
    Measurable (ellipticTorusCharacterProduct p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ) := by
  classical
  let f := ellipticTorusCharacterProduct p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ
  let q : L → L ⧸ Z := QuotientGroup.mk
  let U : Set L := {t | IsRegularElliptic (p t.val)}
  let Q : Set (L ⧸ Z) := q '' U
  have hU : IsOpen U := (isOpen_regularElliptic F r).preimage
    (hcont.comp continuous_subtype_val)
  have hQ : IsOpen Q := QuotientGroup.isOpenMap_coe (N := Z) U hU
  have hpre : q ⁻¹' Q = U := by
    ext t
    constructor
    · rintro ⟨s, hs, hst⟩
      let z : Z := ⟨s⁻¹ * t, QuotientGroup.eq.mp hst⟩
      let zE : Subgroup.center E := ⟨z.val.val, z.property⟩
      have hz : (zE : E) * s.val = t.val := by
        rw [← Subgroup.mem_center_iff.mp zE.property s.val]
        simp [zE, z]
      change IsRegularElliptic (p t.val)
      rw [← hz]
      exact (regularElliptic_cover_center_mul_iff p hp zE s.val).mpr hs
    · exact fun ht => ⟨t, ht, rfl⟩
  have hf : ContinuousOn f Q := by
    apply ((QuotientGroup.isQuotientMap_mk Z).continuousOn_isOpen_iff hQ).mpr
    rw [show (QuotientGroup.mk : L → L ⧸ Z) ⁻¹' Q = U from hpre,
      continuousOn_iff_continuous_domRestrict]
    let R : Set E := {t | IsRegularElliptic (p t)}
    let j : U → R := fun t => ⟨t.val.val, t.property⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hlocalρ :=
      (isLocallyConstant_of_hasCharacterValue (fun t : R => hΘρ t t.property)).continuous.comp hj
    have hlocalπ :=
      (isLocallyConstant_of_hasCharacterValue (fun t : R => hΘπ t t.property)).continuous.comp hj
    have hfun : U.domRestrict (f ∘ q) = fun t : U =>
        (T.integrationWeight ⟨p t.val.val, t.val.property⟩ : ℂ) *
          Θρ t.val.val * star (Θπ t.val.val) := by
      funext t
      exact (ellipticTorusCharacterProduct_mk p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ t.val).trans
        (ite_eq_left t.property)
    rw [hfun]
    have hweight : Continuous (fun t : U =>
        (T.integrationWeight ⟨p t.val.val, t.val.property⟩ : ℂ)) :=
      Complex.continuous_ofReal.comp <|
        ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
          (continuous_weylDiscriminant.comp
            (hcont.comp (continuous_subtype_val.comp continuous_subtype_val)))).div_const _
    exact (hweight.mul hlocalρ).mul hlocalπ.star
  have hpiece : Q.piecewise f (fun _ => 0) = f := by
    funext y
    induction y using QuotientGroup.induction_on with
    | H t =>
      change Q.piecewise f (fun _ => 0) (q t) = f (q t)
      by_cases ht : t ∈ U
      · exact Set.piecewise_eq_of_mem Q f _ ⟨t, ht, rfl⟩
      · have htq : q t ∉ Q := fun h => ht (show t ∈ U from hpre ▸ h)
        rw [Set.piecewise_eq_of_notMem Q f _ htq]
        exact ((ellipticTorusCharacterProduct_mk p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ t).trans
          (ite_eq_right ht)).symm
  change Measurable f
  rw [← hpiece]
  exact hf.measurable_piecewise continuousOn_const hQ.measurableSet

end CharacterProduct

section Genuine

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r : ℕ} {A : Type uA} [CommGroup A]
  {G : CentralTwoCocycle (GeneralLinear r F) A}
  [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
  [T2Space G.Extension] [LocallyCompactSpace G.Extension] [TotallyDisconnectedSpace G.Extension]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G.Extension V}
  {hρ : IsAdmissible ρ}

/-- A genuine local character value vanishes if an element has a larger projected
centralizer than its actual centralizer. -/
theorem hasCharacterValue_eq_zero_of_not_good (ε : FaithfulCoefficientCharacter A)
    (hgen : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v)
    {t : G.Extension} {b : ℂ} (hb : HasCharacterValue ρ hρ t b)
    (ht : ¬ IsGoodCoverElement (projection G) t) : b = 0 := by
  classical
  by_contra hb0
  apply ht
  intro x hx
  let z := x * t * x⁻¹ * t⁻¹
  have hz : z ∈ (projection G).ker := by
    change projection G (x * t * x⁻¹ * t⁻¹) = 1
    simp only [map_mul, map_inv, hx.eq]
    group
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hz
  obtain ⟨a, ha⟩ : ∃ a : A, inl G a = z := hz
  have heq : x * t * x⁻¹ = inl G a * t := by rw [ha]; simp [z, mul_assoc]
  have hconj := hb.conjugate x⁻¹
  rw [inv_inv, heq] at hconj
  have hmul := hconj.unique (hasCharacterValue_mul_left_of_scalar hb (hgen a))
  have hε : ε.val a = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ hb0
    simpa using hmul.symm
  have ha1 : a = 1 := ε.property (hε.trans (map_one ε.val).symm)
  rw [ha1, map_one, one_mul] at heq
  simpa [Commute, SemiconjBy, mul_assoc] using congrArg (· * x) heq

end Genuine

section GoodRegularFormula

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ} {A : Type uA} [CommGroup A]
  {G : CentralTwoCocycle (GeneralLinear r F) A}
  [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
  [T2Space G.Extension] [LocallyCompactSpace G.Extension] [TotallyDisconnectedSpace G.Extension]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G.Extension V} {π : Representation ℂ G.Extension W}
  {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}

open Classical in
/-- On an elliptic torus the descended product is given by the good regular cutoff. -/
theorem ellipticTorusCharacterProduct_mk_good_regular
    (hr : 0 < r) (T : WeylTorus F r)
    (hT : ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val)
    (ε : FaithfulCoefficientCharacter A)
    (hgen : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v)
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (Θρ Θπ : G.Extension → ℂ)
    (hΘρ : ∀ t, IsRegularElliptic (projection G t) → HasCharacterValue ρ hρ t (Θρ t))
    (hΘπ : ∀ t, IsRegularElliptic (projection G t) → HasCharacterValue π hπ t (Θπ t))
    (t : T.val.comap (projection G)) :
    ellipticTorusCharacterProduct (projection G) (projection_surjective G)
        T cρ cπ hc Θρ Θπ hΘρ hΘπ (QuotientGroup.mk t) =
      if IsRegularSemisimple (projection G t.val) ∧ IsGoodCoverElement (projection G) t.val then
        (T.integrationWeight ⟨projection G t.val, t.property⟩ : ℂ) *
          Θρ t.val * star (Θπ t.val)
      else 0 := by
  obtain ⟨g, hg, hC⟩ := hT
  have hmem : projection G t.val ∈ glCentralizer g := by
    rw [hC]
    exact t.property
  have hreg : IsRegularSemisimple (projection G t.val) ↔
      IsRegularElliptic (projection G t.val) :=
    ⟨fun h => isRegularElliptic_of_regular_mem_centralizer hr hg h hmem, And.left⟩
  rw [ellipticTorusCharacterProduct_mk, hreg]
  by_cases hell : IsRegularElliptic (projection G t.val)
  · rw [ite_eq_left hell]
    by_cases hgood : IsGoodCoverElement (projection G) t.val
    · rw [ite_eq_left ⟨hell, hgood⟩]
    · rw [ite_eq_right (fun h => hgood h.2),
        hasCharacterValue_eq_zero_of_not_good ε hgen (hΘρ t.val hell) hgood, mul_zero, zero_mul]
  · rw [ite_eq_right hell, ite_eq_right (fun h => hell h.1)]

end GoodRegularFormula

end Langlands.KazhdanPatterson
