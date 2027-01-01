import Langlands.Endoscopy.Cover.Levi.QuadraticPoints
import Langlands.Endoscopy.Cover.Levi.QuadraticRootsProof
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.GroupScheme.Torus.WeilRestrictionRationalCharacters
import Langlands.GroupScheme.Lie.RootOrbitCharacterDescent
import Langlands.Endoscopy.EllipticSL2.GeometricCoordinates
import Langlands.GroupScheme.Reductive.PerfectFieldSemisimpleRadicalProof
import Langlands.GroupScheme.Derived.CommutativeTriviality
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.SpecialLinearPointTopology
import Langlands.Endoscopy.Cover.DoubleCoverProof
import Langlands.Endoscopy.Cover.SL2Proof
import Langlands.Endoscopy.Cover.QuadraticSign
import Langlands.Endoscopy.EllipticSL2.LocalProof
import Langlands.Endoscopy.EllipticSL2.RealCircle
import Langlands.AlgebraicGeometry.PointTopology.CompleteHenselianValuedFieldProof

/-! # The signed pullback and its section for the quadratic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj QuadraticAlgebra TensorProduct

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2 TransferFactor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
attribute [local instance] affineCommGroup affineTopology

section Evaluation
open GaloisPointComparison WeilGm Langlands.Algebra.SeparableTensor
variable {F : Type} [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
local notation "E" => Extension d
local notation "S" => schemeTorus d
local notation "A" => CommRingCat.of F
local notation "W" => WeilGm.commGroupScheme A E
local notation "R" => CommAlgCat.of F F
local notation "τ" => AlgHom.id F E

private theorem eval_weil (x : rationalPoints (W).toGrp) :
    Lie.characterValue ((separableEmbeddingCharacterEquiv F E E (Normal.splits inferInstance)).symm
      (Pi.single τ 1)) (rationalBaseChangePoint F E W (rationalCoeffEquiv F (W).toGrp x)) =
      rationalUnitsEquiv F E x := by
  apply Units.ext
  rw [← rationalCharacterEval_baseChangedCharacter,
    rationalCharacterEval_extend_eq_prod F E E (embeddingEvaluationStatement F E E
      (Normal.splits inferInstance))]
  change ((∏ υ : E →ₐ[F] E, Units.map υ.toMonoidHom (rationalUnitsEquiv F E x) ^
    (separableEmbeddingCharacterEquiv F E E (Normal.splits inferInstance)
      ((separableEmbeddingCharacterEquiv F E E (Normal.splits inferInstance)).symm
        (Pi.single τ 1))) υ : Eˣ) : E) = _
  simp only [AddEquiv.apply_symm_apply]
  rw [Finset.prod_eq_single τ]
  · rw [Pi.single_eq_same, zpow_one]
    rfl
  · intro υ _ h
    rw [Pi.single_eq_of_ne h, zpow_zero]
  · simp

private theorem eval_affine (y : Lie.AffinePoints (W).toGrp F) :
    Lie.characterValue ((separableEmbeddingCharacterEquiv F E E (Normal.splits inferInstance)).symm
      (Pi.single τ 1)) (rationalBaseChangePoint F E W y) =
    (Units.mapEquiv (Algebra.TensorProduct.rid F E E).toMulEquiv)
    (affineUnitsEquiv A E R y) := by
  let e := rationalCoeffEquiv F (W).toGrp
  have h := eval_weil d (e.symm y)
  change Lie.characterValue _ (rationalBaseChangePoint F E W (e (e.symm y))) =
    (Units.mapEquiv (Algebra.TensorProduct.rid F E E).toMulEquiv)
      (affineUnitsEquiv A E R (e (e.symm y))) at h
  rwa [MulEquiv.apply_symm_apply] at h

omit [CharZero F] [Fact (¬ IsSquare d)] in
private theorem coord_rid (t : Lie.AffinePoints (S).toGrp F) :
    Algebra.TensorProduct.rid F E E (affineUnitsEquiv A E R
      (affinePointsTarget (normOne A E) (normOneι A E) R t)).val =
      (coordinate d t).val.val := by
  rw [affineTensor_expand (d := d) (K := F), map_add]
  change _ = (affineTorusEquiv d R t).val.val
  generalize (affineTorusEquiv d R t).val.val = z
  ext <;> simp [Algebra.TensorProduct.rid_tmul, Algebra.smul_def]

private theorem restrict_value (k K : Type) [Field k] [Field K] [Algebra k K]
    {T U : CommGroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ U)
    (χ : splitCharacters k K U) (t : Lie.AffinePoints T.toGrp k) :
    pointValues k K T t (.ofAdd (characterLattice.precompose
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).map f) χ)) =
      Lie.characterValue χ (rationalBaseChangePoint k K U
        (t ≫ (CommGroupScheme.groupHom f).hom.hom)) := by
  rw [RationalCocharacterLift.rationalBaseChangePoint_comp]
  exact Lie.characterValue_comp ((CommGroupScheme.baseChange (algebraBaseMap k K)).map f)
    χ (rationalBaseChangePoint k K T t)

theorem primitive_value (t : Lie.AffinePoints (S).toGrp F) :
    pointValues F E S t (.ofAdd (primitive d)) = (coordinate d t).val := by
  let f := normOneιHom A E
  let χ := (separableEmbeddingCharacterEquiv F E E (Normal.splits inferInstance)).symm
    (Pi.single τ 1)
  have h := restrict_value F E f χ t
  have h' := eval_affine d (t ≫ (CommGroupScheme.groupHom f).hom.hom)
  exact (h.trans h').trans (Units.ext (coord_rid d t))

end Evaluation

open _root_.Topology

section Identity
variable {k : Type} [Field k] (T : CommGroupScheme (Spec (CommRingCat.of k)))

theorem identity_abelianization (h : IsTorus T.toGrp) :
    IsLeviAbelianization (A := T) (𝟙 T.toGrp) := by
  have := h.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsCommMonObj T.toGrp.X := T.comm
  refine ⟨h, ?_⟩
  rw [derivedSubgroup_eq_bot_of_isCommMonObj]
  exact PerfectFieldSemisimpleRadical.isFppfQuotient_id T.toGrp

theorem identity_maximal (h : IsTorus T.toGrp) : IsMaximalTorus (T := T) (𝟙 T.toGrp) := by
  refine ⟨h, (inferInstance : IsClosedImmersion (𝟙 T.toGrp.X.left)), ?_⟩
  intro U i f _ hi hf
  have := hi.mono_overHom
  refine ⟨i, hf, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  change ((i ≫ f) ≫ i).hom.hom = (𝟙 U.toGrp ≫ i).hom.hom
  rw [Category.assoc, hf, Category.comp_id, Category.id_comp]

end Identity

section Roots
variable {F : Type} [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
local notation "E" => Extension d
local notation "S" => schemeTorus d
local notation "D" => datum d
local notation "P" => Lie.AffinePoints (CommGroupScheme.toGrp S) F

/-- Choose the coordinate corresponding to the root at hand. -/
def signedUnit (r : Root d) (t : P) : (E)ˣ :=
  if (D).label r = (2 : ℤ) • primitive d then (coordinate d t).val else (coordinate d t).val⁻¹

theorem positive_exists : ∃ r, (D).label r = (2 : ℤ) • primitive d := by
  refine ⟨⟨(2 : ℤ) • primitive d, (mem_roots_iff d _).mpr (.inl ?_)⟩, rfl⟩
  simp [character_primitive]

theorem root_value (r : Root d) (t : P) : (D).value r t = signedUnit d r t ^ 2 := by
  have hp : (D).label r = (2 : ℤ) • primitive d ∨ (D).label r = (2 : ℤ) • (-primitive d) := by
    rcases (mem_roots_iff d r.val).mp r.property with h | h
    · left
      apply (character d).injective
      exact h.trans (by simp [character_primitive])
    · right
      apply (character d).injective
      exact h.trans (by simp [character_primitive])
  change pointValues F E S t (.ofAdd ((D).label r)) = _
  unfold signedUnit
  split
  · rename_i h
    rw [h, two_zsmul, ofAdd_add, map_mul, primitive_value, pow_two]
  · rename_i h
    rw [hp.resolve_left h, two_zsmul, ofAdd_add, ofAdd_neg, map_mul, map_inv, primitive_value,
      pow_two]

theorem orbit_square (r : Root d) (t : P) :
    signedUnit d r t ∈ (D).fieldUnits r ∧
      (D).orbitMap r (signedUnit d r t) = (D).value r t := by
  constructor
  · intro σ hσ
    by_cases h : σ = 1
    · subst σ
      rfl
    exact ((D).free r ((act_neg d σ h r).symm.trans hσ)).elim
  obtain ⟨σ, hσ⟩ := exists_galois_ne d
  have hr : (D).Symmetric r := ⟨σ, act_neg d σ hσ r⟩
  have hn : hr.choose ≠ 1 := by
    intro h
    have hh := hr.choose_spec
    rw [h, map_one] at hh
    exact (D).free r hh.symm
  have hv := isRationalPoint_pointValues F E S t hr.choose (primitive d)
  rw [galois_neg d _ hn, ofAdd_neg, map_inv, primitive_value] at hv
  have hinv : Units.map (hr.choose : E →* E) (coordinate d t).val = (coordinate d t).val⁻¹ :=
    Units.ext hv.symm
  rw [CoverDatum.orbitMap, dite_eq_left hr, root_value, pow_two]
  change signedUnit d r t / Units.map (hr.choose : E →* E) (signedUnit d r t) = _
  unfold signedUnit
  split <;> simp only [map_inv, hinv, div_eq_mul_inv, inv_inv]

end Roots

section Topology
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
  (d : F) [Fact (¬ IsSquare d)]
local notation "E" => Extension d
local notation "S" => schemeTorus d
local notation "D" => datum d
local notation "P" => Lie.AffinePoints (CommGroupScheme.toGrp S) F
local notation "R" => CommAlgCat.of F F

attribute [local instance] slAffine torusAffine

omit [ProperSpace F] in
theorem coordinate_homeomorph : IsHomeomorph (coordinate d) := by
  let G := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  have h : IsClosedImmersion (schemeEmbed d).hom.hom.left := (scheme F d).2.2.1.2.1
  have he := GroupScheme.isEmbedding_affinePointsTarget (S).toGrp G R (schemeEmbed d)
  let : TopologicalSpace (G.affinePoints R) := affinePointsTopologicalSpace G R
  have hm := (SpecialLinear.affinePointsHomeomorph (Fin 2) (CommRingCat.of F) R).toHomeomorph.isEmbedding.comp he
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨(embed_isEmbedding d).of_comp_iff.mp ?_,
    (coordinate d).surjective⟩
  convert hm using 1
  exact funext fun x => (affinePointsEquiv_schemeEmbed d R x).symm

/-- A homomorphic choice of representatives, before imposing the sign relations. -/
def signedLift : (P) →ₜ* (D).SignedLift where
  toFun t := (1, ⟨(t, fun O => signedUnit d O.out t), fun O => orbit_square d O.out t⟩)
  map_one' := by
    refine Prod.ext rfl (Subtype.ext (Prod.ext rfl (funext fun O => ?_)))
    change signedUnit d O.out 1 = 1
    simp [signedUnit]
  map_mul' x y := by
    refine Prod.ext (one_mul 1).symm (Subtype.ext (Prod.ext rfl (funext fun O => ?_)))
    change signedUnit d O.out (x * y) = signedUnit d O.out x * signedUnit d O.out y
    unfold signedUnit
    split <;> simp [mul_comm]
  continuous_toFun := by
    refine continuous_const.prodMk ((continuous_id.prodMk (continuous_pi fun O => ?_)).subtype_mk _)
    have h : Continuous (fun t : P => (coordinate d t).val) :=
      (torus_val_continuous d).comp (coordinate_homeomorph d).continuous
    change Continuous (fun t : P => signedUnit d O.out t)
    unfold signedUnit
    split_ifs
    · exact h
    · exact h.inv

end Topology

section LocalFields
open Langlands.AlgebraicGeometry.PointTopology Langlands.LocalClassField
open scoped ValuativeRel
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
  (d : F) [Fact (¬ IsSquare d)]
local notation "E" => Extension d
local notation "S" => schemeTorus d

/-- Extend the absolute value, and use uniqueness of the finite-dimensional
vector space topology to return to the quadratic algebra coordinates. -/
theorem is_double_cover : (datum d).IsDoubleCover := by
  obtain ⟨v, hv, -⟩ := completeHenselianValuedField F E
  let : NormedField E := v.toNormedField
  let : NormedAlgebra F E := {
    norm_smul_le := fun r x => by
      change v (r • x) ≤ ‖r‖ * v x
      rw [Algebra.smul_def, map_mul, hv] }
  let : TopologicalSpace E := (inferInstance : NormedField E).toUniformSpace.toTopologicalSpace
  have ht : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  have he : (inferInstance : NormedField E).toUniformSpace.toTopologicalSpace =
      extensionTopology d := ht.eq_moduleTopology'
  rw [← he]
  exact doubleCover F E S (scheme F d).2.2.1.1 (split d) (Root d) (datum d)

private theorem real_index {k : Type} [Field k] [CharZero k] [IsRealClosed k]
    [LinearOrder k] [IsStrictOrderedRing k] (a : k) [Fact (¬ IsSquare a)] :
    (Units.map (Algebra.norm k («S» := Extension a))).range.index = 2 := by
  suffices (Units.map (Algebra.norm k («S» := Extension a))).range = Units.posSubgroup k by
    rw [this, Units.index_posSubgroup]
  have ha : a < 0 := lt_of_not_ge (mt IsSquare.of_nonneg Fact.out)
  ext t
  rw [Units.mem_posSubgroup]
  constructor
  · rintro ⟨w, rfl⟩
    refine lt_of_le_of_ne ?_ (Ne.symm (Units.ne_zero _))
    rw [Units.coe_map, algebra_norm_quadraticAlgebra]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)).trans (sq_nonneg _))
  · intro ht
    obtain ⟨x, hx⟩ := IsSquare.of_nonneg ht.le
    have hx0 : x ≠ 0 := fun h => t.ne_zero (by simp [hx, h])
    have hw : (⟨x, 0⟩ : Extension a) ≠ 0 := fun h => hx0 (congrArg QuadraticAlgebra.re h)
    refine ⟨Units.mk0 _ hw, Units.ext ?_⟩
    rw [Units.coe_map, Units.val_mk0, algebra_norm_quadraticAlgebra]
    simpa [sq] using hx.symm

theorem local_classes : LocalClasses d := by
  apply localClasses_of_index
  by_cases h : IsUltrametricDist F
  · let := ValuativeRel.ofValuation (NormedField.valuation (K := F))
    let : (NormedField.valuation (K := F)).Compatible := Valuation.Compatible.ofValuation _
    let := NormedField.toValued (K := F)
    let : IsValuativeTopology F :=
      IsValuativeTopology.of_mem_nhds_zero_iff_vle (NormedField.valuation (K := F))
        (fun {s} => Valued.mem_nhds_zero)
    let : ValuativeRel.IsNontrivial F :=
      (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := F))).mpr inferInstance
    have : IsNonarchimedeanLocalField F := {}
    exact index_range_norm_eq_two (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  obtain ⟨σ, _, _, _, _, hc | ⟨hr, hc⟩⟩ := HenselianArchimedean.exists_of_isHenselianValuedField h
    (completeHenselianValuedField F)
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq d (n := 2) (by decide)
    exact (Fact.out (p := ¬ IsSquare d) ⟨x, by rw [← hx, pow_two]⟩).elim
  · let ρ : F →+* ℝ := {
      toFun x := (σ x).re
      map_zero' := by simp
      map_one' := by simp
      map_add' := by simp
      map_mul' := by simp [Complex.mul_re, hr] }
    let : LinearOrder F := LinearOrder.lift' ρ ρ.injective
    let : IsStrictOrderedRing F := Function.Injective.isStrictOrderedRing ρ (map_zero ρ)
      (map_one ρ) (map_add ρ) (map_mul ρ) Iff.rfl Iff.rfl
    exact real_index d

end LocalFields

section Pullback
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {I : Type} [Finite I]
    [TopologicalSpace k] [TopologicalSpace K] (D : CoverDatum k K T I)

omit [TopologicalSpace k] in
private theorem quotient_id (t : ReductivePoints k T.toGrp) :
    leviQuotient (T := T) (𝟙 T.toGrp) t = t := by
  let x : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k k)) ⟶ T.toGrp.X := t
  exact Category.comp_id x

/-- The pullback along the identity is the graph of the projection. -/
def graph (h : D.IsDoubleCover) : D.LeviCover (𝟙 T.toGrp) ≃ₜ* D.DoubleCover where
  toFun := D.leviToTorus (𝟙 T.toGrp)
  map_mul' := map_mul _
  invFun x := ⟨(x, D.projection x), (quotient_id (T := T) (D.projection x)).symm⟩
  left_inv x := Subtype.ext (Prod.ext rfl
    (Eq.trans (show D.projection x.val.1 = leviQuotient (T := T) (𝟙 T.toGrp) x.val.2 from x.property)
      (quotient_id (T := T) x.val.2)))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk h.2.2.2.2.2.1.isOpenQuotientMap.continuous).subtype_mk _

end Pullback

/-- In a split exact sequence the product coordinates are unique. Compactness
of the factors makes the resulting group isomorphism a homeomorphism. -/
private theorem section_coordinates {A B C Z : Type} [CommGroup A] [CommGroup B] [CommGroup C]
    [CommGroup Z] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace Z] [CompactSpace C] [T2Space B] [IsTopologicalGroup B]
    (i : A →* B) (p : B →* Z) (h : TopologicalGroup.IsSES i p)
    (s : Z →ₜ* B) (hs : ∀ z, p (s z) = z) (e : Z ≃ₜ* C) [CompactSpace A] :
    ∃ c : B ≃ₜ* C × A, (∀ b, (c b).1 = e (p b)) ∧
      (∀ a, c (i a) = (1, a)) ∧ ∀ z, c (s z) = (e z, 1) := by
  let f : C × A →* B := {
    toFun x := s (e.symm x.1) * i x.2
    map_one' := by simp
    map_mul' x y := by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _ }
  have hf (x : C × A) : p (f x) = e.symm x.1 := by
    change p (s (e.symm x.1) * i x.2) = _
    rw [map_mul, hs, (h.mulExact (i x.2)).mpr ⟨x.2, rfl⟩, mul_one]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ he
      have hxy : x = y := e.symm.injective ((hf _).symm.trans ((congrArg p he).trans (hf _)))
      subst y
      exact Prod.ext rfl (h.isClosedEmbedding.injective (mul_left_cancel
        (show s (e.symm x) * i a = s (e.symm x) * i b from he)))
    · intro b
      obtain ⟨a, ha⟩ := (h.mulExact (b / s (p b))).mp (by rw [map_div, hs, div_self'])
      refine ⟨(e (p b), a), ?_⟩
      change s (e.symm (e (p b))) * i a = b
      rw [e.symm_apply_apply, ha, mul_comm, div_mul_cancel]
  let m := MulEquiv.ofBijective f hb
  have hc : Continuous m :=
    (s.continuous.comp (e.symm.continuous.comp continuous_fst)).mul
      (h.isClosedEmbedding.continuous.comp continuous_snd)
  let g : C × A ≃ₜ* B := {
    toMulEquiv := m
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := m.toEquiv) hc }
  refine ⟨g.symm, ?_, ?_, ?_⟩
  · intro b
    have hp : p (g (g.symm b)) = e.symm (g.symm b).1 := hf _
    rw [g.apply_symm_apply] at hp
    rw [hp, e.apply_symm_apply]
  · intro a
    apply g.injective
    rw [g.apply_symm_apply]
    change i a = s (e.symm 1) * i a
    rw [map_one, map_one, one_mul]
  · intro z
    apply g.injective
    rw [g.apply_symm_apply]
    change s z = s (e.symm (e z)) * i 1
    rw [e.symm_apply_apply, map_one, mul_one]

section Comparison
open EndoscopicSL2 (splitCoordinates coverCoordinates coordinates_inclusion coordinates_section
  coordinates_fst coverInclusion)
attribute [local instance] torus_isTopologicalGroup torus_t2 torus_compact
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
  (d : F) [Fact (¬ IsSquare d)]
local notation "S" => schemeTorus d
local notation "D" => datum d
local notation "P" => Lie.AffinePoints (CommGroupScheme.toGrp S) F
local notation "q" => 𝟙 (CommGroupScheme.toGrp S)

/-- The section of the torus double cover represented by the signed tuple. -/
def torusSection : (P) →ₜ* (D).DoubleCover :=
  ⟨(D).toCover.comp (signedLift d).toMonoidHom,
    (show Continuous (D).toCover from QuotientGroup.continuous_mk).comp (signedLift d).continuous⟩

theorem section_projection (t : P) : (D).projection (torusSection d t) = t := rfl

/-- Comparison normalized by the distinguished sections and by the identity on signs. -/
theorem compare_root (h : (D).IsDoubleCover) (hl : LocalClasses d) :
    ∃ c : (D).DoubleCover ≃ₜ* rootCover d,
      (∀ x, rootProjection d (c x) = coordinate d ((D).projection x)) ∧
      (∀ a, c ((D).inl a) = coverInclusion hl a) ∧
      ∀ t, c (torusSection d t) = rootSection d (coordinate d t) := by
  let e : (P) ≃ₜ* Torus d := {
    toMulEquiv := coordinate d
    continuous_toFun := (coordinate_homeomorph d).continuous
    continuous_invFun := ((coordinate d).toEquiv.isHomeomorph_iff.mp (coordinate_homeomorph d)).2 }
  have := h.2.2.1
  have := h.2.2.2.1
  obtain ⟨c, hc, hi, hs⟩ := section_coordinates (D).inl (D).projection h.2.2.2.2.2.1
    (torusSection d) (section_projection d) e
  let b := splitCoordinates hl
  refine ⟨c.trans b.symm, ?_, ?_, ?_⟩
  · intro x
    rw [← coordinates_fst hl]
    change (b (b.symm (c x))).1 = _
    rw [b.apply_symm_apply]
    exact hc x
  · intro a
    apply b.injective
    change b (b.symm (c ((D).inl a))) = _
    rw [b.apply_symm_apply, hi]
    exact (coordinates_inclusion hl a).symm
  · intro t
    apply b.injective
    change b (b.symm (c (torusSection d t))) = _
    rw [b.apply_symm_apply, hs]
    exact (coordinates_section hl _).symm

theorem point_comparison : PointComparison d := by
  have ht := (scheme F d).2.2.1.1
  have h := is_double_cover d
  have hl := local_classes d
  obtain ⟨c, hc, hi, hs⟩ := compare_root d h hl
  let e := graph (datum d) h
  let s : (P) →ₜ* (D).LeviCover q :=
    ⟨e.symm.toMulEquiv.toMonoidHom.comp (torusSection d).toMonoidHom,
      e.symm.continuous.comp (torusSection d).continuous⟩
  have he (t : P) : e (s t) = torusSection d t := e.apply_symm_apply _
  refine ⟨identity_abelianization S ht, identity_maximal S ht, ?_, coordinate_homeomorph d,
    primitive_value d, positive_exists d, root_value d, h, e, signedLift d, s, hl, c,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, he,
    fun _ => rfl, hc, hi, fun t => (congrArg c (he t)).trans (hs t)⟩
  unfold leviTorusMap
  rw [Category.id_comp]
  rfl

theorem local_example : LocalExample d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := geometry F d
  exact ⟨h₁, h₂, h₃, h₄, h₅, point_comparison d⟩

end Comparison

/-- Evaluation at the sole coordinate of the circle model. -/
def circleCoordinate : (Unit → Circle) ≃ₜ* Circle where
  toFun z := z ()
  invFun z _ := z
  map_mul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_apply ()
  continuous_invFun := continuous_pi fun _ => continuous_id

theorem padic_nonsquare (p : ℕ) [Fact p.Prime] : ¬ IsSquare (p : ℚ_[p]) := by
  rintro ⟨x, hx⟩
  have h := Padic.valuation_p (p := p)
  rw [hx, ← pow_two, Padic.valuation_pow] at h
  omega

theorem localCovers : LocalCoversStatement := by
  refine ⟨fun _ _ _ _ a _ => local_example a, ?_, ?_⟩
  · have h : Fact (¬ IsSquare (-1 : ℝ)) := ⟨by rw [Real.isSquare_iff]; norm_num⟩
    exact ⟨h, local_example _, ⟨(realTorusCircle _).trans circleCoordinate⟩⟩
  · intro p _
    have h : Fact (¬ IsSquare (p : ℚ_[p])) := ⟨padic_nonsquare p⟩
    exact ⟨h, local_example _⟩

end Langlands.Endoscopy.Cover.QuadraticLevi
