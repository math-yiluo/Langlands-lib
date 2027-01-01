import Langlands.Endoscopy.Cover.Levi.QuadraticRoots
import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.QuadraticProof
import Langlands.Endoscopy.Data.SL2RootCriterion
import Langlands.Endoscopy.LocalDuality.QuadraticCharacter
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # Computing the roots of the quadratic torus in SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2 TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] slAffine torusAffine

variable {F : Type u} [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]

local notation "E" => Extension d
local notation "S" => schemeTorus d
local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F E)) S
local notation "Y" => cocharacterLattice U
local notation "X" => splitCharacters F E S
local notation "R" => rootFinset (T := S) E (schemeEmbed d)
local notation "τ" => AlgHom.id F E
local notation "coord" => WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E E
  (Normal.splits inferInstance)

private theorem embeddings_pair {υ : E →ₐ[F] E} (h : υ ≠ τ) :
    ({υ, τ} : Finset (E →ₐ[F] E)) = Finset.univ := by
  have hc := (WeilGm.separableEmbedding_card F E E (Normal.splits inferInstance)).trans
    (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  exact Finset.eq_univ_of_card _ (by simp [h, hc])

private theorem other_coordinate {υ : E →ₐ[F] E} (h : υ ≠ τ) (y : Y) :
    (coord y).val υ = -(coord y).val τ := by
  have hz : (∑ j, (coord y).val j) = 0 := (coord y).property
  rw [← embeddings_pair d h, Finset.sum_pair h] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Projection of the sum-zero lattice onto the identity coordinate. -/
def cocharacter : Y ≃+ ℤ :=
  let p : Y →+ ℤ := {
    toFun y := (coord y).val τ
    map_zero' := by rw [AddEquiv.map_zero]; rfl
    map_add' x y := by rw [AddEquiv.map_add]; rfl }
  AddEquiv.ofBijective p (by
    constructor
    · intro x y hxy
      change (coord x).val τ = (coord y).val τ at hxy
      apply (coord).injective
      apply Subtype.ext
      funext υ
      by_cases hυ : υ = τ
      · exact hυ.symm ▸ hxy
      · rw [other_coordinate d hυ, other_coordinate d hυ y, hxy]
    · intro n
      have : Nontrivial (E →ₐ[F] E) := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [WeilGm.separableEmbedding_card F E E (Normal.splits inferInstance),
          Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
      obtain ⟨υ, hυ⟩ := exists_ne τ
      let m : (WeilGm.embeddingCoordinateSum F E E).ker :=
        ⟨fun j => if j = τ then n else -n, by
          change (∑ j, if j = τ then n else -n) = 0
          rw [← embeddings_pair d hυ, Finset.sum_pair hυ]
          simp [hυ]⟩
      refine ⟨(coord).symm m, ?_⟩
      change (coord ((coord).symm m)).val τ = n
      rw [AddEquiv.apply_symm_apply]
      simp [m])

/-- The character coordinate dual to the primitive cocharacter. -/
def character : X ≃+ ℤ := by
  letI := WeilGm.normOne_latticePairing_isPerfPair F E E (Normal.splits inferInstance)
  exact ((latticePairing U).toPerfPair.trans
    ((cocharacter d).toIntLinearEquiv.symm.dualMap.trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toAddEquiv

theorem character_apply (χ : X) :
    character d χ = latticePairing U χ ((cocharacter d).symm 1) := rfl

theorem character_primitive : character d (primitive d) = 1 := by
  rw [character_apply, primitive, WeilGm.normOneEmbeddingCharacterRestriction_pairing]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact (cocharacter d).apply_symm_apply 1

theorem exists_galois_ne : ∃ σ : E ≃ₐ[F] E, σ ≠ 1 := by
  have : Nontrivial (E ≃ₐ[F] E) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  exact exists_ne 1

theorem galois_neg (σ : E ≃ₐ[F] E) (h : σ ≠ 1) (χ : X) :
    characterLattice.galoisRepresentation F E S σ χ = -χ := by
  have ha (y : Y) : cocharacterLattice.galoisRepresentation F E S σ⁻¹ y = -y := by
    apply (cocharacter d).injective
    rw [AddEquiv.map_neg]
    change (coord (cocharacterLattice.galoisRepresentation F E S σ⁻¹ y)).val τ =
      -(coord y).val τ
    rw [WeilGm.normOneSeparableEmbeddingCocharacterEquiv_galoisRepresentation]
    apply other_coordinate d (υ := σ.toAlgHom.comp τ) _ y
    intro he
    apply h
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun he x
  apply (character d).injective
  rw [character_apply, character_apply, ← inv_inv σ, ← latticePairing_galoisRepresentation_right,
    ha, map_neg, map_neg, LinearMap.neg_apply]

/-- Conjugation within a commutative group scheme gives singleton Weyl orbits. -/
theorem weyl_orbit_id {B : Scheme.{u}} (T : CommGroupScheme B) (χ : characterLattice T) :
    Set.range (fun w : weylImage (T := T) (𝟙 T.toGrp) => w.val χ) = {χ} := by
  ext x
  constructor
  · rintro ⟨⟨w, n, rfl⟩, rfl⟩
    have hn : IsNormalizingPoint (T := T) (𝟙 T.toGrp) n (Iso.refl T) := by
      rw [isNormalizingPoint_refl_iff, SplitExistence.innerIso_hom_eq_id_of_comm, Category.comp_id]
    change weylAction (T := T) (𝟙 T.toGrp) n χ = χ
    rw [weylAction_eq _ hn, Iso.refl_inv, Category.id_comp]
  · rintro (rfl : x = χ)
    exact ⟨1, rfl⟩


omit [CharZero F] in
/-- The same calculation in the base-change convention of `leviWeylGroup`. -/
theorem leviWeyl_orbit (hj : IsMaximalTorus (T := S) (𝟙 (S).toGrp)) (χ : X) :
    Set.range (fun w : leviWeylGroup E hj => w.val χ) = {χ} := by
  have h (i : (U).toGrp ⟶ (U).toGrp) [Mono i.hom.hom.left] (hi : i = 𝟙 (U).toGrp) :
      Set.range (fun w : weylImage (T := U) i => w.val χ) = {χ} := by
    subst i
    exact weyl_orbit_id U χ
  exact @h _ (hj.2.1.baseChange (algebraBaseMap F E)).mono (CategoryTheory.Functor.map_id _ _)

theorem complementary_roots : leviComplement («S» := S) E (schemeEmbed d) (𝟙 (S).toGrp) = R := by
  have hs := split d
  have hzero : rootSet (T := S) E (𝟙 (S).toGrp) = ∅ := by
    let : Smooth ((GroupScheme.baseChange (algebraBaseMap F E)).obj (S).toGrp).X.hom := hs.smooth
    let : IsCommMonObj ((GroupScheme.baseChange (algebraBaseMap F E)).obj (S).toGrp).X := (U).comm
    exact roots_eq_empty_of_isCommMonObj hs _
  simp [leviComplement, rootFinset, hzero]

private theorem indices_nonempty {J : Type u} [Finite J] (P : RootDatum J X Y)
    (hspan : P.corootSpan ℤ = ⊤) : Nonempty J := by
  by_contra! he
  have h : (cocharacter d).symm 1 ∈ P.corootSpan ℤ := by rw [hspan]; trivial
  change (cocharacter d).symm 1 ∈ Submodule.span ℤ (Set.range P.coroot) at h
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
  have hc := congrArg (cocharacter d) h
  rw [AddEquiv.apply_symm_apply, AddEquiv.map_zero] at hc
  exact one_ne_zero hc

private theorem root_weight {J : Type u} [Finite J] (P : RootDatum J X Y) [P.IsReduced]
    (hpair : P.toLinearMap = latticePairing U) (hspan : P.corootSpan ℤ = ⊤) (j : J) :
    character d (P.root j) = 2 ∨ character d (P.root j) = -2 := by
  obtain ⟨n, hn⟩ := Data.SL2EllipticTorus.coroot_generates_of_rankOne P (cocharacter d)
    hspan j ((cocharacter d).symm 1)
  have h := congrArg (cocharacter d) hn
  rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id] at h
  rw [character_apply, ← hn, ← hpair, map_zsmul, P.root_coroot_two]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with hn' | hn' <;> simp [hn']

/-- The root weights are precisely the two signed doubles of the generator. -/
theorem mem_roots_iff (χ : X) : χ ∈ R ↔ character d χ = 2 ∨ character d χ = -2 := by
  have hsc := SpecialLinear.isSimplyConnected (Fin 2) F
  have hG := hsc.isSemisimple.isConnectedReductive
  let := hG.smooth
  have hm := (scheme F d).2.2.1
  have hi := (maximalTorusBaseChange F E _ _ _ hm.1 hm.2.1).mp hm
  have hsc' := isSimplyConnectedFieldExtension F E _ hsc
  have hG' := hsc'.isSemisimple.isConnectedReductive
  let := hG'.isAffineHom
  have hs : IsSplitTorus (U).toGrp := split d
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence E _ hG' U hs _ hi
  have hspan := splitSimplyConnectedCorootSpanIndependent E _ hsc' U hs _ hi J P hP hred
  have hmemb (x : X) : x ∈ R ↔ x ∈ Set.range P.root := by
    rw [hP.2.1]
    exact mem_rootFinset (roots_baseChange_finite hG (schemeEmbed d) hs)
  constructor
  · intro hx
    obtain ⟨j, rfl⟩ := (hmemb χ).mp hx
    exact root_weight d P hP.1 hspan j
  · intro hx
    obtain ⟨j⟩ := indices_nonempty d P hspan
    have h₁ := (hmemb (P.root j)).mpr ⟨j, rfl⟩
    have h₂ := (rootFinset_isGaloisRootSet hG hm hs).neg_mem _ h₁
    have hw := root_weight d P hP.1 hspan j
    have h : χ = P.root j ∨ χ = -P.root j := by
      rw [← (character d).injective.eq_iff (a := χ) (b := P.root j),
        ← (character d).injective.eq_iff (a := χ) (b := -P.root j), AddEquiv.map_neg]
      omega
    exact h.elim (fun he => he.symm ▸ h₁) (fun he => he.symm ▸ h₂)

theorem act_neg (σ : E ≃ₐ[F] E) (h : σ ≠ 1) (r : Root d) :
    (datum d).act σ r = (datum d).neg r := Subtype.ext (galois_neg d σ h r.val)

theorem signedRoots : SignedRootsStatement.{u} := by
  intro k _ _ a _
  obtain ⟨σ, hσ⟩ := exists_galois_ne a
  refine ⟨complementary_roots a, fun χ _ => weyl_orbit_id _ χ,
    ⟨character a, character_primitive a, mem_roots_iff a⟩, ⟨σ, hσ⟩,
    fun g hg => ⟨galois_neg a g hg, act_neg a g hg⟩,
    fun r => ⟨rfl, σ, act_neg a σ hσ r⟩, ?_⟩
  let r : Root a := ⟨(character a).symm 2, (mem_roots_iff a _).mpr
    (Or.inl ((character a).apply_symm_apply 2))⟩
  refine ⟨r, fun s => ?_⟩
  rcases (mem_roots_iff a _).mp s.property with h | h
  · left
    exact Subtype.ext ((character a).injective (h.trans ((character a).apply_symm_apply 2).symm))
  · right
    apply Subtype.ext
    apply (character a).injective
    change character a s.val = character a (-((character a).symm 2))
    rw [AddEquiv.map_neg, AddEquiv.apply_symm_apply, h]

end Langlands.Endoscopy.Cover.QuadraticLevi
