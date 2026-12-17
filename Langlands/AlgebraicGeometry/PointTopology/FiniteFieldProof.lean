import Langlands.AlgebraicGeometry.PointTopology.FiniteField
import Langlands.AlgebraicGeometry.PointTopology.SchemePoints
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import WeilConjectures.TraceFormula.FrobeniusFixedPointsEquiv

/-! # Frobenius descent and finite orbits of geometric points -/

open CategoryTheory AlgebraicGeometry FiniteField
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.AlgebraicGeometry.PointTopology

universe u

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A coefficient automorphism fixes a point precisely when it fixes every
coordinate in an affine open through which the point factors. -/
private theorem fixed_open_iff {L : Type u} [Field L] [Algebra k L]
    (U : X.left.Opens) [IsAffine (openOver k X U).left]
    (p : RingPoint k (openOver k X U) L) (γ : Gal(L/k)) :
    RingPoint.coefficientEquiv X γ (openPointMap k X L U p) = openPointMap k X L U p ↔
      ∀ a, γ (affineSchemePointEquiv k (openOver k X U) L p a) =
        affineSchemePointEquiv k (openOver k X U) L p a := by
  have h : RingPoint.coefficientEquiv X γ (openPointMap k X L U p) =
      openPointMap k X L U (p.changeRing γ.toAlgHom) :=
    (Category.assoc (ringTestMap k γ.toAlgHom) p (openOverι k X U)).symm
  rw [h, (openPointMap_injective k X L U).eq_iff,
    ← (affineSchemePointEquiv k (openOver k X U) L).injective.eq_iff,
    affineSchemePointEquiv_changeRing]
  exact ⟨fun e a => congrArg (fun z => z a) e, fun h => AlgPoint.ext h⟩

/-- Field extension is injective on points, by faithful flatness. -/
private theorem injective_extend {L : Type u} [Field L] [Algebra k L] :
    Function.Injective (RingPoint.changeRing (X := X) (Algebra.ofId k L)) := by
  have h : (algebraMap k L).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap k L))).mpr h
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    Flat.epi_of_flat_of_surjective _
  intro p q he
  apply RingPoint.ext
  apply (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap k L)))).mp
  exact congrArg (fun z : RingPoint k X L => z.left) he

/-- Iterating the coefficient action agrees with taking a power in the Galois group. -/
private theorem iterate_coefficientEquiv {L : Type u} [Field L] [Algebra k L]
    (γ : Gal(L/k)) (x : RingPoint k X L) (n : ℕ) :
    (RingPoint.coefficientEquiv X γ : _ → _)^[n] x = RingPoint.coefficientEquiv X (γ ^ n) x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    unfold RingPoint at x
    change x = ringTestMap k (AlgHom.id k L) ≫ x
    rw [ringTestMap_id, Category.id_comp]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    unfold RingPoint at x
    change ringTestMap k γ.toAlgHom ≫ ringTestMap k (γ ^ n).toAlgHom ≫ x =
      ringTestMap k (γ.toAlgHom.comp (γ ^ n).toAlgHom) ≫ x
    rw [ringTestMap_comp, Category.assoc]

variable [Finite k]

private theorem fixed_iff_unique_lift (x : RingPoint k X (AlgebraicClosure k)) :
    RingPoint.coefficientEquiv X (geometricFrobenius k (AlgebraicClosure k)) x = x ↔
      ∃! y : RingPoint k X k, y.changeRing (Algebra.ofId k (AlgebraicClosure k)) = x := by
  let ι := Algebra.ofId k (AlgebraicClosure k)
  let σ := geometricFrobenius k (AlgebraicClosure k)
  constructor
  · obtain ⟨U, p, rfl⟩ := exists_affineOpenPoint k X _ x
    let Y := openOver k X U.val
    let : IsAffine Y.left := U.property
    let f := (affineSchemePointEquiv k Y (AlgebraicClosure k) p).toAlgHom
    intro h
    have hf : ∀ a, σ (f a) = f a := (fixed_open_iff (X := X) U.val p σ).mp h
    have hr : ∀ a, f a ∈ ι.range := by
      let := Fintype.ofFinite k
      intro a
      apply (pow_card_eq_self_iff_mem_range ι.toRingHom).mp
      rw [← Nat.card_eq_fintype_card]
      exact (geometricFrobenius_eq_iff k (AlgebraicClosure k)).mp (hf a)
    let e := AlgEquiv.ofInjective ι ι.injective
    let g := e.symm.toAlgHom.comp (f.codRestrict ι.range hr)
    let q := (affineSchemePointEquiv k Y k).symm (AlgPoint.ofAlgHom g)
    have hq : q.changeRing ι = p := by
      apply (affineSchemePointEquiv k Y (AlgebraicClosure k)).injective
      rw [affineSchemePointEquiv_changeRing, show affineSchemePointEquiv k Y k q =
        AlgPoint.ofAlgHom g from Equiv.apply_symm_apply _ _]
      apply AlgPoint.ext
      intro a
      exact congrArg Subtype.val (e.apply_symm_apply ⟨f a, hr a⟩)
    have he : (openPointMap k X k U.val q).changeRing ι = openPointMap k X _ U.val p :=
      (Category.assoc _ _ _).symm.trans (congrArg (openPointMap k X _ U.val) hq)
    exact ⟨openPointMap k X k U.val q, he, fun y hy => injective_extend (hy.trans he.symm)⟩
  · rintro ⟨y, rfl, -⟩
    unfold RingPoint at y
    change ringTestMap k σ.toAlgHom ≫ ringTestMap k ι ≫ y = ringTestMap k ι ≫ y
    rw [← Category.assoc, ← ringTestMap_comp,
      show σ.toAlgHom.comp ι = ι from AlgHom.ext fun a => σ.commutes a]

omit [Finite k] in
/-- The stabilizer fixes the field generated by the values of finitely many
algebra generators, and conversely. -/
private theorem stabilizer_eq_fixingSubgroup [LocallyOfFiniteType X.hom]
    (x : RingPoint k X (AlgebraicClosure k)) :
    ∃ E : IntermediateField k (AlgebraicClosure k), FiniteDimensional k E ∧
      {γ : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X γ x = x} =
        (E.fixingSubgroup : Set Gal(AlgebraicClosure k/k)) := by
  obtain ⟨U, p, rfl⟩ := exists_affineOpenPoint k X _ x
  let Y := openOver k X U.val
  let : IsAffine Y.left := U.property
  let : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.val.ι ≫ X.hom))
  let f := (affineSchemePointEquiv k Y (AlgebraicClosure k) p).toAlgHom
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k (AffineCoordinateRing k Y)).out
  let S := Set.range fun a : s => f a
  refine ⟨IntermediateField.adjoin k S, ?_, ?_⟩
  · have : Finite S := (Set.finite_range _).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  · ext γ
    rw [Set.mem_ofPred, fixed_open_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    change (∀ a, γ (f a) = f a) ↔ ∀ z ∈ IntermediateField.adjoin k S, γ • z = z
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    constructor
    · rintro h _ ⟨a, rfl⟩
      exact h a
    · intro h
      have he : γ.toAlgHom.comp f = f := AlgHom.ext_of_adjoin_eq_top hs fun a ha =>
        h _ ⟨⟨a, ha⟩, rfl⟩
      exact fun a => DFunLike.congr_fun he a

/-- The degree of a finite field of definition gives a Frobenius period. -/
private theorem open_stabilizer_and_period [LocallyOfFiniteType X.hom]
    (x : RingPoint k X (AlgebraicClosure k)) :
    IsOpen {γ : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X γ x = x} ∧
      ∃ n : ℕ, 0 < n ∧ (RingPoint.coefficientEquiv X
        (geometricFrobenius k (AlgebraicClosure k)) : _ → _)^[n] x = x := by
  obtain ⟨E, hfin, he⟩ := stabilizer_eq_fixingSubgroup x
  rw [he]
  refine ⟨E.fixingSubgroup_isOpen, Module.finrank k E, Module.finrank_pos, ?_⟩
  rw [iterate_coefficientEquiv]
  change _ ∈ {γ : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X γ x = x}
  rw [he, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  rw [geometricFrobenius_pow_apply_eq_iff, ← Module.natCard_eq_pow_finrank,
    Nat.card_eq_fintype_card, pow_card_eq_self_iff_mem_range (algebraMap E (AlgebraicClosure k))]
  exact ⟨⟨z, hz⟩, rfl⟩

/-- For the identity automorphism the twisted fixed point equation reduces
to precomposition with a power of geometric Frobenius. -/
private theorem finite_fixed_iterate [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (n : ℕ) :
    Finite {x : RingPoint k X (AlgebraicClosure k) // (RingPoint.coefficientEquiv X
      (geometricFrobenius k (AlgebraicClosure k)) : _ → _)^[n+1] x = x} := by
  have := finite_frobeniusFixedPoints_of_pow_eq_refl (Iso.refl X) ⟨0, Iso.pow_refl _⟩ n
  refine Finite.of_injective (β := frobeniusFixedPoints (Iso.refl X) (n + 1))
    (fun x => ⟨x.1.left, Over.w x.1, ?_⟩) fun x y h =>
      Subtype.ext (RingPoint.ext k (congrArg Subtype.val h))
  have hx := x.2
  rw [iterate_coefficientEquiv] at hx
  erw [Iso.pow_refl, Iso.refl_hom, Over.id_left, Category.comp_id, Iso.pow_hom_eq_pow,
    geometricFrobeniusField_hom_pow]
  exact congrArg (fun z : RingPoint k X (AlgebraicClosure k) => z.left) hx.symm

/-- Frobenius descent, openness of stabilizers, periodicity and finiteness
of fixed loci on geometric points of schemes over finite fields. -/
theorem finiteFieldPoint : FiniteFieldPointStatement.{u} := by
  intro k _ _ X
  refine ⟨fixed_iff_unique_lift, ?_⟩
  intro _
  refine ⟨open_stabilizer_and_period, ?_⟩
  intro _
  have := X.hom.finite_fieldPoints k
  exact ⟨Finite.of_equiv (X.hom.fieldPoints k) (ringPointEquiv k X k).symm, finite_fixed_iterate⟩

end Langlands.AlgebraicGeometry.PointTopology
