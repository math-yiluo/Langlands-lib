import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique
import Langlands.GroupScheme.Rational.TitsBraidProof

/-! # Braid relations for the dual simple Tits elements of a pinned dual group

The dual simple Tits elements are unique (`PinnedDualGroup.simpleTitsUnique`), so they are the
matrices of the pinned lifts of the simple reflections, and these satisfy the braid relations of
Tits. The braid exponent of the pinning is the order of the product of two simple reflections of
its root datum, which the equivalence of root data turns into the order in the Weyl group of the
pairing.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.GroupScheme.SplitPinning

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The braid exponent of two pinned lifts is the order of the product of the two simple
reflections of the root datum. -/
theorem titsBraidExponent_eq_orderOf (a c : p.base.support) :
    p.titsBraidExponent a c = orderOf (p.rootDatum.reflection a * p.rootDatum.reflection c) := by
  let : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  unfold SplitPinning.titsBraidExponent
  rw [← orderOf_injective (relativeWeylCharacterAction p.inclusion)
    (p.isSplitTorus.relativeWeylCharacterAction_injective p.inclusion), map_mul]
  simp only [SplitPinning.titsWeylProjection_titsNormalizerGenerator,
    relativeWeylCharacterAction_mk, SplitPinning.weylAction_titsNormalizerPoint]

end Langlands.GroupScheme.SplitPinning

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

namespace PinnedDualBraid

theorem orderOf_op {M : Type*} [Monoid M] (x : M) : orderOf (MulOpposite.op x) = orderOf x :=
  orderOf_eq_orderOf_iff.mpr fun n => by rw [← MulOpposite.op_pow, MulOpposite.op_eq_one_iff]

/-- Equivalent root pairings have the same orders of products of two reflections. -/
theorem orderOf_reflection_mul_of_equiv {Ja Jb R M N M' N' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {A : RootPairing Ja R M N} {B : RootPairing Jb R M' N'} (e : RootPairing.Equiv A B)
    (a c : Ja) :
    orderOf (A.reflection a * A.reflection c) =
      orderOf (B.reflection (e.indexEquiv a) * B.reflection (e.indexEquiv c)) := by
  let φ : (M ≃ₗ[R] M) →* (M' ≃ₗ[R] M') :=
    { toFun := fun g => e.weightEquiv.symm.trans (g.trans e.weightEquiv)
      map_one' := by
        apply LinearEquiv.ext
        exact e.weightEquiv.apply_symm_apply
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro x
        change e.weightEquiv (g (h (e.weightEquiv.symm x))) =
          e.weightEquiv (g (e.weightEquiv.symm (e.weightEquiv (h (e.weightEquiv.symm x)))))
        rw [LinearEquiv.symm_apply_apply] }
  have hφ : Function.Injective φ := by
    intro g h eq
    apply LinearEquiv.ext
    intro x
    apply e.weightEquiv.injective
    have he := LinearEquiv.congr_fun eq (e.weightEquiv x)
    change e.weightEquiv (g (e.weightEquiv.symm (e.weightEquiv x))) =
      e.weightEquiv (h (e.weightEquiv.symm (e.weightEquiv x))) at he
    simpa only [LinearEquiv.symm_apply_apply] using he
  have hr (c : Ja) : φ (A.reflection c) = B.reflection (e.indexEquiv c) := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.weightEquiv.surjective x
    change e.weightEquiv (A.reflection c (e.weightEquiv.symm (e.weightEquiv y))) =
      B.reflection (e.indexEquiv c) (e.weightEquiv y)
    rw [LinearEquiv.symm_apply_apply, e.weightEquiv_reflection]
  rw [← orderOf_injective φ hφ, map_mul, hr, hr]

/-- In a root pairing, the order of `s_a s_c` in the Weyl group is the order of the product of
the two coreflections. -/
theorem orderOf_weylGroup_ofIdx_mul {Ja R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing Ja R M N) (a c : Ja) :
    orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c) =
      orderOf (P.coreflection a * P.coreflection c) := by
  rw [← Subgroup.orderOf_coe, Subgroup.coe_mul,
    ← orderOf_injective (RootPairing.Equiv.coweightHom P)
      (RootPairing.Equiv.coweightHom_injective P), map_mul]
  change orderOf (MulOpposite.op (RootPairing.Equiv.reflection P a).coweightEquiv *
    MulOpposite.op (RootPairing.Equiv.reflection P c).coweightEquiv) = _
  rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.Equiv.reflection_coweightEquiv,
    ← MulOpposite.op_mul, orderOf_op, ← orderOf_inv, mul_inv_rev, P.coreflection_inv,
    P.coreflection_inv]

theorem map_alternatingWord {A B : Type*} (f : A → B) (a c : A) (n : ℕ) :
    (CoxeterSystem.alternatingWord a c n).map f =
      CoxeterSystem.alternatingWord (f a) (f c) n := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ, List.map_concat,
      ih]

end PinnedDualBraid

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

/-- The braid exponent of the pinning at the simple roots matched with `a` and `c` is the order
of `s_a s_c` in the Weyl group of `P`. -/
theorem titsBraidExponent_simpleIndex (a c : b.support) :
    D.pinning.titsBraidExponent (D.simpleIndex a.2) (D.simpleIndex c.2) =
      orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c) := by
  rw [D.pinning.titsBraidExponent_eq_orderOf,
    PinnedDualBraid.orderOf_reflection_mul_of_equiv D.datum,
    PinnedDualBraid.orderOf_weylGroup_ofIdx_mul, P.coreflection_eq_flip_reflection,
    P.coreflection_eq_flip_reflection]
  change orderOf (P.flip.reflection (D.datum.indexEquiv (D.datum.indexEquiv.symm a)) *
    P.flip.reflection (D.datum.indexEquiv (D.datum.indexEquiv.symm c))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The product of the matrices of the pinned lifts along an alternating word is the matrix of
the alternating product of the pinned lifts. -/
theorem prod_map_alternatingWord_titsPoint (a c : b.support) (n : ℕ) :
    ((CoxeterSystem.alternatingWord a c n).map
        fun x : b.support => D.matrix (D.titsPoint x.2)).prod =
      D.matrix (D.pinning.titsAlternatingProduct (D.simpleIndex a.2) (D.simpleIndex c.2) n :
        rationalPoints D.group) := by
  show ((CoxeterSystem.alternatingWord a c n).map
      ((D.matrix.comp (normalizerPoints D.pinning.inclusion).subtype) ∘
        D.pinning.titsNormalizerPoint ∘ fun x : b.support => D.simpleIndex x.2)).prod = _
  rw [← List.map_map, ← List.map_map, PinnedDualBraid.map_alternatingWord, ← map_list_prod]
  rfl

end PinnedDualGroup

/-- **Braid relations for the dual simple Tits elements**, given their uniqueness: the dual
simple Tits elements are the matrices of the pinned lifts of the simple reflections, which satisfy
the braid relations (`Langlands.GroupScheme.titsBraid`). -/
theorem PinnedDualGroup.braid_of_simpleTitsUnique
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w}) :
    PinnedDualGroup.BraidStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D m hm a c
  dsimp only
  have hm' : m = fun x : b.support => D.matrix (D.titsPoint x.2) := funext fun x =>
    hU F K T I P b W L D x x.2 (m x) (D.matrix (D.titsPoint x.2)) (hm x)
      (D.isDualSimpleTitsElement_titsPoint x.2)
  rw [hm', D.prod_map_alternatingWord_titsPoint, D.prod_map_alternatingWord_titsPoint,
    ← D.titsBraidExponent_simpleIndex a c,
    (titsBraid ℂ D.group D.pinning (D.simpleIndex a.2) (D.simpleIndex c.2)).2]

/-- **Braid relations for the dual simple Tits elements** of a pinned dual group: for every
family `m` of dual simple Tits elements of the simple coroots and all simple indices `a`, `c`,
the products of `m` along the two alternating words in `a`, `c` of length the order of
`s_a s_c` in the Weyl group of the pairing agree. -/
theorem PinnedDualGroup.braid : PinnedDualGroup.BraidStatement.{u, v, w} :=
  PinnedDualGroup.braid_of_simpleTitsUnique PinnedDualGroup.simpleTitsUnique

end Langlands.Endoscopy.Cover
