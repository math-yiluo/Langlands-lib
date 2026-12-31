import Langlands.GroupScheme.LocalGroupIsoSubgroup
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.EvenOrthogonalForm.GaloisStage
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Rational.Characters

/-! # Restriction of local group isomorphisms and descent on centers -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.LocalGroupIso
open GaloisCocycle
section Restrict
variable {S : Scheme.{u}} {U : Over S} {G H M N : GroupScheme S}

/-- A local group isomorphism preserving two represented subgroups induces a
local isomorphism of their representatives, compatible on every relative test. -/
theorem exists_restriction (φ : LocalGroupIso G H U) {F : SubgroupFunctor G} {F' : SubgroupFunctor H}
    {i : M ⟶ G} {j : N ⟶ H} (hi : F.IsRepresentedBy i) (hj : F'.IsRepresentedBy j)
    (h : φ.PreservesSubgroup F F') :
    ∃ ψ : LocalGroupIso M N U, ∀ {V : Over S} (a : V ⟶ U) (x : V ⟶ M.X),
      ψ.toFun a x ≫ j.hom.hom = φ.toFun a (x ≫ i.hom.hom) := by
  let e {V : Over S} (a : V ⟶ U) : F.carrier V ≃* F'.carrier V :=
    { toFun := fun x => ⟨φ.toFun a x.val, (h a _).mpr x.property⟩
      invFun := fun y => ⟨(φ.toFun a).symm y.val, (h.symm a _).mpr y.property⟩
      left_inv := fun x => Subtype.ext ((φ.toFun a).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((φ.toFun a).apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul (φ.toFun a) x.val y.val) }
  let p {V : Over S} (a : V ⟶ U) :=
    (hi.pointsEquiv V).trans ((e a).trans (hj.pointsEquiv V).symm)
  have hp {V : Over S} (a : V ⟶ U) (x : V ⟶ M.X) :
      p a x ≫ j.hom.hom = φ.toFun a (x ≫ i.hom.hom) :=
    hj.pointsEquiv_symm_comp (e a (hi.pointsEquiv V x))
  refine ⟨⟨fun a => p a, ?_⟩, fun a x => hp a x⟩
  intro V V' t a x
  apply hj.1.right_cancellation
  rw [hp, Category.assoc, Category.assoc, hp, φ.naturality]

/-- The center, defined by commutation after all refinements, is preserved. -/
theorem preserves_center (φ : LocalGroupIso G H U) : φ.PreservesSubgroup (center G) (center H) := by
  intro V a x
  rw [mem_center, mem_center]
  constructor
  · intro hx W b y
    apply (φ.toFun (b ≫ a)).injective
    rw [map_mul, map_mul, φ.naturality]
    exact (hx W b _).eq
  · intro hx W b y
    obtain ⟨g, rfl⟩ := (φ.toFun (b ≫ a)).surjective y
    rw [← φ.naturality]
    exact (hx W b g).map _

/-- Matching homomorphisms from the same commutative group scheme gives
matching centralizers. -/
theorem preserves_torusCentralizer (φ : LocalGroupIso G H U) {T : CommGroupScheme S}
    {ν : T.toGrp ⟶ G} {m : T.toGrp ⟶ H}
    (h : ∀ {V : Over S} (a : V ⟶ U) (t : V ⟶ T.X), φ.toFun a (t ≫ ν.hom.hom) = t ≫ m.hom.hom) :
    φ.PreservesSubgroup (torusCentralizer ν) (torusCentralizer m) := by
  intro V a x
  rw [mem_torusCentralizer, mem_torusCentralizer]
  constructor
  · intro hx W b y
    apply (φ.toFun (b ≫ a)).injective
    rw [map_mul, map_mul, φ.naturality, h]
    exact (hx W b y).eq
  · intro hx W b y
    rw [← φ.naturality, ← h (b ≫ a) y]
    exact (hx W b y).map _

end Restrict

/-- If the Galois discrepancies of a local isomorphism are inner, then its
restriction to the centers is induced by a global isomorphism. -/
theorem exists_center_iso {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {M N Z W : GroupScheme (Spec (CommRingCat.of K))} (ψ : LocalGroupIso M N (cover K L))
    {z : Z ⟶ M} {w : W ⟶ N} (hz : (center M).IsRepresentedBy z) (hw : (center N).IsRepresentedBy w)
    (hψ : ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ M.X,
      ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ M.X),
        ψ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = ψ.toFun (a ≫ arrow K L σ) x) :
    ∃ d : Z ≅ W, ∀ {V : Over (Spec (CommRingCat.of K))} (a : V ⟶ cover K L) (x : V ⟶ Z.X),
      ψ.toFun a (x ≫ z.hom.hom) = x ≫ d.hom.hom.hom ≫ w.hom.hom := by
  obtain ⟨p, hp⟩ := ψ.exists_restriction hz hw ψ.preserves_center
  have hind : p.IsIndependent := by
    apply isIndependent_of_galois (K := K) (L := L) p
    intro σ V a x
    obtain ⟨g, hg⟩ := hψ σ
    have hc : Commute (x ≫ z.hom.hom) (a ≫ g) := by
      have h := mem_center.mp (hz.pointsEquiv V x).property V (𝟙 V) (a ≫ g)
      simpa only [Category.id_comp, SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe] using h
    apply hw.1.right_cancellation
    rw [hp, hp]
    have h := hg a (x ≫ z.hom.hom)
    rw [hc.symm.eq, mul_inv_cancel_right] at h
    exact h
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc K L
  have : Surjective (cover K L).hom := hs
  have : Flat (cover K L).hom := hf
  have : QuasiCompact (cover K L).hom := hq
  refine ⟨p.descend hind, ?_⟩
  intro V a x
  have hd : x ≫ (p.descend hind).hom.hom.hom = p.toFun a x := by
    change x ≫ (p.toLocalGroupHom.descend hind).hom.hom = _
    rw [LocalGroupHom.comp_descend]
    simpa only [Category.id_comp, toLocalGroupHom, MulEquiv.coe_toMonoidHom] using
      p.toLocalGroupHom.comp_value hind (𝟙 V) a x
  rw [← Category.assoc, hd, hp]

end Langlands.GroupScheme.LocalGroupIso
