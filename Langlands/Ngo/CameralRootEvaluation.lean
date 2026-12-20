import Langlands.Ngo.CameralRootChart
import Langlands.Ngo.CameralTwistedComparison

/-! # The root realization in a fixed outer frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

/-- An affine source makes a chosen toral lift into a toral algebra point. -/
theorem exists_presentation {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
    {T : Over (Spec (CommRingCat.of k))} [IsAffine T.left] (x : T ⟶ toralSpace k X) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C)
      (i : T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
      (l : toralAlgebra k X →ₐ[k] C),
      x = i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom l).op := by
  let R := CommRingCat.of k
  let C := ((algΓ R).obj T).unop
  let i : T ≅ (algSpec R).obj (op C) := Over.isoMk (asIso T.left.toSpecΓ)
    (by
      change T.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ T.hom.appTop) = T.hom
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])
  let l : CommAlgCat.of k (toralAlgebra k X) ⟶ C :=
    ((algSpec.fullyFaithful (R := R)).preimage (i.inv ≫ x)).unop
  have hl : (algSpec R).map l.op = i.inv ≫ x := (algSpec.fullyFaithful (R := R)).map_preimage _
  refine ⟨C, inferInstance, inferInstance, i, l.hom, ?_⟩
  exact (Iso.hom_inv_id_assoc i x).symm.trans (congrArg (i.hom ≫ ·) hl.symm)

/-- Two injective homomorphisms with the same image identify their sources. -/
theorem equiv_of_image {G H K : Type*} [Group G] [Group H] [Group K]
    (m : G →* K) (n : H →* K) (hm : Function.Injective m) (hn : Function.Injective n)
    (h : ∀ z, (∃ x, m x = z) ↔ ∃ y, n y = z) : ∃ e : G ≃* H, ∀ x, n (e x) = m x := by
  choose f hf using fun x => (h (m x)).mp ⟨x, rfl⟩
  let φ : G →* H :=
    { toFun := f
      map_one' := hn (by rw [hf, map_one, map_one])
      map_mul' := fun x x' => hn (by rw [hf, map_mul, map_mul, hf, hf]) }
  have hb : Function.Bijective φ := by
    constructor
    · intro x x' hx
      exact hm ((hf x).symm.trans ((congrArg n hx).trans (hf x')))
    · intro y
      obtain ⟨x, hx⟩ := (h (n y)).mpr ⟨y, rfl⟩
      exact ⟨x, hn ((hf x).trans hx)⟩
  exact ⟨MulEquiv.ofBijective φ hb, hf⟩

namespace Evaluation
open FixedChart

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* P.Aut}
  {A : ToralTwist f ρ a} {M : GroupScheme A.base.bundle.left}
  (E : Evaluation A M) {T U : Over S} [IsAffine T.left]
  (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)

/-- Evaluate a section in a chosen outer frame with the universal lift. -/
def chart : (Over.mk c.left ⟶ M.X) →* fixedPoints k P (test s c) :=
  (equiv (.id ρ) s c).toMonoidHom.comp (E.inFrames (.id ρ) c)

theorem chart_spec (y : Over.mk c.left ⟶ M.X) (g : U ⟶ T) (r : Frame A (.id ρ) (g ≫ c))
    (hr : r.s = ρ.F.map g.op s) (l : X) :
    E.eval r (overParameter g rfl ≫ y) (.ofAdd l) =
      Units.map (joint s g r hr).toMonoidHom ((E.chart s c y).val (.ofAdd l)) :=
  equiv_spec s (E.inFrames (.id ρ) c y) g r hr l

private theorem joint_inj_of_iso {R : CommRingCat.{u}} (f : R →+* Γ(Spec R, ⊤))
    (i : Γ(Spec R, ⊤) ≅ R) (hf : f = i.inv.hom) (x y : R) (h : f x = f y) : x = y := by
  subst f
  exact ((ConcreteCategory.isIso_iff_bijective i.inv).mp inferInstance).1 h

variable {E} (he : E.IsRoot)
include he

theorem IsRoot.chart_injective : Function.Injective (E.chart s c) :=
  (equiv (.id ρ) s c).injective.comp (he (.id ρ) c).1

theorem IsRoot.chart_image (z : fixedPoints k P (test s c)) :
    (∃ y, E.chart s c y = z) ↔ z ∈ rootPoints k P (test s c) := by
  obtain ⟨v, rfl⟩ := (equiv (.id ρ) s c).surjective z
  refine Iff.trans ?_ (mem_rootFamilies_iff_rootPoints (.id ρ) s c v)
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun L => v ∈ L) (he (.id ρ) c).2))
  change _ ↔ ∃ y, E.inFrames (.id ρ) c y = v
  exact exists_congr fun y => (equiv (.id ρ) s c).injective.eq_iff

/-- Affine lifts with a prescribed frame detect equality of sections. -/
theorem IsRoot.affine_ext {y y' : Over.mk c.left ⟶ M.X}
    (h : ∀ {V : Over S} [IsAffine V.left] (g : V ⟶ T) (r : Frame A (.id ρ) (g ≫ c)),
      r.s = ρ.F.map g.op s → ∀ l : X, E.eval r (overParameter g rfl ≫ y) (.ofAdd l) =
        E.eval r (overParameter g rfl ≫ y') (.ofAdd l)) : y = y' := by
  apply he.chart_injective s c
  apply Subtype.ext
  apply MonoidHom.ext
  intro l
  let R := CommRingCat.of (coverRing k P (test s c))
  let i := Scheme.ΓSpecIso R
  have hex := existsFrame (.id ρ) s c (Spec R) i.inv.hom
  obtain ⟨b, g, r, hr, hj⟩ := hex
  have : IsAffine (Over.mk b).left := inferInstanceAs (IsAffine (Spec R))
  have ht := (E.chart_spec s c y g r hr l.toAdd).symm.trans
    ((h g r hr l.toAdd).trans (E.chart_spec s c y' g r hr l.toAdd))
  have hv := congrArg Units.val ht
  refine Units.ext ?_
  exact joint_inj_of_iso _ i hj _ _ hv

end Evaluation
end Langlands.Ngo.Cameral
