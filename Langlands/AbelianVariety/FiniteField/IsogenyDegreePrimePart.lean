import Langlands.AbelianScheme.FieldAbelianSchemeGeometry
import Langlands.AbelianScheme.AlgClosedIsogenyPoints
import Langlands.AbelianScheme.IsogenySpecialization
import Langlands.AbelianScheme.Kernel
import Langlands.AlgebraicGeometry.PointTopology.AffineScheme
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Basic
import WeilConjectures.AlgebraicGeometry.Hilbert.Curve

/-! # The prime-to-characteristic part of the degree of an isogeny -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology

private theorem natCard_algHom_eq_of_isAlgClosed {k K C : Type u} [Field k]
    [Field K] [IsAlgClosed K] [Algebra k K] [CommRing C] [Algebra k C] [Module.Finite k C] :
    Nat.card (C →ₐ[k] K) = Nat.card (C →ₐ[k] AlgebraicClosure k) := by
  let j : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have hrange (φ : C →ₐ[k] K) (c : C) : φ c ∈ j.range := by
    let P := minpoly k (φ c)
    have hP : P ≠ 0 := minpoly.ne_zero ((Algebra.IsIntegral.isIntegral c).map φ)
    have hs : (P.map (algebraMap k (AlgebraicClosure k))).Splits := IsAlgClosed.splits _
    change φ c ∈ Set.range j
    apply hs.mem_range_of_isRoot (Polynomial.map_ne_zero hP)
    change ((P.map (algebraMap k (AlgebraicClosure k))).map j.toRingHom).IsRoot (φ c)
    rw [Polynomial.IsRoot, Polynomial.map_map]
    have hj : j.toRingHom.comp (algebraMap k (AlgebraicClosure k)) = algebraMap k K :=
      j.comp_algebraMap
    rw [hj, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval k (φ c)
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun φ => j.comp φ) ⟨?_, ?_⟩
  · intro φ ψ h
    ext c
    exact j.injective (DFunLike.congr_fun h c)
  · intro φ
    refine ⟨(AlgEquiv.ofInjective j j.injective).symm.toAlgHom.comp
      (φ.codRestrict j.range (hrange φ)), ?_⟩
    ext c
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjective j j.injective).apply_symm_apply ⟨φ c, hrange φ c⟩)

private theorem natCard_finiteScheme_points {k K : Type u} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] (X : Over (Spec (CommRingCat.of k))) [IsFinite X.hom] :
    Nat.card (RingPoint k X K) = Nat.card (RingPoint k X (AlgebraicClosure k)) := by
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  have hfinite : IsFinite (Spec.algebraMap k (AffineCoordinateRing k X)) := by
    rw [affineCoordinateSpecMap]
    exact MorphismProperty.comp_mem @IsFinite X.left.isoSpec.inv X.hom inferInstance ‹IsFinite X.hom›
  have : Module.Finite k (AffineCoordinateRing k X) :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfinite)
  rw [Nat.card_congr ((affineSchemePointEquiv k X K).trans AlgPoint.algHomEquiv),
    Nat.card_congr ((affineSchemePointEquiv k X (AlgebraicClosure k)).trans AlgPoint.algHomEquiv)]
  exact natCard_algHom_eq_of_isAlgClosed

set_option backward.isDefEq.respectTransparency false in
private def genericLiftsEquiv {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y)
    [IsFinite f] {K : Type u} [Field K] [Algebra (Y.residueField (f (genericPoint X))) K] :
    let x := genericPoint X
    letI := (f.residueFieldMap x).hom.toAlgebra
    {z : Spec (CommRingCat.of K) ⟶ X //
      z ≫ f = Spec.algebraMap (Y.residueField (f x)) K ≫ Y.fromSpecResidueField (f x)} ≃
      (X.residueField x →ₐ[Y.residueField (f x)] K) := by
  let x := genericPoint X
  let F : Type u := Y.residueField (f x)
  let E : Type u := X.residueField x
  letI : Algebra F K := inferInstanceAs (Algebra (Y.residueField (f (genericPoint X))) K)
  letI : Algebra F E := (f.residueFieldMap x).hom.toAlgebra
  let b := Spec.algebraMap F K
  let c := Y.fromSpecResidueField (f x)
  let i := f.asFiberHom x
  letI : IsIso i := by
    dsimp [i, x]
    infer_instance
  have hi : i ≫ f.fiberToSpecResidueField (f x) = Spec.algebraMap F E :=
    f.asFiberHom_fiberToSpecResidueField x
  let e : ringTest F E ≅ Over.mk (f.fiberToSpecResidueField (f x)) :=
    Over.isoMk (asIso i) hi
  let e' : RingPoint F (Over.mk (f.fiberToSpecResidueField (f x))) K ≃
      {z : Spec (CommRingCat.of K) ⟶ X // z ≫ f = b ≫ c} :=
    (ringPointEquiv F (Over.mk (f.fiberToSpecResidueField (f x))) K).trans
      { toFun := fun z => ⟨z.val ≫ f.fiberι _, by
          change (z.val ≫ pullback.fst f c) ≫ f = b ≫ c
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (fun m => m ≫ c) z.property⟩
        invFun := fun z => ⟨pullback.lift z.val b z.property, pullback.lift_snd _ _ _⟩
        left_inv := fun z => Subtype.ext (pullback.hom_ext
          (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans z.property.symm))
        right_inv := fun z => Subtype.ext (pullback.lift_fst _ _ _) }
  exact e'.symm.trans ((Iso.homCongr (Iso.refl _) e.symm).trans (affineRingPointEquiv F E K))

/-- The degree of an isogeny is the order of its geometric kernel points
times a power of the exponential characteristic. -/
theorem isogeny_finrank_eq_pow_mul_card_kernel {k : Type u} [Field k] (q : ℕ) [ExpChar k q]
    {A B : AbelianScheme (Spec (CommRingCat.of k))} (α : A ⟶ B) (hα : IsIsogeny α)
    (y : B.X.left) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k)) :
    ∃ n : ℕ, (hom α).finrank y = q ^ n *
      Nat.card (GroupScheme.pointsHom (groupHom α) (Over.mk s)).ker := by
  let f := hom α
  obtain ⟨hfinite, hflat, -⟩ := (isIsogeny_iff α).mp hα
  have : IsFinite f := hfinite
  have : Flat f := hflat
  have := field_isIntegral A
  have := field_isIntegral B
  have := field_isNoetherian B
  let x := genericPoint A.X.left
  let F := B.X.left.residueField (f x)
  let E := A.X.left.residueField x
  let : Algebra F E := (f.residueFieldMap x).hom.toAlgebra
  let K := AlgebraicClosure F
  let b := Spec.algebraMap F K
  let c := B.X.left.fromSpecResidueField (f x)
  let baseMap := Spec.homEquivRingHom (c ≫ B.X.hom)
  let : Algebra k F := baseMap.toAlgebra
  let : Algebra k K := ((algebraMap F K).comp (algebraMap k F)).toAlgebra
  have hc : c ≫ B.X.hom = Spec.algebraMap k F := (Spec.map_preimage (c ≫ B.X.hom)).symm
  have hbase : (b ≫ c) ≫ B.X.hom = Spec.algebraMap k K := by
    rw [Category.assoc, hc, ← Spec.map_comp]
    rfl
  have hchar : ExpChar F q :=
    expChar_of_injective_algebraMap (algebraMap k F).injective q
  have hFE : IsFinite (Spec.map (f.residueFieldMap x)) := by
    rw [← f.asFiberHom_fiberToSpecResidueField]
    have : IsIso (f.asFiberHom x) := by dsimp [x]; infer_instance
    infer_instance
  have hfd : FiniteDimensional F E :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hFE)
  have hdeg : f.finrank y = Module.finrank F E := by
    rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (f x),
      f.finrank_eq_fiberDegree]
    exact f.fiberDegree_genericPoint
  let T := ringTest k K
  let t : T ⟶ B.X := Over.homMk (b ≫ c) hbase
  let φ := GroupScheme.pointsHom (groupHom α) T
  have hsurj : Function.Surjective φ :=
    GroupScheme.IsIsogeny.pointsHom_surjective (Spec.algebraMap k K) hα
  let e : {a : Spec (CommRingCat.of K) ⟶ A.X.left // a ≫ f = b ≫ c} ≃ φ ⁻¹' {t} :=
    { toFun := fun a => ⟨Over.homMk a.val (by
          change a.val ≫ A.X.hom = Spec.algebraMap k K
          rw [← Over.w (groupHom α).hom.hom]
          change a.val ≫ f ≫ B.X.hom = Spec.algebraMap k K
          rw [← Category.assoc, a.property]
          exact hbase), Over.OverMorphism.ext a.property⟩
      invFun := fun a => ⟨a.val.left, congrArg Over.Hom.left a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G := GroupScheme.kernel (groupHom α)
  have : IsFinite G.X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom α)) hfinite
  let : Algebra k Ω := (Spec.homEquivRingHom s).toAlgebra
  let eΩ : ringTest k Ω ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ s = Spec.algebraMap k Ω
      rw [Category.id_comp]
      exact (Spec.map_preimage s).symm)
  have hsep : Field.finSepDegree F E =
      Nat.card (GroupScheme.pointsHom (groupHom α) (Over.mk s)).ker := by
    calc
      Field.finSepDegree F E = Nat.card (E →ₐ[F] K) :=
        Field.finSepDegree_eq_of_isAlgClosed F E K
      _ = Nat.card (φ ⁻¹' {t}) := Nat.card_congr ((genericLiftsEquiv f).symm.trans e)
      _ = Nat.card φ.ker := Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hsurj t)
      _ = Nat.card (RingPoint k G.X K) :=
        Nat.card_congr (GroupScheme.kernelPointsEquiv (groupHom α) T).symm.toEquiv
      _ = Nat.card (RingPoint k G.X (AlgebraicClosure k)) := natCard_finiteScheme_points G.X
      _ = Nat.card (RingPoint k G.X Ω) := (natCard_finiteScheme_points G.X).symm
      _ = _ := Nat.card_congr ((Iso.homCongr eΩ (Iso.refl G.X)).trans
        (GroupScheme.kernelPointsEquiv _ _).toEquiv)
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow F E q
  exact ⟨n, by rw [← hsep, ← hn, mul_comm, Field.finSepDegree_mul_finInsepDegree, hdeg]⟩

end Langlands.AbelianScheme
