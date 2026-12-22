import Langlands.GroupScheme.Rational.FiniteSeparableCocycleKernelReduction
import Langlands.GroupScheme.Rational.RealPlacesTorusCohomology
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesInjectivity
import Langlands.GroupScheme.Rational.NumberFieldHassePrincipleProof
import Langlands.GroupScheme.Rational.NumberFieldFiniteGaloisRepresentative
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.CocycleAffineRefinement
import Langlands.GroupScheme.CocycleBaseChangeTriviality
import Langlands.GroupScheme.IntegralModel

/-! # Kernel reduction against a family of scalar extensions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Cocycle

private theorem coboundary_mul_section' {S : Scheme.{u}} {G : GroupScheme S}
    {U Z : Over S} (v : U ⟶ G.X) (y : Over.mk (𝟙 S) ⟶ G.X) (a b : Z ⟶ U) :
    (coboundary (v * (toUnit U ≫ y))).toFun a b = (coboundary v).toFun a b := by
  simp only [coboundary, MonObj.comp_mul, ← Category.assoc, comp_toUnit]
  group

section CompatibleCover

variable {S S' : Scheme.{u}} {G Q : GroupScheme S} {U : Over S}
    (q : G ⟶ Q) (p : S' ⟶ S) {V : Over S'} (r : (Over.map p).obj V ⟶ U)

local notation "Gₚ" => Functor.obj (GroupScheme.baseChange p) G
local notation "Qₚ" => Functor.obj (GroupScheme.baseChange p) Q
local notation "qₚ" => CategoryTheory.Functor.map (GroupScheme.baseChange p) q
local notation "P'" => Over.mk (𝟙 S')

/-- For fixed trivializations of the quotient image and of the base change of a
cocycle, there is a quotient point over `S'` such that every base quotient
point in its translate of the local image corrects both trivializations to
compatible ones. -/
theorem exists_quotient_correction [EffectiveEpi V.hom] {ξ : Cocycle G U}
    (v : U ⟶ Q.X)
    (hv : ∀ {Z : Over S} (a b : Z ⟶ U), (ξ.map q).toFun a b = (a ≫ v) * (b ≫ v)⁻¹)
    (f : V ⟶ (Gₚ).X)
    (hf : ∀ {Z : Over S'} (a b : Z ⟶ V),
      (ξ.baseChange p V r).toFun a b = (a ≫ f) * (b ≫ f)⁻¹) :
    ∃ c : P' ⟶ (Qₚ).X, ∀ (y : Over.mk (𝟙 S) ⟶ Q.X) (h : P' ⟶ (Gₚ).X),
      baseChangePointsEquiv p Q P' (c * (h ≫ (qₚ).hom.hom)) =
          toUnit ((Over.map p).obj P') ≫ y →
        baseChangePointsEquiv p Q V ((f * (toUnit V ≫ h)) ≫ (qₚ).hom.hom) =
          r ≫ (v * (toUnit U ≫ y)) := by
  let v' := (baseChangePointsEquiv p Q V).symm (r ≫ v)
  have heq {Z : Over S'} (a b : Z ⟶ V) :
      (coboundary v').toFun a b = (coboundary (f ≫ (qₚ).hom.hom)).toFun a b := by
    apply (baseChangePointsEquiv p Q Z).injective
    have hv' := hv ((Over.map p).map a ≫ r) ((Over.map p).map b ≫ r)
    simp only [Category.assoc] at hv'
    have h := congrArg (baseChangePointsEquiv p Q Z)
      (congrArg (fun x => x ≫ (qₚ).hom.hom) (hf a b))
    change baseChangePointsEquiv p Q Z ((ξ.baseChange p V r).toFun a b ≫ (qₚ).hom.hom) =
      baseChangePointsEquiv p Q Z (((a ≫ f) * (b ≫ f)⁻¹) ≫ (qₚ).hom.hom) at h
    rw [baseChangePointsEquiv_comp, baseChange_toFun] at h
    change (ξ.map q).toFun ((Over.map p).map a ≫ r) ((Over.map p).map b ≫ r) = _ at h
    rw [hv'] at h
    simpa only [coboundary, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, map_mul,
      map_inv, baseChangePointsEquiv_naturality, v', MulEquiv.apply_symm_apply] using h
  let w := v'⁻¹ * (f ≫ (qₚ).hom.hom)
  obtain ⟨s, hs, hs'⟩ := exists_section_of_forall_eq w (fun {Z} a b => by
    have hh := heq a b
    change (a ≫ v') * (b ≫ v')⁻¹ =
      (a ≫ f ≫ (qₚ).hom.hom) * (b ≫ f ≫ (qₚ).hom.hom)⁻¹ at hh
    simp only [w, MonObj.comp_mul, GrpObj.comp_inv]
    calc
      _ = (a ≫ v')⁻¹ * ((a ≫ f ≫ (qₚ).hom.hom) * (b ≫ f ≫ (qₚ).hom.hom)⁻¹) *
          (b ≫ f ≫ (qₚ).hom.hom) := by group
      _ = _ := by rw [← hh]; group)
  let c : P' ⟶ (Qₚ).X := Over.homMk s hs'
  have hc : toUnit V ≫ c = w := Over.OverMorphism.ext hs
  refine ⟨c, fun y h hy => ?_⟩
  have hlocal : (f * (toUnit V ≫ h)) ≫ (qₚ).hom.hom =
      v' * (toUnit V ≫ (c * (h ≫ (qₚ).hom.hom))) := by
    simp only [MonObj.mul_comp, MonObj.comp_mul, hc, w, Category.assoc]
    group
  rw [hlocal, map_mul, baseChangePointsEquiv_naturality]
  change baseChangePointsEquiv p Q V v' *
    ((Over.map p).map (toUnit V) ≫ baseChangePointsEquiv p Q P' (c * (h ≫ (qₚ).hom.hom))) = _
  rw [hy]
  simp only [v', MulEquiv.apply_symm_apply, MonObj.comp_mul,
    ← Category.assoc, comp_toUnit]
  exact congrArg (fun t : (Over.map p).obj V ⟶ Over.mk (𝟙 S) =>
    (r ≫ v) * (t ≫ y)) (comp_toUnit ((Over.map p).map (toUnit V)))

end CompatibleCover

section CompatibleFamily

variable {S : Scheme.{u}} {I : Type*} {S' : I → Scheme.{u}} {G Q : GroupScheme S}
    {U : Over S} (q : G ⟶ Q) (p : ∀ i, S' i ⟶ S) {V : ∀ i, Over (S' i)}
    (r : ∀ i, (Over.map (p i)).obj (V i) ⟶ U)

/-- If the local translates of the images of the quotient map over a family of
tests always contain a common base quotient point, a quotient trivialization
and trivializations over every member of the family can be corrected by
sections so that their images agree on each compatible cover. -/
theorem exists_compatible_quotient_trivializations_family [∀ i, EffectiveEpi (V i).hom]
    (hcoset : ∀ c : ∀ i, Over.mk (𝟙 (S' i)) ⟶ ((GroupScheme.baseChange (p i)).obj Q).X,
      ∃ y : Over.mk (𝟙 S) ⟶ Q.X, ∀ i,
        toUnit ((Over.map (p i)).obj (Over.mk (𝟙 (S' i)))) ≫ y ∈
          quotientPointTranslate q (p i) (c i))
    {ξ : Cocycle G U} (hv : (ξ.map q).IsTrivial)
    (hf : ∀ i, (ξ.baseChange (p i) (V i) (r i)).IsTrivial) :
    ∃ (v : U ⟶ Q.X) (f : ∀ i, V i ⟶ ((GroupScheme.baseChange (p i)).obj G).X),
      (∀ {Z : Over S} (a b : Z ⟶ U),
        (ξ.map q).toFun a b = (coboundary v).toFun a b) ∧
      (∀ i {Z : Over (S' i)} (a b : Z ⟶ V i),
        (ξ.baseChange (p i) (V i) (r i)).toFun a b = (coboundary (f i)).toFun a b) ∧
      ∀ i, baseChangePointsEquiv (p i) Q (V i)
        (f i ≫ ((GroupScheme.baseChange (p i)).map q).hom.hom) = r i ≫ v := by
  obtain ⟨v, hv⟩ := hv
  choose f hf using hf
  choose c hc using fun i => exists_quotient_correction q (p i) (r i) v hv (f i) (hf i)
  obtain ⟨y, hy⟩ := hcoset c
  choose h hh using hy
  refine ⟨v * (toUnit U ≫ y), fun i => f i * (toUnit (V i) ≫ h i), ?_, ?_, ?_⟩
  · intro Z a b
    rw [coboundary_mul_section']
    exact hv a b
  · intro i Z a b
    rw [coboundary_mul_section']
    exact hf i a b
  · intro i
    exact hc i y (h i) (hh i)

end CompatibleFamily

variable {k : Type u} [Field k] {G Q : GroupScheme (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
private theorem exists_quotient_cochain_lift'
    {L : Type u} [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (q : G ⟶ Q) [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (v : ringTest k L ⟶ Q.X) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E),
      FiniteDimensional k E ∧ Algebra.IsSeparable k E ∧
      ∃ (φ : L →ₐ[k] E) (g : ringTest k E ⟶ G.X),
        g ≫ q.hom.hom = ringTestMap k φ ≫ v := by
  let T : Over (Spec (CommRingCat.of L)) :=
    Over.mk (pullback.snd q.hom.hom.left v.left)
  let : Smooth T.hom := by
    change Smooth (pullback.snd q.hom.hom.left v.left)
    infer_instance
  let : Surjective T.hom := by
    change Surjective (pullback.snd q.hom.hom.left v.left)
    infer_instance
  let : Nonempty T.left := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
    obtain ⟨z, _⟩ := (inferInstance : Surjective T.hom).surj x
    exact ⟨z⟩
  obtain ⟨E, _, _, hfin, hsep, ⟨w⟩⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteSeparable_point_of_smooth (F := L) T
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  let : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional L E := hfin
  let : Algebra.IsSeparable L E := hsep
  let φ := IsScalarTower.toAlgHom k L E
  have hleft : w.left ≫ pullback.snd q.hom.hom.left v.left = (ringTestMap k φ).left :=
    Over.w w
  let g : ringTest k E ⟶ G.X := Over.homMk (w.left ≫ pullback.fst q.hom.hom.left v.left) (by
    rw [Category.assoc, ← Over.w q.hom.hom, pullback.condition_assoc,
      Over.w v, ← Category.assoc, hleft, Over.w (ringTestMap k φ)])
  refine ⟨E, inferInstance, inferInstance, FiniteDimensional.trans k L E,
    Algebra.IsSeparable.trans k L E, φ, g, ?_⟩
  apply Over.OverMorphism.ext
  change (w.left ≫ pullback.fst q.hom.hom.left v.left) ≫ q.hom.hom.left =
    (ringTestMap k φ).left ≫ v.left
  rw [Category.assoc, pullback.condition, ← Category.assoc, hleft]

/-- Let `q : G ⟶ Q` be smooth and surjective, and let `pᵢ : S'ᵢ ⟶ Spec k` be a
family of tests such that the local translates of the images of `q` always
contain a common base quotient point. Suppose that a kernel cocycle over a
finite separable extension is trivial once it is trivial after every base
change `pᵢ`. Then a cocycle of `G` over a finite separable extension whose
quotient image is trivial and whose base changes along every `pᵢ` are trivial
is itself trivial. -/
theorem isTrivial_of_quotient_and_baseChanges {I : Type*}
    {S' : I → Scheme.{u}} (p : ∀ i, S' i ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
    [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (hcoset : ∀ c : ∀ i, Over.mk (𝟙 (S' i)) ⟶ ((GroupScheme.baseChange (p i)).obj Q).X,
      ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Q.X, ∀ i,
        toUnit ((Over.map (p i)).obj (Over.mk (𝟙 (S' i)))) ≫ y ∈
          quotientPointTranslate q (p i) (c i))
    (hK : ∀ (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E]
      [Algebra.IsSeparable k E] (ζ : Cocycle (kernel q) (ringTest k E)),
      (∀ i, (ζ.baseChange (p i) _
        ((Over.mapPullbackAdj (p i)).counit.app (ringTest k E))).IsTrivial) →
      ζ.IsTrivial)
    {L : Type u} [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (ξ : Cocycle G (ringTest k L)) (hquot : (ξ.map q).IsTrivial)
    (hlocal : ∀ i, (ξ.baseChange (p i) _
      ((Over.mapPullbackAdj (p i)).counit.app (ringTest k L))).IsTrivial) :
    ξ.IsTrivial := by
  let U := ringTest k L
  let V := fun i => (Over.pullback (p i)).obj U
  let r := fun i => (Over.mapPullbackAdj (p i)).counit.app U
  let hp := fieldExtension_fpqc k L
  let : Surjective U.hom := hp.1
  let : Flat U.hom := hp.2.1
  let : QuasiCompact U.hom := hp.2.2
  let : ∀ i, EffectiveEpi (V i).hom := fun i => by
    change EffectiveEpi (pullback.snd U.hom (p i))
    infer_instance
  obtain ⟨v, f, hv, hf, hproj⟩ :=
    exists_compatible_quotient_trivializations_family q p r hcoset hquot hlocal
  obtain ⟨E, _, _, hfin, hsep, φ, g, hg⟩ := exists_quotient_cochain_lift' q v
  let : FiniteDimensional k E := hfin
  let : Algebra.IsSeparable k E := hsep
  let s := ringTestMap k φ
  let U' := ringTest k E
  have hquot' {Z : Over (Spec (CommRingCat.of k))} (a b : Z ⟶ U') :
      ((ξ.refine s).map q).toFun a b = (coboundary (g ≫ q.hom.hom)).toFun a b := by
    rw [hg]
    simpa only [map, refine_toFun, coboundary, Category.assoc, s] using hv (a ≫ s) (b ≫ s)
  have hbase : ∀ i, ((kernelTwist (ξ.refine s) q g hquot').baseChange (p i) _
      ((Over.mapPullbackAdj (p i)).counit.app U')).IsTrivial := by
    intro i
    let V' := (Over.pullback (p i)).obj U'
    let r' := (Over.mapPullbackAdj (p i)).counit.app U'
    let s' := (Over.pullback (p i)).map s
    let f' := s' ≫ f i
    let qF := (GroupScheme.baseChange (p i)).map q
    have hs : (Over.map (p i)).map s' ≫ r i = r' ≫ s :=
      (Over.mapPullbackAdj (p i)).counit.naturality s
    have hf' {Z : Over (S' i)} (a b : Z ⟶ V') :
        ((ξ.refine s).baseChange (p i) V' r').toFun a b = (coboundary f').toFun a b := by
      rw [baseChange_pullback_refine_toFun]
      simpa only [refine_toFun, coboundary, Category.assoc, f'] using hf i (a ≫ s') (b ≫ s')
    have hproj' :
        baseChangePointsEquiv (p i) Q V' (f' ≫ qF.hom.hom) = r' ≫ g ≫ q.hom.hom := by
      dsimp only [f', qF]
      rw [Category.assoc, baseChangePointsEquiv_naturality, hproj i, ← Category.assoc, hs,
        Category.assoc, hg]
    exact isTrivial_kernelTwist_baseChange (ξ.refine s) q g hquot' (p i) V' r' f' hf' hproj'
  have h := isTrivial_of_kernelTwist (ξ.refine s) q g hquot'
    (hK E (kernelTwist (ξ.refine s) q g hquot') hbase)
  let : Algebra L E := φ.toRingHom.toAlgebra
  obtain ⟨hs₁, hs₂, hs₃⟩ := fieldExtension_fpqc L E
  let : Surjective s.left := hs₁
  let : Flat s.left := hs₂
  let : QuasiCompact s.left := hs₃
  exact (isTrivial_refine_iff ξ s).mp h

end Langlands.GroupScheme.Cocycle

namespace Langlands.GroupScheme

open NumberField

variable {F : Type u} [Field F] [NumberField F]

/-- Let `G` be a smooth affine group over a number field `F`, let `q : G ⟶ D`
be a smooth surjective homomorphism onto a torus with simply connected kernel,
and let `i : P ⟶ G` be a homomorphism from a torus such that `i ≫ q` is
surjective. Then a cocycle on the algebraic-closure cover that is trivial at
every place of `F` and whose image under `q` is trivial is itself trivial. -/
theorem Cocycle.isTrivial_of_isTrivial_map_torus
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {P D : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : P.toGrp ⟶ G) (q : G ⟶ D.toGrp) [Smooth q.hom.hom.left] [Surjective q.hom.hom.left]
    (hP : IsTorus P.toGrp) (hD : IsTorus D.toGrp)
    (hsurj : Surjective (i ≫ q).hom.hom.left) (hK : IsSimplyConnected (kernel q))
    (ξ : Cocycle G (Over.mk (algebraBaseMap F (AlgebraicClosure F))))
    (hξ : ξ.LocallyTrivial) (hq : (ξ.map q).IsTrivial) : ξ.IsTrivial := by
  obtain ⟨R⟩ := Cocycle.exists_finiteGaloisRepresentative ξ hξ
  let p : ∀ w : RealPlaceIndex F, Spec (CommRingCat.of
      (Langlands.Global.placeCompletion F (.inl w.1))) ⟶ Spec (CommRingCat.of F) :=
    fun w => algebraBaseMap F (Langlands.Global.placeCompletion F (.inl w.1))
  have hquot : (R.cocycle.map q).IsTrivial := by
    have h₁ : ((R.cocycle.refine R.refinement).map q).IsTrivial :=
      Cocycle.IsTrivial.of_cohomologous (R.cohomologous.map q) hq
    have h₂ : ((R.cocycle.map q).refine R.refinement).IsTrivial :=
      Cocycle.IsTrivial.of_toFun_eq (fun _ _ => rfl) h₁
    obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
    let cover : Over (Spec (CommRingCat.of F)) :=
      Over.mk (algebraBaseMap F (AlgebraicClosure F))
    let : Surjective cover.hom := hs
    let : Flat cover.hom := hf
    let : QuasiCompact cover.hom := hqc
    exact Cocycle.IsTrivial.of_refine_fpqcCover R.refinement h₂
  have hcoset : ∀ c : ∀ w : RealPlaceIndex F,
      Over.mk (𝟙 (Spec (CommRingCat.of (Langlands.Global.placeCompletion F (.inl w.1))))) ⟶
        ((GroupScheme.baseChange (p w)).obj D.toGrp).X,
      ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ D.toGrp.X, ∀ w,
        toUnit ((Over.map (p w)).obj (Over.mk (𝟙 (Spec (CommRingCat.of
          (Langlands.Global.placeCompletion F (.inl w.1))))))) ≫ y ∈
          Cocycle.quotientPointTranslate q (p w) (c w) := by
    intro c
    obtain ⟨z, hz⟩ := realQuotientPointApproximation F hP hD (i ≫ q) hsurj c
    refine ⟨z, fun w => ?_⟩
    obtain ⟨x, hx⟩ := hz w
    let x' : Over.mk (𝟙 (Spec (CommRingCat.of
        (Langlands.Global.placeCompletion F (.inl w.1))))) ⟶
        ((GroupScheme.baseChange (p w)).obj P.toGrp).X := x
    have hx' : c w = baseChangeSectionHom (p w) D.toGrp z *
        (x' ≫ ((GroupScheme.baseChange (p w)).map (i ≫ q)).hom.hom) := hx
    refine ⟨x'⁻¹ ≫ ((GroupScheme.baseChange (p w)).map i).hom.hom, ?_⟩
    have key : c w * ((x'⁻¹ ≫ ((GroupScheme.baseChange (p w)).map i).hom.hom) ≫
        ((GroupScheme.baseChange (p w)).map q).hom.hom) =
        baseChangeSectionHom (p w) D.toGrp z := by
      rw [hx', Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp, GrpObj.inv_comp,
        mul_inv_cancel_right]
    change baseChangePointsEquiv (p w) D.toGrp _ (c w * _) = _
    rw [key, baseChangePointsEquiv_baseChangeSectionHom]
    exact congrArg (· ≫ z) (toUnit_unique _ _)
  have hdetect : ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      [Algebra.IsSeparable F E] (ζ : Cocycle (kernel q) (ringTest F E)),
      (∀ w, (ζ.baseChange (p w) _
        ((Over.mapPullbackAdj (p w)).counit.app (ringTest F E))).IsTrivial) →
      ζ.IsTrivial := by
    intro E _ _ _ _ ζ hζ
    have h : ζ.Cohomologous (Cocycle.coboundary 1) :=
      simplyConnectedRealPlacesInjectivity_of_hasse numberFieldHassePrinciple F (kernel q) hK
        E ζ (Cocycle.coboundary 1) fun w hw =>
          Cocycle.IsTrivial.cohomologous (hζ ⟨w, hw⟩)
            (Cocycle.IsTrivial.baseChange ⟨1, fun _ _ => rfl⟩ _ _ _)
    exact Cocycle.IsTrivial.of_cohomologous h.symm ⟨1, fun _ _ => rfl⟩
  have hlocal : ∀ w : RealPlaceIndex F, (R.cocycle.baseChange (p w) _
      ((Over.mapPullbackAdj (p w)).counit.app (ringTest F R.field))).IsTrivial :=
    fun w => R.locallyTrivial (.inl w.1)
  have hR : R.cocycle.IsTrivial :=
    Cocycle.isTrivial_of_quotient_and_baseChanges p q hcoset hdetect R.cocycle hquot hlocal
  exact Cocycle.IsTrivial.of_cohomologous R.cohomologous.symm (hR.refine R.refinement)

end Langlands.GroupScheme
