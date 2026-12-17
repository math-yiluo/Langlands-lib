import Langlands.GroupScheme.Descent.FiniteCoefficientGroup
import Langlands.GroupScheme.Descent.FiniteCoefficientHomGeneral
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Langlands.AlgebraicGeometry.DvrDominatingFiniteExtension
import Langlands.GroupScheme.SmoothConnectedSeparatedProof
import Langlands.AbelianScheme.ChevalleyRankDvrSpecialization
import Langlands.AbelianScheme.ChevalleyRankConnectedFibre
import Langlands.AbelianScheme.DvrAffineSubgroupRankBoundProof

/-! # Specialization of the affine Chevalley rank over a DVR -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)

namespace Langlands.AbelianScheme

set_option maxHeartbeats 800000

namespace AffineRankSpecialization

open GroupScheme.Descent GroupScheme.Descent.FiniteCoefficient AffineRankFibre

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem finite_of_fg [Algebra.IsAlgebraic K L] (T : Subalgebra K L) (hT : T.FG) :
    Module.Finite K T := by
  obtain ⟨s, hs, rfl⟩ := Subalgebra.fg_def.mp hT
  exact Algebra.finite_adjoin_of_finite_of_isIntegral hs fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem closed_descend {G H : GroupScheme (Spec (CommRingCat.of K))}
    (f : G ⟶ H)
    (hf : IsClosedImmersion ((GroupScheme.baseChange (Spec.algebraMap K L)).map f).hom.hom.left) :
    IsClosedImmersion f.hom.hom.left := by
  let b := Spec.algebraMap K L
  obtain ⟨hs, hfl, hc⟩ := GroupScheme.fieldExtension_fpqc K L
  have : Surjective b := hs
  have : Flat b := hfl
  have : QuasiCompact b := hc
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (GroupScheme.RelativeIdentityComponent.overPullback_isPullback b f.hom.hom)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hf

/-- Once both groups have models, descend a closed immersion to finite coefficients. -/
theorem exists_closed_model [Algebra.IsAlgebraic K L]
    {H G : GroupScheme (Spec (CommRingCat.of K))}
    [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (f : (GroupScheme.baseChange (Spec.algebraMap K L)).obj H ⟶
      (GroupScheme.baseChange (Spec.algebraMap K L)).obj G)
    (hf : IsClosedImmersion f.hom.hom.left) :
    ∃ (U : Subalgebra K L), Module.Finite K U ∧
      ∃ g : (GroupScheme.baseChange (Spec.algebraMap K U)).obj H ⟶
        (GroupScheme.baseChange (Spec.algebraMap K U)).obj G, IsClosedImmersion g.hom.hom.left := by
  obtain ⟨U, hU, -, g, hg⟩ := homGeneral K L H G f ∅
  have hfin := finite_of_fg U hU
  let : Field U := (isField_of_isIntegral_of_isField' (S := U) (Field.toIsField K)).toField
  refine ⟨U, hfin, g, closed_descend (L := L) g ?_⟩
  let a := Spec.algebraMap K U
  let b := Spec.algebraMap U L
  let c := Spec.algebraMap K L
  have w : b ≫ a = c := by
    dsimp [a, b, c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let e := pullbackComparison a b c w G
  have h : IsClosedImmersion (((GroupScheme.baseChange b).map g) ≫ e.hom).hom.hom.left := by
    rw [show (GroupScheme.baseChange b).map g ≫ e.hom = _ from hg]
    exact closed_comp (closed_iso (pullbackComparison a b c w H)) hf
  have : IsClosedImmersion e.hom.hom.hom.left := closed_iso e
  have : IsClosedImmersion (((GroupScheme.baseChange b).map g).hom.hom.left ≫
      e.hom.hom.hom.left) := h
  exact IsClosedImmersion.of_comp_isClosedImmersion
    ((GroupScheme.baseChange b).map g).hom.hom.left e.hom.hom.hom.left

/-- An affine smooth closed subgroup over an algebraic extension gives an affine
closed subgroup over a finite extension with the same geometric smooth dimension. -/
theorem finite_model [Algebra.IsAlgebraic K L]
    (G : GroupScheme (Spec (CommRingCat.of K))) [LocallyOfFinitePresentation G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
    (f : H ⟶ (GroupScheme.baseChange (Spec.algebraMap K L)).obj G)
    (hf : IsClosedImmersion f.hom.hom.left) {d : ℕ}
    (hd : SmoothOfRelativeDimension d H.X.hom) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : FiniteDimensional K F)
      (J : GroupScheme (Spec (CommRingCat.of F)))
      (j : J ⟶ (GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
      (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F)),
      IsClosedImmersion j.hom.hom.left ∧ IsAffineHom J.X.hom ∧
        SmoothOfRelativeDimension d ((GroupScheme.baseChange b).obj J).X.hom := by
  have : Smooth H.X.hom := SmoothOfRelativeDimension.smooth d _
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let D := groupModel K L H
  let T := D.coefficients
  have hT : Module.Finite K T := finite_of_fg T D.finite
  let : Field T := (isField_of_isIntegral_of_isField' (S := T) (Field.toIsField K)).toField
  have : Algebra.IsAlgebraic T L := Algebra.IsAlgebraic.tower_top (K := K) T
  let a := Spec.algebraMap K T
  let b := Spec.algebraMap T L
  have w : b ≫ a = Spec.algebraMap K L := by
    dsimp [a, b, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let e := pullbackComparison a b _ w G
  let g := D.iso.inv ≫ f ≫ e.inv
  have hg : IsClosedImmersion g.hom.hom.left :=
    closed_comp (closed_iso D.iso.symm) (closed_comp hf (closed_iso e.symm))
  have : IsAffineHom D.group.X.hom := D.affine
  have : LocallyOfFinitePresentation ((GroupScheme.baseChange a).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom a))
  obtain ⟨U, hU, j, hj⟩ := exists_closed_model (K := T) (L := L)
    (H := D.group) (G := (GroupScheme.baseChange a).obj G) g hg
  let : Field U := (isField_of_isIntegral_of_isField' (S := U) (Field.toIsField T)).toField
  let c := Spec.algebraMap T U
  let r := Spec.algebraMap U L
  have wc : c ≫ a = Spec.algebraMap K U := by
    dsimp [a, c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have wr : r ≫ c = b := by
    dsimp [r, c, b, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let J := (GroupScheme.baseChange c).obj D.group
  let e' := pullbackComparison a c _ wc G
  refine ⟨U, inferInstance, inferInstance, Module.Finite.trans T U, J, j ≫ e'.hom, r,
    closed_comp hj (closed_iso e'), ?_, ?_⟩
  · exact inferInstanceAs (IsAffineHom (pullback.snd D.group.X.hom c))
  · exact GeometricChevalley.dimension_iso
      (pullbackComparison c r b wr D.group ≪≫ D.iso.symm) hd

theorem bound_at {S : Scheme.{u}} (P : CommGroupScheme S) (hs : Smooth P.X.hom)
    (hc : GeometricallyConnected P.X.hom) {x : S} {n : ℕ}
    (hx : x ∈ chevalleyRankLocus P (fun _ t => t ≤ n))
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ S)
    (hsx : x ∈ Set.range s) :
    ∃ (A : AbelianScheme (Spec (CommRingCat.of k)))
      (q : (GroupScheme.baseChange s).obj P.toGrp ⟶ A.toGrp) (t : ℕ),
      SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom ∧ t ≤ n := by
  obtain ⟨l, _, _, u, a', t', ⟨y, rfl⟩, hu, ht'⟩ := hx
  obtain ⟨z, hz⟩ := hsx
  have he : Set.range s = Set.range u := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨y, hz.symm.trans (congrArg s (Subsingleton.elim z v))⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨z, hz.trans (congrArg u (Subsingleton.elim y v))⟩
  obtain ⟨a, t, h⟩ := exists_chevalleyRanks_baseChange P hs k s
  have ht := ((chevalleyRanksWellDefined S P hs).2.1 k s l u a t a' t' he h hu).2
  obtain ⟨A, q, hq, -⟩ := quotient_at P hs hc s h
  exact ⟨A, q, t, hq, ht.trans_le ht'⟩

open Langlands.AlgebraicGeometry.DvrDominatingFiniteExtension
open IsLocalRing

theorem dominating_dvr (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra (FractionRing R) F] [FiniteDimensional (FractionRing R) F] :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : Algebra V F) (_ : IsFractionRing V F)
      (v : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R)),
      v (closedPoint V) = closedPoint R ∧
      Spec.algebraMap V F ≫ v = Spec.algebraMap (FractionRing R) F ≫ Spec.algebraMap R (FractionRing R) := by
  let K := FractionRing R
  let u := (algebraMap K F).comp (algebraMap R K)
  let V := dominatingValuationSubring R F
  obtain ⟨hd, hv, hdom⟩ := dominatingValuationSubring_spec R F
  let j : R →+* V := u.codRestrict V hv
  have hj : ∀ r : R, (j r : F) = u r := fun _ => rfl
  have hloc : IsLocalHom j := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h₂ : u a ∈ V.nonunits := (hdom a).mp ((mem_maximalIdeal _).mpr hna)
    rw [← hj, ValuationSubring.coe_mem_nonunits_iff] at h₂
    exact (mem_maximalIdeal _).mp h₂ ha
  refine ⟨V, inferInstance, inferInstance, hd, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom j), IsLocalRing.comap_closedPoint j, ?_⟩
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem compare_model {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (P : CommGroupScheme (Spec (CommRingCat.of R))) (hs : Smooth P.X.hom)
    (hc : GeometricallyConnected P.X.hom) (hsep : IsSeparated P.X.hom)
    {n : ℕ} (hx : closedPoint R ∈ chevalleyRankLocus P (fun _ t => t ≤ n))
    (F : Type u) [Field F] [Algebra (FractionRing R) F] [FiniteDimensional (FractionRing R) F]
    (J : GroupScheme (Spec (CommRingCat.of F)))
    (j : J ⟶ (GroupScheme.baseChange (Spec.algebraMap (FractionRing R) F)).obj
      ((GroupScheme.baseChange (Spec.algebraMap R (FractionRing R))).obj P.toGrp))
    (hj : IsClosedImmersion j.hom.hom.left) (ha : IsAffineHom J.X.hom)
    {E : Type u} [Field E] (b : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of F)) {d : ℕ}
    (hd : SmoothOfRelativeDimension d ((GroupScheme.baseChange b).obj J).X.hom) : d ≤ n := by
  obtain ⟨V, _, _, _, _, _, v, hv, hw⟩ := dominating_dvr R F
  let G := (GroupScheme.baseChange v).obj P.toGrp
  let Y := Spec (CommRingCat.of V)
  let y : Y := closedPoint V
  let k := AlgebraicClosure (Y.residueField y)
  let s : Spec (CommRingCat.of k) ⟶ Y :=
    Spec.algebraMap (Y.residueField y) k ≫ Y.fromSpecResidueField y
  have hsy : closedPoint R ∈ Set.range (s ≫ v) := by
    refine ⟨closedPoint k, ?_⟩
    change v (Y.fromSpecResidueField y (Spec.algebraMap (Y.residueField y) k (closedPoint k))) = _
    rw [Scheme.fromSpecResidueField_apply]
    exact hv
  obtain ⟨A, q, t, ht, htn⟩ := bound_at P hs hc hx (s ≫ v) hsy
  let e := pullbackComparison v s _ rfl P.toGrp
  let r : (GroupScheme.baseChange s).obj G ⟶ A.toGrp := e.hom ≫ q
  have hr := GeometricChevalley.dimension_iso
    (GroupScheme.kernelSquareIso r q e (Iso.refl _) (Category.comp_id _).symm) ht
  let e' := GroupScheme.baseChangeCompIso (Spec.algebraMap R (FractionRing R))
    (Spec.algebraMap (FractionRing R) F) P.toGrp
  let e'' := pullbackComparison v (Spec.algebraMap V F) _ hw P.toGrp
  have : QuasiCompact P.X.hom := qc P.toGrp hs hc
  exact (dvrAffineSubgroupRankBound V F G
    (inferInstanceAs (LocallyOfFiniteType (pullback.snd P.X.hom v)))
    (inferInstanceAs (QuasiCompact (pullback.snd P.X.hom v)))
    (inferInstanceAs (IsSeparated (pullback.snd P.X.hom v)))
    J (j ≫ (e'.symm ≪≫ e''.symm).hom) (closed_comp hj (closed_iso _)) ha E b d hd
    k s A r t hr).trans htn

theorem specialize {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (P : CommGroupScheme (Spec (CommRingCat.of R))) (hs : Smooth P.X.hom)
    (hc : GeometricallyConnected P.X.hom) (hsep : IsSeparated P.X.hom)
    {n : ℕ} (hx : closedPoint R ∈ chevalleyRankLocus P (fun _ t => t ≤ n)) :
    (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ chevalleyRankLocus P (fun _ t => t ≤ n) := by
  let k := FractionRing R
  let E := AlgebraicClosure k
  let u := Spec.algebraMap R k
  let b := Spec.algebraMap k E
  let x : Spec (CommRingCat.of E) := (⟨⊥, inferInstance⟩ : PrimeSpectrum E)
  have hx' : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ Set.range (b ≫ u) := by
    refine ⟨x, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (algebraMap R k) (Ideal.comap (algebraMap k E) ⊥) = ⊥
    rw [Ideal.comap_bot_of_injective _ (algebraMap k E).injective,
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective R k)]
  obtain ⟨a, t, ht⟩ := exists_chevalleyRanks_baseChange P hs E (b ≫ u)
  refine ⟨E, inferInstance, inferInstance, b ≫ u, a, t, hx', ht, ?_⟩
  obtain ⟨A, q, hd, ha⟩ := quotient_at P hs hc (b ≫ u) ht
  let G := (GroupScheme.baseChange u).obj P.toGrp
  let e := GroupScheme.baseChangeCompIso u b P.toGrp
  have : LocallyOfFinitePresentation G.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd P.X.hom u))
  obtain ⟨F, _, _, _, J, j, c, hj, hJ, hd'⟩ := finite_model (K := k) (L := E) G
    (GroupScheme.kernelι q ≫ e.hom)
    (closed_comp (GroupScheme.kernelι_isClosedImmersion q) (closed_iso e)) hd
  exact compare_model P hs hc hsep hx F J j hj hJ c hd'

end AffineRankSpecialization

theorem chevalleyRankDvrSpecialization : ChevalleyRankDvrSpecializationStatement.{u} := by
  intro R _ _ P hs hc n hx
  exact AffineRankSpecialization.specialize P hs hc (GroupScheme.smoothConnectedSeparated P.toGrp hs hc) hx

end Langlands.AbelianScheme
