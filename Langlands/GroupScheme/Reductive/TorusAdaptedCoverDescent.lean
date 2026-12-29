import Langlands.GroupScheme.Reductive.TorusFixingInnerBasePoint
import Langlands.GroupScheme.Torus.RelativeTorusImageFactorizationProof
import Langlands.GroupScheme.Adjoint.RelativeExistenceProof
import Langlands.GroupScheme.Adjoint.RelativeReductivity
import Langlands.GroupScheme.IntegralCocycleVanishing
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality
import Langlands.GroupScheme.AutomorphicAction.FppfCenterQuotient
import Langlands.GroupScheme.SectionedWeilInnerDescent
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.FibrewiseMaximalBaseChange

/-! # Descent of torus-compatible isomorphisms of reductive groups from an fpqc cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

section BaseChangePoints

variable {S S' : Scheme.{u}} (b : S' ⟶ S)

/-- Projection of base-changed points commutes with base-changed homomorphisms. -/
theorem baseChangePointsEquiv_comp_baseChange_map {G H : GroupScheme S} (f : G ⟶ H)
    (T : Over S') (x : T ⟶ ((GroupScheme.baseChange b).obj G).X) :
    baseChangePointsEquiv b H T (x ≫ ((GroupScheme.baseChange b).map f).hom.hom) =
      baseChangePointsEquiv b G T x ≫ f.hom.hom :=
  Adjunction.homEquiv_naturality_right_symm _ _ _

namespace AutomorphicAction

/-- Faithfulness on all tests over `S` gives faithfulness of the base-changed action on all
tests over `S'`. -/
theorem IsFaithful.baseChange {A G : GroupScheme S} {a : AutomorphicAction A G}
    (ha : a.IsFaithful) : (a.baseChange b).IsFaithful := by
  intro T x y hxy
  apply (baseChangePointsEquiv b A T).injective
  apply ha
  intro W t g
  let W' : Over S' := Over.mk (t.left ≫ T.hom)
  let t' : W' ⟶ T := Over.homMk t.left rfl
  let iW : (Over.map b).obj W' ≅ W := Over.isoMk (Iso.refl _) (by
    have h := Over.w t
    simp only [Over.map_obj_hom] at h
    simp [W', h])
  have ht : (Over.map b).map t' = iW.hom ≫ t := by
    apply Over.OverMorphism.ext
    simp [iW, t']
  have key := congrArg (baseChangePointsEquiv b G W')
    (hxy t' ((baseChangePointsEquiv b G W').symm (iW.hom ≫ g)))
  rw [baseChangePointsEquiv_act, baseChangePointsEquiv_act, baseChangePointsEquiv_naturality,
    baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply, ht] at key
  have key' := congrArg (fun z => iW.inv ≫ z) key
  simp only [a.naturality, Category.assoc, Iso.inv_hom_id_assoc] at key'
  exact key'

/-- If the image of each torus point acts as conjugation by the torus point, the same holds
after base change. -/
theorem baseChange_act_comp {A G : GroupScheme S} {T : CommGroupScheme S}
    (a : AutomorphicAction A G) (i : T.toGrp ⟶ G) (π : T.toGrp ⟶ A)
    (hπ : ∀ (V : Over S) (t : V ⟶ T.X) (g : V ⟶ G.X),
      a.act (t ≫ π.hom.hom) g = (t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹)
    (V : Over S') (t : V ⟶ ((CommGroupScheme.baseChange b).obj T).X)
    (g : V ⟶ ((GroupScheme.baseChange b).obj G).X) :
    (a.baseChange b).act (t ≫ ((GroupScheme.baseChange b).map π).hom.hom) g =
      (t ≫ ((GroupScheme.baseChange b).map i).hom.hom) * g *
        (t ≫ ((GroupScheme.baseChange b).map i).hom.hom)⁻¹ := by
  apply (baseChangePointsEquiv b G V).injective
  rw [baseChangePointsEquiv_act, baseChangePointsEquiv_comp_baseChange_map, map_mul, map_mul,
    map_inv, baseChangePointsEquiv_comp_baseChange_map]
  exact hπ _ _ _

end AutomorphicAction

end BaseChangePoints

namespace LocalGroupIso

variable {S : Scheme.{u}} {G H : GroupScheme S} {U : Over S}

/-- Projection of cover points commutes with base-changed homomorphisms. -/
theorem coverPointsEquiv_comp_map (f : G ⟶ H) {Z : Over S} (b : Z ⟶ U)
    (x : coverTest b ⟶ ((GroupScheme.baseChange U.hom).obj G).X) :
    coverPointsEquiv H b (x ≫ ((GroupScheme.baseChange U.hom).map f).hom.hom) =
      coverPointsEquiv G b x ≫ f.hom.hom := by
  change (coverTestIso b).inv ≫
      baseChangePointsEquiv U.hom H (coverTest b) (x ≫ _) =
    ((coverTestIso b).inv ≫ baseChangePointsEquiv U.hom G (coverTest b) x) ≫ f.hom.hom
  rw [baseChangePointsEquiv_comp_baseChange_map, Category.assoc]

/-- An isomorphism over the cover carrying one base-changed homomorphism to another gives
local isomorphisms carrying the first homomorphism to the second on all points. -/
theorem ofBaseChangeIso_toFun_comp {T : CommGroupScheme S} (i : T.toGrp ⟶ G)
    (k : T.toGrp ⟶ H)
    (Φ : (GroupScheme.baseChange U.hom).obj G ≅ (GroupScheme.baseChange U.hom).obj H)
    (hΦ : (GroupScheme.baseChange U.hom).map i ≫ Φ.hom =
      (GroupScheme.baseChange U.hom).map k)
    {Z : Over S} (b : Z ⟶ U) (t : Z ⟶ T.X) :
    (ofBaseChangeIso Φ).toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom := by
  obtain ⟨y, rfl⟩ := (coverPointsEquiv T.toGrp b).surjective t
  rw [← coverPointsEquiv_comp_map]
  have h2 : y ≫ ((GroupScheme.baseChange U.hom).map i).hom.hom ≫ Φ.hom.hom.hom =
      y ≫ ((GroupScheme.baseChange U.hom).map k).hom.hom := by
    rw [← hΦ]
    rfl
  change coverPointsEquiv H b ((coverPointsEquiv G b).symm
      (coverPointsEquiv G b (y ≫ _)) ≫ Φ.hom.hom.hom) = _
  rw [MulEquiv.symm_apply_apply, Category.assoc, h2, coverPointsEquiv_comp_map]

/-- Local isomorphisms carrying a homomorphism `i` to `k` on all points give an actual
isomorphism over the cover carrying the base change of `i` to that of `k`. -/
theorem comp_toBaseChangeIso_hom {T : CommGroupScheme S} (e : LocalGroupIso G H U)
    (i : T.toGrp ⟶ G) (k : T.toGrp ⟶ H)
    (he : ∀ {Z : Over S} (b : Z ⟶ U) (t : Z ⟶ T.X),
      e.toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom) :
    (GroupScheme.baseChange U.hom).map i ≫ e.toBaseChangeIso.hom =
      (GroupScheme.baseChange U.hom).map k := by
  apply hom_ext_points
  intro V x
  apply (baseChangePointsEquiv U.hom H V).injective
  change baseChangePointsEquiv U.hom H V
      ((x ≫ ((GroupScheme.baseChange U.hom).map i).hom.hom) ≫
        e.toBaseChangeIso.hom.hom.hom) = _
  rw [e.toBaseChangeIso_hom_points, baseChangePointsEquiv_comp_baseChange_map, he,
    baseChangePointsEquiv_comp_baseChange_map]

/-- A base point over `Z` whose action relates the two pulled-back isomorphisms represents the
discrepancy of the corresponding pair of cover points. -/
theorem representsDiscrepancy_of_basePointIso {D : GroupScheme S} (e : LocalGroupIso G H U)
    (a : AutomorphicAction D G) {Z : Over S} (b c : Z ⟶ U)
    (x : Over.mk (𝟙 Z.left) ⟶ ((GroupScheme.baseChange Z.hom).obj D).X)
    (hx : (a.baseChange Z.hom).basePointIso x ≪≫ (e.refine b).toBaseChangeIso =
      (e.refine c).toBaseChangeIso) :
    e.RepresentsDiscrepancy a b c (baseChangeBasePointsEquiv Z.hom D x) := by
  have htw := toBaseChangeIso_twist (e.refine b) a (baseChangeBasePointsEquiv Z.hom D x)
  rw [MulEquiv.symm_apply_apply, hx] at htw
  have heq : (e.refine b).twist a (baseChangeBasePointsEquiv Z.hom D x) = e.refine c := by
    rw [← ofBaseChangeIso_toBaseChangeIso ((e.refine b).twist a _), htw,
      ofBaseChangeIso_toBaseChangeIso]
  intro W t g
  exact congrArg (fun f : LocalGroupIso G H Z => f.toFun t g) heq

/-- Two pulled-back isomorphisms carrying the same torus to the same homomorphism differ by an
automorphism fixing the base-changed torus. -/
theorem comp_toBaseChangeIso_trans_symm {T : CommGroupScheme S} (e : LocalGroupIso G H U)
    (i : T.toGrp ⟶ G) (k : T.toGrp ⟶ H)
    (he : ∀ {Z : Over S} (b : Z ⟶ U) (t : Z ⟶ T.X),
      e.toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom)
    {Z : Over S} (b c : Z ⟶ U) :
    (GroupScheme.baseChange Z.hom).map i ≫
        ((e.refine c).toBaseChangeIso ≪≫ (e.refine b).toBaseChangeIso.symm).hom =
      (GroupScheme.baseChange Z.hom).map i := by
  have hb := (e.refine b).comp_toBaseChangeIso_hom i k (fun d t => he (d ≫ b) t)
  have hc := (e.refine c).comp_toBaseChangeIso_hom i k (fun d t => he (d ≫ c) t)
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hc, ← hb, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Inner discrepancies by a torus image.** Let `e` be a natural family of local
isomorphisms from a reductive group `G` to `H` carrying a closed fibrewise maximal torus
`i : T → G` to a fixed homomorphism `k : T → H` on all points. If a group `D` acts faithfully
on `G` with the image `π(t)` of each torus point acting as conjugation by `i(t)`, then any two
local isomorphisms of the family differ by the action of a point of `D`. -/
theorem hasInnerDiscrepancy_of_torus {T : CommGroupScheme S} (e : LocalGroupIso G H U)
    (hG : IsReductive G) (i : T.toGrp ⟶ G) (hT : RelativeTorus.IsTorus T.toGrp)
    (hi : IsClosedSubgroup i) (hmax : IsFibrewiseMaximalTorus i) (k : T.toGrp ⟶ H)
    (he : ∀ {Z : Over S} (b : Z ⟶ U) (t : Z ⟶ T.X),
      e.toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom)
    {D : GroupScheme S} (π : T.toGrp ⟶ D) (a : AutomorphicAction D G) (ha : a.IsFaithful)
    (hπ : ∀ (V : Over S) (t : V ⟶ T.X) (g : V ⟶ G.X),
      a.act (t ≫ π.hom.hom) g = (t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹) :
    e.HasInnerDiscrepancy a := by
  let := hG.smooth
  let := hG.isAffineHom
  intro Z b c
  have hmaxZ : IsFibrewiseMaximalTorus (T := (CommGroupScheme.baseChange Z.hom).obj T)
      ((GroupScheme.baseChange Z.hom).map i) :=
    hmax.baseChange Z.hom
  have h1 : IsReductive ((GroupScheme.baseChange Z.hom).obj G) := hG.baseChange Z.hom
  have h2 : RelativeTorus.IsTorus ((CommGroupScheme.baseChange Z.hom).obj T).toGrp :=
    hT.baseChange Z.hom
  have h3 : IsClosedSubgroup ((GroupScheme.baseChange Z.hom).map i) := hi.baseChange Z.hom
  have h5 : (a.baseChange Z.hom).IsFaithful := ha.baseChange Z.hom
  have h6 := a.baseChange_act_comp Z.hom i π hπ
  have h7 : (GroupScheme.baseChange Z.hom).map i ≫
        ((e.refine c).toBaseChangeIso ≪≫ (e.refine b).toBaseChangeIso.symm).hom =
      (GroupScheme.baseChange Z.hom).map i :=
    @comp_toBaseChangeIso_trans_symm S G H U T e i k @he Z b c
  obtain ⟨x, hx⟩ := exists_basePointIso_eq_of_comp_eq
    (T := (CommGroupScheme.baseChange Z.hom).obj T) h1 _ h2 h3 hmaxZ _ _ h5 h6 _ h7
  refine ⟨baseChangeBasePointsEquiv Z.hom D x, e.representsDiscrepancy_of_basePointIso a b c x ?_⟩
  rw [hx, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end LocalGroupIso

section TorusAction

variable {S : Scheme.{u}}

/-- If the image of each torus point acts as conjugation by the torus point and the map from the
torus is faithfully flat of finite presentation, then every point acts trivially on torus
points. -/
theorem AutomorphicAction.act_comp_torus {G D : GroupScheme S} {T : CommGroupScheme S}
    (i : T.toGrp ⟶ G) (π : T.toGrp ⟶ D) [Flat π.hom.hom.left] [Surjective π.hom.hom.left]
    [LocallyOfFinitePresentation π.hom.hom.left] (a : AutomorphicAction D G)
    (hπ : ∀ (V : Over S) (t : V ⟶ T.X) (g : V ⟶ G.X),
      a.act (t ≫ π.hom.hom) g = (t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹)
    {Z : Over S} (d : Z ⟶ D.X) (s : Z ⟶ T.X) :
    a.act d (s ≫ i.hom.hom) = s ≫ i.hom.hom := by
  apply AutomorphicAction.hom_ext_of_fppf_local_quotient_lift π d
  intro V b h hb
  have hs : b ≫ s ≫ i.hom.hom = (b ≫ s) ≫ i.hom.hom := (Category.assoc _ _ _).symm
  rw [a.naturality, hb, hπ, hs, ← GrpObj.inv_comp, ← MonObj.mul_comp, ← MonObj.mul_comp,
    mul_inv_cancel_comm]

end TorusAction

namespace LocalGroupIso

variable {S : Scheme.{u}} {G H : GroupScheme S} {U : Over S}

/-- The descent of an independent family of local isomorphisms carrying a homomorphism `i` to
`k` on all points carries `i` to `k`. -/
theorem comp_descend_hom {T : CommGroupScheme S} (e : LocalGroupIso G H U)
    [QuasiCompact U.hom] [Flat U.hom] [Surjective U.hom] (hind : e.IsIndependent)
    (i : T.toGrp ⟶ G) (k : T.toGrp ⟶ H)
    (he : ∀ {Z : Over S} (b : Z ⟶ U) (t : Z ⟶ T.X),
      e.toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom) :
    i ≫ (e.descend hind).hom = k := by
  apply hom_ext_points
  intro Z t
  change t ≫ (i.hom.hom ≫ (e.toLocalGroupHom.descend hind).hom.hom) = t ≫ k.hom.hom
  rw [← Category.assoc, LocalGroupHom.comp_descend]
  apply Over.OverMorphism.ext
  have : EffectiveEpi (fst Z U).left := by
    change EffectiveEpi (CategoryTheory.Limits.pullback.fst Z.hom U.hom)
    infer_instance
  apply (cancel_epi (fst Z U).left).mp
  have h : fst Z U ≫ e.toLocalGroupHom.value hind (t ≫ i.hom.hom) =
      fst Z U ≫ t ≫ k.hom.hom := by
    rw [LocalGroupHom.value_fac]
    change e.toFun (snd Z U) (fst Z U ≫ t ≫ i.hom.hom) = _
    rw [← Category.assoc, he]
    exact Category.assoc _ _ _
  exact congrArg (fun q => q.left) h

end LocalGroupIso


/-- **Torus-compatible descent over a complete local base.** -/
theorem exists_torusIso_of_cover (R : Type u) [CommRing R] (I : Ideal R) [I.IsMaximal]
    [Finite (R ⧸ I)] [IsAdicComplete I R] {G H : GroupScheme (Spec (CommRingCat.of R))}
    (hG : IsReductive G) {T : CommGroupScheme (Spec (CommRingCat.of R))}
    (i : T.toGrp ⟶ G) (k : T.toGrp ⟶ H) (hT : RelativeTorus.IsTorus T.toGrp)
    (hi : IsClosedSubgroup i) (hmax : IsFibrewiseMaximalTorus i)
    (U : Over (Spec (CommRingCat.of R))) [IsAffine U.left] [Flat U.hom] [Surjective U.hom]
    [QuasiCompact U.hom]
    (Φ : (GroupScheme.baseChange U.hom).obj G ≅ (GroupScheme.baseChange U.hom).obj H)
    (hΦ : (GroupScheme.baseChange U.hom).map i ≫ Φ.hom =
      (GroupScheme.baseChange U.hom).map k) :
    ∃ Ψ : G ≅ H, i ≫ Ψ.hom = k := by
  obtain ⟨A, q, hA, hq⟩ := relativeAdjointQuotientExistence _ G hG
  have hrq := hq.isRelativeAdjointQuotient hG
  have hAred := hrq.isReductive_target
  have := hAred.smooth
  obtain ⟨D, π, j, hD, hj, hπf, hπs, hπl, hπj⟩ :=
    relativeTorusImageFactorization _ T A (i ≫ q) hT hA inferInstance
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let aD := hrq.innerAction.restrict j
  have haD : aD.IsFaithful :=
    AutomorphicAction.IsFaithful.restrict_mono
      (AutomorphicAction.isFaithful_of_isFppfQuotient_center hq hrq.innerAction
        hrq.innerAction_restrict) j
  have hc : π.hom.hom ≫ j.hom.hom = i.hom.hom ≫ q.hom.hom :=
    congrArg (fun f => f.hom.hom) hπj
  have hπD : ∀ (V : Over (Spec (CommRingCat.of R))) (t : V ⟶ T.X) (g : V ⟶ G.X),
      aD.act (t ≫ π.hom.hom) g = (t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹ := by
    intro V t g
    rw [AutomorphicAction.restrict_act, Category.assoc, hc, ← Category.assoc,
      AutomorphicAction.act_lift_of_restrict_eq_conjugation hrq.innerAction
        hrq.innerAction_restrict]
  let e := LocalGroupIso.ofBaseChangeIso Φ
  have he : ∀ {Z : Over (Spec (CommRingCat.of R))} (b : Z ⟶ U) (t : Z ⟶ T.X),
      e.toFun b (t ≫ i.hom.hom) = t ≫ k.hom.hom :=
    fun b t => LocalGroupIso.ofBaseChangeIso_toFun_comp i k Φ hΦ b t
  have hdisc : e.HasInnerDiscrepancy aD :=
    e.hasInnerDiscrepancy_of_torus hG i hT hi hmax k @he π aD @haD hπD
  have := hD.smooth
  have := hD.isAffineHom
  have hconn : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap R (R ⧸ I))).obj D.toGrp).X.left := by
    let := Ideal.Quotient.field I
    exact IsTorus.connectedSpace (RelativeTorus.IsTorus.isTorus (hD.baseChange _))
  obtain ⟨f, hf⟩ := integralCocycleVanishing R I D.toGrp hconn U (e.innerCocycle aD @haD @hdisc)
  have hind : (e.twist aD f).IsIndependent :=
    e.twist_isIndependent aD _ (e.innerCocycle_hasDiscrepancy aD @haD @hdisc) f @hf
  have := hπf
  have := hπs
  have := hπl
  refine ⟨(e.twist aD f).descend hind, ?_⟩
  apply LocalGroupIso.comp_descend_hom _ hind i k
  intro Z b t
  change e.toFun b (aD.act (b ≫ f) (t ≫ i.hom.hom)) = _
  rw [AutomorphicAction.act_comp_torus i π aD hπD, he]

end Langlands.GroupScheme
