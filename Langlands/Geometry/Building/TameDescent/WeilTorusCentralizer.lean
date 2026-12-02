import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.GroupScheme.Rational.CommSplitTorusConjugacy
import Langlands.GroupScheme.Rational.ConnectedGroupUnirationalityReduction
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.RationalCharacterSeparation
import Langlands.GroupScheme.Torus.TorusUnirationalityProof
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt

/-! # Centralizing a split torus under the Weil point comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Geometry.Building

section RationalDetection

variable {k : Type u} [Field k] [Infinite k]
  {G U V : GroupScheme (Spec (CommRingCat.of k))}

/-- For two connected reductive source groups over an infinite field, commutation on
rational point pairs gives a trivial commutator morphism. -/
theorem commutatorMap_eq_one_of_rationalCommute [IsAffineHom G.X.hom]
    (hU : IsConnectedReductive U) (hV : IsConnectedReductive V) (i : U ⟶ G) (j : V ⟶ G)
    (hComm : ∀ (x : rationalPoints U) (y : rationalPoints V),
      Commute (rationalPoints.map i x) (rationalPoints.map j y)) :
    commutatorMap i j = 1 := by
  have hProd := DirectProduct.isConnectedReductive_tensor hU hV
  have : Smooth (U.X ⊗ V.X).hom := hProd.smooth
  have : IsReduced (U.X ⊗ V.X).left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
      (U.X ⊗ V.X).left (U.X ⊗ V.X).hom
  have hDense := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality _ hProd).hasDenseRationalPoints
  refine hom_ext_of_denseRationalPoints hDense fun z => ?_
  rw [MonObj.comp_one, commutatorMap_points]
  let x := rationalPoints.map i (z ≫ fst U.X V.X)
  let y := rationalPoints.map j (z ≫ snd U.X V.X)
  change x * y * x⁻¹ * y⁻¹ = 1
  have hxy : Commute x y := hComm (z ≫ fst _ _) (z ≫ snd _ _)
  rw [hxy.eq, mul_inv_cancel_right, mul_inv_cancel]

/-- The all-test centralizer contains a connected reductive subgroup if the
two images commute on rational point pairs. -/
theorem range_le_torusCentralizer_of_rationalCommute
    [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsConnectedReductive S.toGrp) (hV : IsConnectedReductive V)
    (i : S.toGrp ⟶ G) (j : V ⟶ G)
    (hComm : ∀ (x : rationalPoints V) (y : rationalPoints S.toGrp),
      Commute (rationalPoints.map j x) (rationalPoints.map i y)) :
    SubgroupFunctor.range j ≤ torusCentralizer i := by
  have h := commutatorMap_eq_one_of_rationalCommute hV hS j i hComm
  intro T x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  intro T' a y
  have he := commutatorMap_lift j i (a ≫ z) y
  rw [h, MonObj.comp_one, Category.assoc] at he
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he.symm)

end RationalDetection

section ScalarExtension

variable {k l : Type u} [Field k] [Field l] [Algebra k l]

/-- Agreement on scalar extensions of a dense family of rational points
determines a homomorphism from a reduced base change. -/
private theorem hom_ext_rationalExtend
    (U : GroupScheme (Spec (CommRingCat.of k)))
    {V : GroupScheme (Spec (CommRingCat.of l))}
    [IsReduced (baseChanged k l U).X.left] [IsSeparated V.X.hom]
    (hD : HasDenseRationalPoints k U.X)
    {f g : baseChanged k l U ⟶ V}
    (h : ∀ z : rationalPoints U, rationalPoints.map f (rationalExtend k l U z) =
      rationalPoints.map g (rationalExtend k l U z)) : f = g := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact RationalCharacterSeparation.ext_of_dense_iUnion_range V.X.hom
    ((Over.w f.hom.hom).trans (Over.w g.hom.hom).symm)
    (fun z => (rationalExtend k l U z).left)
    (RationalCharacterSeparation.dense_iUnion_range_rationalExtend k l U hD)
    (fun z => congrArg (fun q => q.left) (h z))

variable [Infinite k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The extended ground-field points of a split torus detect its centralizer over
the extension field. -/
theorem mem_torusCentralizer_of_commute_rationalExtend
    (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G)
    (y : rationalPoints (baseChanged k l G))
    (hy : ∀ x : rationalPoints S.toGrp,
      Commute y (rationalExtend k l G (rationalPoints.map i x))) :
    y ∈ (torusCentralizer (T := (CommGroupScheme.baseChange (baseMap k l)).obj S)
      ((GroupScheme.baseChange (baseMap k l)).map i)).carrier _ := by
  let iL : baseChanged k l S.toGrp ⟶ baseChanged k l G :=
    (GroupScheme.baseChange (baseMap k l)).map i
  let e := (baseChanged k l G).innerIso y
  have hR : IsConnectedReductive S.toGrp := hS.isConnectedReductive
  have : IsIntegral (baseChanged k l S.toGrp).X.left := (hS.baseChange (baseMap k l)).isIntegral
  have hD := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality S.toGrp hR).hasDenseRationalPoints
  have he : iL ≫ e.hom = iL := by
    apply hom_ext_rationalExtend S.toGrp hD
    intro z
    have hc : Commute y (rationalPoints.map iL (rationalExtend k l S.toGrp z)) :=
      (rationalExtend_map k l i z) ▸ hy z
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    change (y * rationalPoints.map iL (rationalExtend k l S.toGrp z)) * y⁻¹ =
      rationalPoints.map iL (rationalExtend k l S.toGrp z)
    rw [hc.eq, mul_inv_cancel_right]
  exact (mem_torusCentralizer_base_iff
    (T := (CommGroupScheme.baseChange (baseMap k l)).obj S) iL y).mpr he

variable {H Z : GroupScheme (Spec (CommRingCat.of k))}

/-- Points in the Weil restriction that commute with the embedded split torus
evaluate into its original centralizer over the extension field. -/
theorem weilPoint_mem_centralizerRange (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G)
    (j : Z ⟶ G) (hj : (torusCentralizer i).IsRepresentedBy j)
    (e : rationalPoints H ≃* rationalPoints (baseChanged k l G)) (c : G ⟶ H)
    (hc : ∀ x, e (rationalPoints.map c x) = rationalExtend k l G x)
    (y : rationalPoints H)
    (hy : ∀ x : rationalPoints S.toGrp, Commute y (rationalPoints.map (i ≫ c) x)) :
    e y ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map j)).range := by
  have hm := mem_torusCentralizer_of_commute_rationalExtend hS i (e y) fun x => by
    have h := (hy x).map e
    have hx : rationalPoints.map (i ≫ c) x =
        rationalPoints.map c (rationalPoints.map i x) := by
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rwa [hx, hc] at h
  rw [torusCentralizer_baseChange, ← (hj.baseChange (baseMap k l)).2] at hm
  exact hm

end ScalarExtension

section WeilComparison

variable {k l : Type u} [Field k] [Field l] [Algebra k l]
  {G H ZG : GroupScheme (Spec (CommRingCat.of k))}
  (e : rationalPoints H ≃* rationalPoints (baseChanged k l G))
  {jG : ZG ⟶ G}

private theorem commute_of_weilPoint_mem_centralizerRange {x y : rationalPoints H}
    (hZG : IsTorus ZG)
    (hx : e x ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map jG)).range)
    (hy : e y ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map jG)).range) :
    Commute x y := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨z', hz'⟩ := hy
  have : IsCommMonObj (baseChanged k l ZG).X := hZG.baseChange.isCommMonObj
  apply (commute_map_iff e.injective).mp
  rw [← hz, ← hz']
  exact (Commute.all z z').map (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map jG))

variable [Infinite k] [IsAffineHom G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} {w : T.toGrp ⟶ H}
  (hi : IsSplitTorus S.toGrp)
  (hjG : (torusCentralizer i).IsRepresentedBy jG)
  {c : G ⟶ H} (hc : ∀ x, e (rationalPoints.map c x) = rationalExtend k l G x)
  {f : S.toGrp ⟶ T.toGrp} (hf : f ≫ w = i ≫ c)

include hi hjG hc hf in
private theorem weilPoint_mem_centralizerRange_of_mem_torusCentralizer
    (y : rationalPoints H) (hy : y ∈ (torusCentralizer w).carrier _) :
    e y ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map jG)).range := by
  apply weilPoint_mem_centralizerRange hi i jG hjG e c hc y
  intro x
  rw [← hf, rationalPoints.map_comp_apply, rationalPoints.map_apply w]
  simpa only [Category.id_comp] using hy _ (𝟙 _) (rationalPoints.map f x)

variable [IsAffineHom H.X.hom] (hZG : IsTorus ZG)

include hi hjG hZG hc hf in
/-- In the Weil point comparison the centralizer of the larger split torus has exactly the
points of the scalar-extended smaller split torus's centralizer. -/
theorem mem_torusCentralizer_iff_weilPoint_mem_centralizerRange (hw : IsSplitTorus T.toGrp)
    (y : rationalPoints H) :
    y ∈ (torusCentralizer w).carrier _ ↔
      e y ∈ (rationalPoints.map ((GroupScheme.baseChange (baseMap k l)).map jG)).range := by
  constructor
  · exact weilPoint_mem_centralizerRange_of_mem_torusCentralizer e hi hjG hc hf y
  · intro hy
    have : IsIntegral T.X.left := hw.isIntegral
    have hD := (ConnectedUnirationality.infinite_reductive_isUnirational
      torusUnirationality T.toGrp hw.isConnectedReductive).hasDenseRationalPoints
    apply (mem_torusCentralizer_base_iff w y).mpr
    apply Grp.hom_ext
    refine hom_ext_of_denseRationalPoints hD fun z => ?_
    have hz : rationalPoints.map w z ∈ (torusCentralizer w).carrier _ :=
      range_le_torusCentralizer w _ ⟨z, rfl⟩
    have hez := weilPoint_mem_centralizerRange_of_mem_torusCentralizer e hi hjG hc hf _ hz
    have hComm := commute_of_weilPoint_mem_centralizerRange e hZG hy hez
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    exact mul_inv_eq_iff_eq_mul.mpr hComm.eq

include hi hjG hZG hc hf in
/-- An automorphism fixing the smaller split torus in the Weil restriction
preserves the maximal split torus that contains it. -/
theorem exists_splitTorusIso_of_fixedPoints [LocallyOfFiniteType H.X.hom]
    {ZH : GroupScheme (Spec (CommRingCat.of k))} {jH : ZH ⟶ H}
    (hw : IsMaximalSplitTorus w) (hZH : IsTorus ZH)
    (hjH : (torusCentralizer w).IsRepresentedBy jH) (hjHc : IsClosedSubgroup jH)
    (a : H ≅ H)
    (ha : ∀ x : rationalPoints S.toGrp,
      rationalPoints.map a.hom (rationalPoints.map (i ≫ c) x) = rationalPoints.map (i ≫ c) x) :
    ∃ b : T.toGrp ≅ T.toGrp, b.hom ≫ w = w ≫ a.hom := by
  have hTw : ∀ (z : rationalPoints T.toGrp) (x : rationalPoints S.toGrp),
      Commute (rationalPoints.map w z) (rationalPoints.map (i ≫ c) x) := by
    intro z x
    rw [← hf, rationalPoints.map_comp_apply]
    exact (Commute.all z (rationalPoints.map f x)).map (rationalPoints.map w)
  have hle : SubgroupFunctor.range (w ≫ a.hom) ≤ torusCentralizer w := by
    refine range_le_torusCentralizer_of_rationalCommute hw.1.1.isConnectedReductive
      hw.1.1.isConnectedReductive w (w ≫ a.hom) fun z z' => ?_
    have hz := weilPoint_mem_centralizerRange hi i jG hjG e c hc (rationalPoints.map (w ≫ a.hom) z)
      fun x => by
        rw [rationalPoints.map_comp_apply, ← ha x]
        exact (hTw z x).map (rationalPoints.map a.hom)
    have hz' := weilPoint_mem_centralizerRange hi i jG hjG e c hc (rationalPoints.map w z') (hTw z')
    exact commute_of_weilPoint_mem_centralizerRange e hZG hz hz'
  let U : CommGroupScheme (Spec (CommRingCat.of k)) := { ZH with comm := hZH.isCommMonObj }
  have : IsClosedImmersion jH.hom.hom.left := hjHc
  have : IsAffine U.X.left := isAffine_of_isAffineHom jH.hom.hom.left
  have : LocallyOfFiniteType U.X.hom := by
    change LocallyOfFiniteType ZH.X.hom
    rw [← Over.w jH.hom.hom]
    infer_instance
  let p : T.toGrp ⟶ U.toGrp := torusCentralizerFactor w hjH
  let q : T.toGrp ⟶ U.toGrp := hjH.factorHom (w ≫ a.hom) hle
  have hp : p ≫ jH = w := torusCentralizerFactor_comp w hjH
  have hq : q ≫ jH = w ≫ a.hom := hjH.factorHom_comp _ _
  have hmaxp : IsMaximalSplitTorus p := hw.isMaximalSplitTorus_torusCentralizerFactor hjH hjHc
  have hmaxq : IsMaximalSplitTorus q := IsMaximalSplitTorus.of_comp hjHc (hq.symm ▸ hw.comp_iso a)
  let b := IsMaximalSplitTorus.isoOverCommGroup (H := U) hmaxq hmaxp
  have hb : b.hom ≫ p = q :=
    IsMaximalSplitTorus.isoOverCommGroup_hom_comp (H := U) hmaxq hmaxp
  refine ⟨b, ?_⟩
  calc
    b.hom ≫ w = b.hom ≫ (p ≫ jH) := congrArg (b.hom ≫ ·) hp.symm
    _ = w ≫ a.hom := by rw [← Category.assoc, hb, hq]

end WeilComparison

end Langlands.Geometry.Building
