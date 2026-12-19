import Langlands.Endoscopy.Weighted.HenselianRegularCocharacterReduction
import Langlands.GroupScheme.Torus.StrictHenselianMaximal
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.Relative
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Torus.FieldPointMaximality
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Rational.EnvelopeCentralizerGeometry
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.GenericCentralizerReduction
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Lie.SubgroupEqualityProof

/-! # Proof of the regular integral cocharacter from Steinberg's centralizer theorem -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- Over a field, a cocharacter `ν` of a split torus `i : T ⟶ G` of a connected reductive group
that pairs nontrivially with every relative root of `T` has the same centralizer as `T`:
`Z_G(ν) = Z_G(T)`. -/
theorem dynamicCentralizer_eq_torusCentralizer_of_isGenericCocharacter {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i) = torusCentralizer i := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  refine le_antisymm ?_ (torusCentralizer_le_dynamicCentralizer i _)
  refine le_torusCentralizer_of_le_dynamicCentralizer hT i fun c => ?_
  refine dynamicCentralizer_le_of_weightSpace_zero_le dynamicSmooth dynamicConnected dynamicLie
    lieSubgroupEquality _ _ ?_ ?_
  · exact (SubgroupFunctor.range_comp_le _ i).trans
      ((range_le_torusCentralizer i).trans (torusCentralizer_le_dynamicCentralizer i _))
  · rw [map_zero, weightSpace_zero_genericCocharacter hT i ν hν]
    simpa only [Limits.comp_zero] using weightSpace_le_comp c i 0

/-- **The regular integral cocharacter from Steinberg's theorem.** Proof of
`HenselianFixedCosetRegularCocharacterReductionStatement`. -/
theorem henselianFixedCosetRegularCocharacterReduction :
    HenselianFixedCosetRegularCocharacterReductionStatement.{u} := by
  intro hA0 R K _ _ _ _ _ _ _ _ _ _ G hG M hM α m hm hαm D i hi N e hN he
  have := hN.smooth
  have := hN.isAffineHom
  have := hM.smooth
  have := hM.isAffineHom
  -- A split maximal torus `S` of `N`; its generic fibre is a maximal torus of `D`.
  obtain ⟨S, s, hS, hsc, hsmax⟩ := strictHenselianSplitMaximalTorus R N.group hN
  have hsK : IsMaximalTorus (N.genericTorusMap S s) :=
    N.isMaximalTorus_genericTorusMap S s hsmax
  -- Steinberg: the centralizer of `S_K` in `G` is a maximal torus `T`.
  obtain ⟨T, t, htmax, htrep⟩ := hA0 K G hG α m hm hαm D i hi _ _ hsK
  -- A cocharacter `ν` of `S` whose generic fibre `ν'` is generic for `S_K ⟶ G`.
  have hSK : IsSplitTorus ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj S).toGrp :=
    hS.baseChange (Spec.algebraMap R K)
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨ν', hν'⟩ := hSK.exists_genericCocharacter (N.genericTorusMap S s ≫ i)
  have hcent := dynamicCentralizer_eq_torusCentralizer_of_isGenericCocharacter hG hSK _ ν' hν'
  obtain ⟨ν, hν⟩ :=
    (hS.cocharacterLattice_baseChange_bijective (Spec.algebraMap R K) S).2 ν'
  -- The centralizer `Z` of `S` in `M` is reductive; `T'` is a split maximal torus of it.
  obtain ⟨⟨Z, z, hzc, hzrep⟩, hZred⟩ := relativeTorusCentralizerReductive _ M.group S
    (s ≫ e.hom) hM (RelativeTorus.IsTorus.of_isSplitTorus hS) (hsc.comp he)
  have hZ : IsReductive Z := hZred Z z hzrep
  have := hZ.smooth
  have := hZ.isAffineHom
  obtain ⟨T', t', hT', ht'c, ht'max⟩ := strictHenselianSplitMaximalTorus R Z hZ
  refine ⟨CommGroupScheme.groupHom ν ≫ s, T', t' ≫ z, hT', ht'c.comp hzc, ?_⟩
  -- The generic fibre `S_K ⟶ G` is the generic fibre of `s ≫ e`.
  have hsG : N.genericTorusMap S s ≫ i = M.genericTorusMap S (s ≫ e.hom) := by
    show ((GroupScheme.baseChange (Spec.algebraMap R K)).map s ≫ N.genericIso.hom) ≫ i =
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (s ≫ e.hom) ≫ M.genericIso.hom
    rw [Functor.map_comp, Category.assoc, Category.assoc, e.generic_comm]
  -- The cocharacter `λ` is `ν'` followed by `S_K ⟶ G`.
  have hlam : Dynamic.baseChangeCocharacter (Spec.algebraMap R K)
      ((CommGroupScheme.groupHom ν ≫ s) ≫ e.hom) ≫ M.genericIso.hom =
      CommGroupScheme.groupHom ν' ≫ (N.genericTorusMap S s ≫ i) := by
    rw [hsG, Category.assoc (CommGroupScheme.groupHom ν) s e.hom,
      Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic, hν]
    exact Category.assoc _ _ _
  rw [hlam, hcent]
  -- The generic fibre of `Z` represents the centralizer of `S_K` in `G`.
  have : IsIso M.genericIso.inv.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso M.genericIso).inv)
  have hZK : (torusCentralizer (N.genericTorusMap S s ≫ i)).IsRepresentedBy
      ((GroupScheme.baseChange (Spec.algebraMap R K)).map z ≫ M.genericIso.hom) := by
    have h1 := (hzrep.baseChange (Spec.algebraMap R K)).comp_iso M.genericIso
    rw [← torusCentralizer_baseChange] at h1
    have h2 : M.genericTorusMap S (s ≫ e.hom) ≫ M.genericIso.inv =
        (GroupScheme.baseChange (Spec.algebraMap R K)).map (s ≫ e.hom) := by
      show ((GroupScheme.baseChange (Spec.algebraMap R K)).map (s ≫ e.hom) ≫
        M.genericIso.hom) ≫ M.genericIso.inv = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hsG, torusCentralizer_eq_comap_of_mono (M.genericTorusMap S (s ≫ e.hom))
      M.genericIso.inv, h2]
    exact h1
  -- The generic fibre of `T'` is a maximal torus of the generic fibre of `Z`.
  let tK : ((CommGroupScheme.baseChange (Spec.algebraMap R K)).obj T').toGrp ⟶
      (GroupScheme.baseChange (Spec.algebraMap R K)).obj Z :=
    (GroupScheme.baseChange (Spec.algebraMap R K)).map t'
  have ht'K : IsMaximalTorus tK :=
    IsFibrewiseMaximalTorus.fieldPoint (Spec.algebraMap R K) ht'max
  -- The two representatives `T` and `Z_K` of the same subgroup functor are isomorphic.
  let f := hZK.factorHom t (le_of_eq htrep.2)
  let g := SubgroupFunctor.IsRepresentedBy.factorHom htrep _ (le_of_eq hZK.2)
  have hf : f ≫ _ = t := hZK.factorHom_comp t (le_of_eq htrep.2)
  have hg : g ≫ t = _ := SubgroupFunctor.IsRepresentedBy.factorHom_comp htrep _ (le_of_eq hZK.2)
  let φ : T.toGrp ≅ (GroupScheme.baseChange (Spec.algebraMap R K)).obj Z :=
    { hom := f
      inv := g
      hom_inv_id := SubgroupFunctor.IsRepresentedBy.hom_ext htrep
        (by rw [Category.assoc, hg, hf, Category.id_comp])
      inv_hom_id := hZK.hom_ext (by rw [Category.assoc, hf, hg, Category.id_comp]) }
  have hiso : IsIso (tK ≫ φ.inv) :=
    ht'K.2.2 T φ.hom _ htmax.1 (IsClosedSubgroup.of_iso φ)
      (by rw [Category.assoc, φ.inv_hom_id, Category.comp_id])
  have hcomp : (GroupScheme.baseChange (Spec.algebraMap R K)).map (t' ≫ z) ≫
      M.genericIso.hom = (asIso (tK ≫ φ.inv)).hom ≫ t := by
    rw [asIso_hom, Category.assoc, ← hf]
    change _ = tK ≫ φ.inv ≫ φ.hom ≫ _
    rw [φ.inv_hom_id_assoc, Functor.map_comp, Category.assoc]
    rfl
  rw [hcomp]
  refine ⟨?_, (SubgroupFunctor.range_iso_comp _ t).trans htrep.2⟩
  have h3 : Mono ((Grp.forget _).map (asIso (tK ≫ φ.inv)).hom) := inferInstance
  rw [Grp.comp_hom_hom]
  exact mono_comp' h3 htrep.1

end Langlands.Endoscopy.Weighted
