import Langlands.GroupScheme.Reductive.GenericIsomorphismSchemeExistenceProof
import Langlands.AlgebraicGeometry.ConnectedEtaleCoverRefinement
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.HenselianSections

/-! # Reductive groups on the formal disc are constant -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private theorem autGeometry : ReductiveAutomorphismSchemeGeometryStatement.{u} := by
  have hPinned := affinePinnedIsomorphismTheorem.{u}
  have hChart := pinnedOuterIsomorphismChart_of_pinnedTheorems hPinned
    AffinePinnedModel.hasFppfLocalPinnedRepresentatives
  exact reductiveAutomorphismSchemeGeometry_of_pinnedLocalRepresentatives hChart
    relativeAdjointQuotientExistence
    (affinePinnedAutomorphismRepresentatives_of_pinnedClassification hPinned)

private theorem smoothIsom {S U : Scheme.{u}} {G H : GroupScheme S}
    (hG : IsReductive G) (b : U ⟶ S) [Etale b] [Surjective b]
    (e : (baseChange b).obj G ≅ (baseChange b).obj H) :
    ∃ I : GroupIsomorphismScheme G H, Smooth I.parameter.hom := by
  obtain ⟨A, q, hq⟩ := ReductiveRelativeAdjointQuotientExistenceStatement.of_affine
    relativeAdjointQuotientExistence S G hG
  let I := reductiveIsomorphismSchemeOfSingleIsomorphism autGeometry hq b e
  obtain ⟨J, hJ, _⟩ := autGeometry U _ (hG.baseChange b)
  let V : Scheme.Cover.{u} (Scheme.precoverage @Etale) S :=
    Scheme.Cover.mkOfCovers (P := @Etale) (X := S) PUnit (fun _ => U) (fun _ => b)
      (fun x => ⟨PUnit.unit, b.surjective x⟩) (fun _ => inferInstance)
  exact ⟨I, I.property_of_etaleCover (@Smooth.{u}) V (fun _ => J.postcompose e) (fun _ => hJ)⟩

private theorem splitChart {S : Scheme.{u}} {G : GroupScheme S} (hG : IsReductive G) (s : S) :
    ∃ (R : Type u) (_ : CommRing R) (f : Spec (CommRingCat.of R) ⟶ S),
      letI := (hG.baseChange f).isAffineHom
      Etale f ∧ s ∈ Set.range f ∧ ∃ (T : CommGroupScheme (Spec (CommRingCat.of R)))
        (i : T.toGrp ⟶ (baseChange f).obj G), HasSplitMaximalTorusCoordinates i := by
  obtain ⟨R, hR, f, hf, hx, I, hI, i, hi, hm, J, P, hP, hl⟩ := etaleLocalSplitReductive S G hG s
  let := (hG.baseChange f).isAffineHom
  refine ⟨R, hR, f, hf, hx, splitTorus.commGroupScheme _ I, i, I, hI, Iso.refl _, ?_⟩
  rw [Iso.refl_hom, Category.id_comp]
  exact ⟨hi, hm, J, P, hP, hl⟩

private theorem smoothIsomOfFibre {R : Type u} [CommRing R] [IsLocalRing R]
    {G H : GroupScheme (Spec (CommRingCat.of R))} (hG : IsReductive G) (hH : IsReductive H)
    {K : Type u} [Field K] (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (e : (baseChange c).obj G ≅ (baseChange c).obj H) :
    ∃ I : GroupIsomorphismScheme G H, Smooth I.parameter.hom := by
  obtain ⟨R', _, f, hf, ⟨p, hp⟩, T, i, hi⟩ := splitChart hG (IsLocalRing.closedPoint R)
  obtain ⟨A, _, a, ha, ⟨q, hq⟩, U, j, hj⟩ := splitChart (hH.baseChange f) p
  let b := a ≫ f
  have hb : Etale b := inferInstance
  have hbs : Surjective b :=
    Langlands.AlgebraicGeometry.surjective_of_isOpenMap_of_closedPoint_mem b b.isOpenMap
      ⟨q, by change f (a q) = _; rw [hq, hp]⟩
  let W := pullback b c
  obtain ⟨z, _⟩ := (pullback.snd b c).surjective (IsLocalRing.closedPoint K)
  let r := W.fromSpecResidueField z
  let d := r ≫ pullback.fst b c
  let l := r ≫ pullback.snd b c
  have he : d ≫ b = l ≫ c := by simp only [d, l, Category.assoc, pullback.condition]
  have hh : Nonempty ((baseChange (d ≫ b)).obj G ≅ (baseChange (d ≫ b)).obj H) := by
    rw [he]
    exact ⟨baseChangeCompIso c l G ≪≫ (baseChange l).mapIso e ≪≫ (baseChangeCompIso c l H).symm⟩
  obtain ⟨e'⟩ := hh
  let v (J : GroupScheme (Spec (CommRingCat.of R))) :=
    baseChangeCompIso b d J ≪≫ (baseChange d).mapIso (baseChangeCompIso f a J)
  let := (hG.baseChange f).isAffineHom
  let := (hG.baseChange f).smooth
  let := ((hG.baseChange f).baseChange a).isAffineHom
  let := ((hH.baseChange f).baseChange a).isAffineHom
  obtain ⟨φ⟩ := (hi.baseChange_affine a).nonempty_iso_of_fieldIso affineSplitIsomorphismTheorem
    ((hG.baseChange f).baseChange a) ((hH.baseChange f).baseChange a)
    hj (W.residueField z) d ((v G).symm ≪≫ e' ≪≫ v H)
  exact smoothIsom hG b (baseChangeCompIso f a G ≪≫ φ ≪≫ (baseChangeCompIso f a H).symm)

/-- A reductive group over the power series ring is isomorphic to the pullback of its
special fibre. No splitness assumption on the special fibre is required. -/
theorem reductiveConstant (K : Type u) [Field K]
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} (hG : IsReductive G) :
    ∃ H : GroupScheme (Spec (CommRingCat.of K)), IsReductive H ∧
      Nonempty (G ≅ (baseChange (Spec.algebraMap K (PowerSeries K))).obj H) := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
  let b := Spec.algebraMap K (PowerSeries K)
  let H := (baseChange c).obj G
  let J := (baseChange b).obj H
  have hc : c ≫ b = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
  let e : (baseChange c).obj G ≅ (baseChange c).obj J :=
    (baseChangeIdIso H).symm ≪≫ eqToIso (congrArg (fun f => (baseChange f).obj H) hc.symm) ≪≫
      baseChangeCompIso b c H
  obtain ⟨I, hI⟩ := smoothIsomOfFibre hG ((hG.baseChange c).baseChange b) c e
  let p := I.baseChangeIsoEquiv (Over.mk c) e
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  obtain ⟨σ, hσ, _⟩ := Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
    (R := PowerSeries K) (K := K) PowerSeries.constantCoeff_surj I.parameter.hom p.left (Over.w p)
  let i := (I.baseChangeIsoEquiv (Over.mk (𝟙 _))).symm (Over.homMk σ hσ)
  exact ⟨H, hG.baseChange c, ⟨(baseChangeIdIso G).symm ≪≫ i ≪≫ baseChangeIdIso J⟩⟩

end Langlands.GroupScheme.Loop
