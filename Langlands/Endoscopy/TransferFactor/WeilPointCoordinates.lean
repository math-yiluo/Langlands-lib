import Langlands.Endoscopy.TransferFactor.WeilPointTransport
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.GroupScheme.Lie.Functoriality

/-! # The effect of changing the endoscopic group on torus coordinates -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.PointTransport

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem cancel (α : H ≅ J) (t : affinePoints H (CommAlgCat.of F K)) :
    affinePointsTarget J α.inv (CommAlgCat.of F K)
      (affinePointsTarget H α.hom (CommAlgCat.of F K) t) = t := by
  simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id]

/-- The same torus point lies over `h` after pulling back the inclusion along `α`. -/
theorem pull_point (α : H ≅ J) {i : S.toGrp ⟶ J} {t : affinePoints S.toGrp (CommAlgCat.of F F)}
    {h : affinePoints H (CommAlgCat.of F F)}
    (ht : affinePointsTarget _ i (CommAlgCat.of F F) t = affinePointsTarget H α.hom _ h) :
    affinePointsTarget _ (i ≫ α.inv) (CommAlgCat.of F F) t = h := by
  rw [affinePointsTarget_comp, ht, cancel]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]

private theorem roots_iso {R : CommRingCat.{u}} {A B : GroupScheme (Spec R)}
    [IsAffineHom A.X.hom] [IsAffineHom B.X.hom]
    (U : CommGroupScheme (Spec R)) (e : A ≅ B) (i : U.toGrp ⟶ B) :
    roots (T := U) (i ≫ e.inv) = roots (T := U) i := by
  have h := roots_subset_comp (T := U) e.hom (i ≫ e.inv)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact Set.Subset.antisymm h (roots_subset_comp (T := U) e.inv i)

/-- Pulling back along `α` leaves the roots on the abstract torus unchanged. -/
theorem pull_roots (K : Type u) [Field K] [Algebra F K] (α : H ≅ J) (i : S.toGrp ⟶ J) :
    rootSet K (i ≫ α.inv) = rootSet K i := by
  unfold rootSet
  rw [Functor.map_comp]
  exact roots_iso ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)
    ((GroupScheme.baseChange (algebraBaseMap F K)).mapIso α)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i)

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H} {dJ : GaloisPinningData F K J}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {n : ℕ} {jH : PinnedDualTorus dH →* ComplexGL n} {jJ : PinnedDualTorus dJ →* ComplexGL n}
  {x : ComplexGL n} {α : H ≅ J}

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] in
private theorem torus_iso
    (ρ : dH.toSplitPinning.torus ≅ dJ.toSplitPinning.torus)
    (k : affinePoints H (CommAlgCat.of F K))
    (hk : ∀ t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ dH.toSplitPinning.torus.toGrp.X,
      affinePointsTarget J α.inv (CommAlgCat.of F K) (basePoints F K J
        (t ≫ (CommGroupScheme.groupHom ρ.hom).hom.hom ≫ dJ.toSplitPinning.inclusion.hom.hom)) =
      k * basePoints F K H (t ≫ dH.toSplitPinning.inclusion.hom.hom) * k⁻¹)
    (i : S.toGrp ⟶ J)
    (e : dJ.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S) :
    (∃ y, IsConjugatingIso dJ i y e) ↔
      ∃ z, IsConjugatingIso dH (i ≫ α.inv) z (ρ ≪≫ e) := by
  let a := affinePointsTarget J α.inv (CommAlgCat.of F K)
  let b := affinePointsTarget H α.hom (CommAlgCat.of F K)
  have ha : Function.Injective a := Function.LeftInverse.injective (g := b) (fun t => cancel α.symm t)
  -- Evaluate the two conjugacy equations at `ρ(t)` and `t`, respectively.
  have ht (y : affinePoints J (CommAlgCat.of F K))
      (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ dH.toSplitPinning.torus.toGrp.X) :
      (basePoints F K J ((t ≫ (CommGroupScheme.groupHom ρ.hom).hom.hom) ≫
        (CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
        y * basePoints F K J ((t ≫ (CommGroupScheme.groupHom ρ.hom).hom.hom) ≫
          dJ.toSplitPinning.inclusion.hom.hom) * y⁻¹) ↔
      basePoints F K H (t ≫ (CommGroupScheme.groupHom (ρ ≪≫ e).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (i ≫ α.inv)).hom.hom) =
        (a y * k) * basePoints F K H (t ≫ dH.toSplitPinning.inclusion.hom.hom) * (a y * k)⁻¹ := by
    rw [← ha.eq_iff, map_mul, map_mul, map_inv, basePoints_groupHom_comp,
      basePoints_groupHom_comp, affinePointsTarget_comp]
    have hm : (CommGroupScheme.groupHom (ρ.hom ≫ e.hom)).hom.hom =
        (CommGroupScheme.groupHom ρ.hom).hom.hom ≫ (CommGroupScheme.groupHom e.hom).hom.hom := rfl
    simp only [a, Iso.trans_hom, hm,
      Category.assoc, hk, mul_inv_rev, mul_assoc]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨a y * k, fun t => (ht y t).mp (hy _)⟩
  · rintro ⟨z, hz⟩
    let y := b (z * k⁻¹)
    have hy : a y * k = z := by
      unfold y a b
      rw [cancel, inv_mul_cancel_right]
    refine ⟨y, fun t => ?_⟩
    have hh := (ht y (t ≫ (CommGroupScheme.groupHom ρ.inv).hom.hom)).mpr (by rw [hy]; exact hz _)
    have hm : (t ≫ (CommGroupScheme.groupHom ρ.inv).hom.hom) ≫
        (CommGroupScheme.groupHom ρ.hom).hom.hom = t := by
      rw [Category.assoc]
      change t ≫ (CommGroupScheme.groupHom (ρ.inv ≫ ρ.hom)).hom.hom = t
      rw [Iso.inv_hom_id]
      exact Category.comp_id t
    rw [hm] at hh
    exact hh

/-- The endoscopic part of admissibility for one fixed geometric
identification of the quasi-split torus. -/
theorem coordinates (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (i : S.toGrp ⟶ J) (f : S ⟶ T)
    (e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :
    (∃ y b, IsConjugatingIso dJ i y b ∧
      ∀ z : cocharacterLattice dJ.toSplitPinning.torus,
        z ≫ b.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = m z ≫ e.hom) ↔
    (∃ y b, IsConjugatingIso dH (i ≫ α.inv) y b ∧
      ∀ z : cocharacterLattice dH.toSplitPinning.torus,
        z ≫ b.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = ℓ z ≫ e.hom) := by
  obtain ⟨ρ, k, hk, hm, -⟩ := ht
  constructor
  · rintro ⟨y, b, hy, hb⟩
    obtain ⟨w, hw⟩ := (torus_iso ρ k hk i b).mp ⟨y, hy⟩
    refine ⟨w, _, hw, fun z => ?_⟩
    simpa only [Iso.trans_hom, Category.assoc, hm] using hb (z ≫ ρ.hom)
  · rintro ⟨y, b, hy, hb⟩
    have hr : ρ ≪≫ (ρ.symm ≪≫ b) = b := by ext; simp
    obtain ⟨w, hw⟩ := (torus_iso ρ k hk i (ρ.symm ≪≫ b)).mpr (by rw [hr]; exact ⟨y, hy⟩)
    refine ⟨w, _, hw, fun z => ?_⟩
    have he := hm (z ≫ ρ.inv)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, he] using hb (z ≫ ρ.inv)

/-- Admissibility is invariant under the simultaneous change of group and torus coordinates. -/
theorem admissible (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (i : S.toGrp ⟶ J) (j : T.toGrp ⟶ G) (f : S ⟶ T) :
    IsAdmissibleEmbedding dG dJ m j i f ↔ IsAdmissibleEmbedding dG dH ℓ j (i ≫ α.inv) f := by
  constructor
  · rintro ⟨g, e, y, b, hg, hy, hb⟩
    obtain ⟨w, c, hw, hc⟩ := (coordinates ht i f e).mp ⟨y, b, hy, hb⟩
    exact ⟨g, e, w, c, hg, hw, hc⟩
  · rintro ⟨g, e, y, b, hg, hy, hb⟩
    obtain ⟨w, c, hw, hc⟩ := (coordinates ht i f e).mpr ⟨y, b, hy, hb⟩
    exact ⟨g, e, w, c, hg, hw, hc⟩

/-- The same embedding of the dual torus is obtained using the pulled-back
inclusion and the conjugated identification. -/
theorem dual (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (i : S.toGrp ⟶ J) (f : S ⟶ T)
    (j : (Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F K)).obj T)) →* ℂˣ) →* ComplexGL n)
    (hj : ∃ y b, IsConjugatingIso dJ i y b ∧
      ∀ t, j t = jJ (t.comp (cocharacterTransport dJ b f).toMultiplicative)) :
    ∃ y b, IsConjugatingIso dH (i ≫ α.inv) y b ∧
      ∀ t, j t = conjEmbedding x jH (t.comp (cocharacterTransport dH b f).toMultiplicative) := by
  obtain ⟨ρ, k, hk, -, he⟩ := ht
  obtain ⟨y, b, hy, hb⟩ := hj
  obtain ⟨w, hw⟩ := (torus_iso ρ k hk i b).mp ⟨y, hy⟩
  refine ⟨w, _, hw, fun t => ?_⟩
  rw [hb, he]
  apply congrArg (conjEmbedding x jH)
  apply MonoidHom.ext
  intro z
  change t (Multiplicative.ofAdd ((Multiplicative.toAdd z ≫ ρ.hom) ≫ b.hom ≫ _)) =
    t (Multiplicative.ofAdd (Multiplicative.toAdd z ≫ (ρ.hom ≫ b.hom) ≫ _))
  simp only [Category.assoc]

end Langlands.Endoscopy.TransferFactor.Weil.PointTransport
