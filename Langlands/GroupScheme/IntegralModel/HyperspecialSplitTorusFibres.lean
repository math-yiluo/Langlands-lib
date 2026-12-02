import Langlands.GroupScheme.Torus.FieldPointMaximality
import Langlands.GroupScheme.Torus.LocalMaximalPropagation
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Reductive.TorusFibreMaximality
import Langlands.GroupScheme.Reductive.GenericFiberGeometry
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Fibrewise maximality of a split torus obtained from a residue-maximal torus -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A closed torus inclusion whose pullback to the residue field `R/𝔪` is a maximal torus is
maximal on the residue fibre of `Spec R` at its closed point. -/
theorem isMaximalTorus_closedPointFibre_of_residue
    {T : CommGroupScheme (Spec (CommRingCat.of R))} {G : GroupScheme (Spec (CommRingCat.of R))}
    (i : T.toGrp ⟶ G) (hi : IsClosedSubgroup i)
    (h : IsMaximalTorus
      (T := (CommGroupScheme.baseChange
        (Spec.algebraMap R (IsLocalRing.ResidueField R))).obj T)
      ((baseChange (Spec.algebraMap R (IsLocalRing.ResidueField R))).map i)) :
    IsMaximalTorus
      (T := (CommGroupScheme.baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).obj T)
      ((baseChange
        ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).map i) := by
  let k := IsLocalRing.ResidueField R
  let b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R k
  have hb : b (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R k) (IsLocalRing.maximalIdeal k) =
      IsLocalRing.maximalIdeal R
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact IsLocalRing.ker_residue (R := R)
  have key : ∀ s : Spec (CommRingCat.of R), b (IsLocalRing.closedPoint k) = s →
      IsMaximalTorus
        (T := (CommGroupScheme.baseChange ((Spec (CommRingCat.of R)).fromSpecResidueField s)).obj T)
        ((baseChange ((Spec (CommRingCat.of R)).fromSpecResidueField s)).map i) := by
    rintro s rfl
    let : Algebra ((Spec (CommRingCat.of R)).residueField (b (IsLocalRing.closedPoint k))) k :=
      (fieldPointResidueMap b).hom.toAlgebra
    have hfac := fieldPointResidueMap_factorization b
    have h' : IsMaximalTorus
        (T := (CommGroupScheme.baseChange
          (Spec.map (fieldPointResidueMap b) ≫
            (Spec (CommRingCat.of R)).fromSpecResidueField (b (IsLocalRing.closedPoint k)))).obj T)
        ((baseChange (Spec.map (fieldPointResidueMap b) ≫
            (Spec (CommRingCat.of R)).fromSpecResidueField
              (b (IsLocalRing.closedPoint k)))).map i) := by
      rw [hfac]
      exact h
    have h'' := isMaximalTorus_baseChange_comp
      ((Spec (CommRingCat.of R)).fromSpecResidueField (b (IsLocalRing.closedPoint k)))
      (Spec.map (fieldPointResidueMap b)) T i h'
    let a := (Spec (CommRingCat.of R)).fromSpecResidueField (b (IsLocalRing.closedPoint k))
    have hc : IsClosedSubgroup ((baseChange a).map i) := hi.baseChange a
    exact IsMaximalTorus.of_baseChange
      (k := (Spec (CommRingCat.of R)).residueField (b (IsLocalRing.closedPoint k))) (K := k)
      (T := (CommGroupScheme.baseChange a).obj T) (G := (baseChange a).obj G) hc h''
  exact key _ hb

/-- Let `R → A` be a local homomorphism of local rings, `G` a reductive group over `R` and
`i : T → G` a closed torus inclusion whose pullback to `R/𝔪` is a maximal torus. If the base
change of `T` to `A` is split, then the corresponding coordinate split torus of `G_A` is maximal
on every residue-field fibre of `Spec A`. -/
theorem isFibrewiseMaximalTorus_baseChange_of_residue
    {A : Type u} [CommRing A] [IsLocalRing A] [Algebra R A] [IsLocalHom (algebraMap R A)]
    {T : CommGroupScheme (Spec (CommRingCat.of R))} {G : GroupScheme (Spec (CommRingCat.of R))}
    (hG : IsReductive G) (i : T.toGrp ⟶ G) (hi : IsClosedSubgroup i)
    (h : IsMaximalTorus
      (T := (CommGroupScheme.baseChange
        (Spec.algebraMap R (IsLocalRing.ResidueField R))).obj T)
      ((baseChange (Spec.algebraMap R (IsLocalRing.ResidueField R))).map i))
    {I : Type u} [Fintype I]
    (e : ((CommGroupScheme.baseChange (Spec.algebraMap R A)).obj T).toGrp ≅
      splitTorus (Spec (CommRingCat.of A)) I) :
    IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I)
      (e.inv ≫ (baseChange (Spec.algebraMap R A)).map i) := by
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let a : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) := Spec.algebraMap R A
  let x := IsLocalRing.closedPoint A
  let f := (Spec (CommRingCat.of A)).fromSpecResidueField x
  let c := f ≫ a
  have h0 := isMaximalTorus_closedPointFibre_of_residue i hi h
  have hpt : c (IsLocalRing.closedPoint ((Spec (CommRingCat.of A)).residueField x)) =
      IsLocalRing.closedPoint R := by
    change a (f (IsLocalRing.closedPoint ((Spec (CommRingCat.of A)).residueField x))) = _
    rw [Scheme.fromSpecResidueField_apply]
    change Spec.map (CommRingCat.ofHom (algebraMap R A)) (IsLocalRing.closedPoint A) = _
    exact Spec_closedPoint
  have key : ∀ s : Spec (CommRingCat.of R), s = IsLocalRing.closedPoint R →
      IsMaximalTorus
        (T := (CommGroupScheme.baseChange ((Spec (CommRingCat.of R)).fromSpecResidueField s)).obj T)
        ((baseChange ((Spec (CommRingCat.of R)).fromSpecResidueField s)).map i) := by
    rintro s rfl
    exact h0
  have hc : IsMaximalTorus (T := (CommGroupScheme.baseChange c).obj T)
      ((baseChange c).map i) :=
    isMaximalTorus_fieldPoint_of_residueFibre c (key _ hpt)
  have hf := isMaximalTorus_baseChange_comp a f T i hc
  have hfe : IsMaximalTorus
      (T := (CommGroupScheme.baseChange f).obj (splitTorus.commGroupScheme _ I))
      ((baseChange f).map (e.inv ≫ (baseChange a).map i)) :=
    (isMaximalTorus_baseChange_inv_comp_iff f
      (T := (CommGroupScheme.baseChange a).obj T)
      (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of A)) I) e
      ((baseChange a).map i)).mpr hf
  have hcl : IsClosedSubgroup (e.inv ≫ (baseChange a).map i) :=
    IsClosedSubgroup.iso_comp e.symm (hi.baseChange a)
  exact localClosedFibreMaximalPropagation A ((baseChange a).obj G) (hG.baseChange a)
    (splitTorus.commGroupScheme _ I) _ (isSplitTorus_splitTorus I) hcl hfe

end Langlands.GroupScheme
