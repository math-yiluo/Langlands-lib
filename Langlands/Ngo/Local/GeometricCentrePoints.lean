import Langlands.Ngo.Local.PinnedCentrePoints
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # The split centre on affine tests in transported coordinates -/

noncomputable section
universe u w
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

namespace Langlands.Ngo.Local
open SplitCharacterPoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
  (D : BasedDatum.{w,u,u}) (e : RootPairing.Equiv p.rootDatum D.datum)

private theorem realize_values (T : CommGroupScheme (Spec (.of k))) (h : IsSplitTorus T.toGrp)
    (f : Multiplicative (characterLattice T) →* Aˣ) :
    ∃ t : Lie.AffinePoints T.toGrp A, ∀ m, value m t = f (ofAdd m) := by
  let B := CommAlgCat.of (CommRingCat.of k) A
  let V := (algSpec (CommRingCat.of k)).obj (op B)
  let a := Gm.affineUnitsEquiv (CommRingCat.of k) B
  let d := Gm.pointsEquiv (Spec (.of k)) V
  obtain ⟨t, ht⟩ := (characterLattice.pointCharacters_bijective T h V).surjective
    (d.toMonoidHom.comp (a.symm.toMonoidHom.comp f))
  refine ⟨t, fun m => ?_⟩
  have h' := DFunLike.congr_fun ht (ofAdd m)
  rw [characterLattice.pointCharacters_apply] at h'
  exact (congrArg a (d.injective h')).trans (a.apply_symm_apply _)

private theorem vanishing_roots (t : Lie.AffinePoints p.torus.toGrp A) :
    (∀ α ∈ roots p.inclusion, characterLattice.pointCharacters p.torus _ t (ofAdd α) = 1) ↔
    ∀ i, value (p.rootDatum.root i) t = 1 := by
  rw [← p.isRootDatum.2.1, Set.forall_mem_range]
  simp only [characterLattice.pointCharacters_apply, value,
    map_eq_one_iff _ (Gm.pointsEquiv _ _).injective,
    map_eq_one_iff _ (Gm.affineUnitsEquiv _ _).injective]

/-- Coordinates of central points in the quotient of any identified root datum. -/
theorem exists_geometric_centre (A : Type u) [CommRing A] [Algebra k A]
    {Z : GroupScheme (Spec (.of k))} (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z) :
    ∃ s : (Multiplicative (D.X ⧸ Q D) →* Aˣ) → Lie.AffinePoints Z A,
      Function.Surjective s ∧ ∀ χ, ∃ t : Lie.AffinePoints p.torus.toGrp A,
        t ≫ p.inclusion.hom.hom = s χ ≫ z.hom.hom ∧
        ∀ m, value m t = χ (ofAdd ((Q D).mkQ (e.weightEquiv m))) := by
  let V := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of (CommRingCat.of k) A))
  have hc := splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive
    p.isSplitTorus p.isMaximalTorus V
  let q := (Q D).mkQ.comp e.weightEquiv.toLinearMap
  have he (i : p.rootIndex) : e.weightEquiv (p.rootDatum.root i) =
      D.datum.root (e.indexEquiv i) := e.root_weightMap_apply _ _ i
  have ex (χ : Multiplicative (D.X ⧸ Q D) →* Aˣ) :
      ∃ s : Lie.AffinePoints Z A, ∃ t : Lie.AffinePoints p.torus.toGrp A,
        t ≫ p.inclusion.hom.hom = s ≫ z.hom.hom ∧ ∀ m, value m t = χ (ofAdd (q m)) := by
    obtain ⟨t, ht⟩ := realize_values p.torus p.isSplitTorus
      (χ.comp q.toAddMonoidHom.toMultiplicative)
    have h : t ≫ p.inclusion.hom.hom ∈ (center G).carrier V := by
      refine (hc _).mpr ⟨t, rfl, (vanishing_roots p t).mpr (fun i => ?_)⟩
      rw [ht]
      have hq : q (p.rootDatum.root i) = 0 := by
        change (Q D).mkQ (e.weightEquiv (p.rootDatum.root i)) = 0
        rw [he]
        exact (Submodule.Quotient.mk_eq_zero (Q D)).mpr
          (Submodule.subset_span (Set.mem_range_self _))
      change χ (ofAdd (q (p.rootDatum.root i))) = 1
      rw [hq, ofAdd_zero, map_one]
    rw [← hz.2] at h
    obtain ⟨s, hs⟩ := h
    exact ⟨s, t, hs.symm, ht⟩
  choose s hs using ex
  refine ⟨s, ?_, hs⟩
  intro x
  have h : x ≫ z.hom.hom ∈ (center G).carrier V := by
    rw [← hz.2]
    exact ⟨x, rfl⟩
  obtain ⟨t, ht, hr⟩ := (hc _).mp h
  let f := (valueHom t).toAdditiveRight.toIntLinearMap.comp e.weightEquiv.symm.toLinearMap
  have hf : Q D ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := e.indexEquiv.surjective i
    change Additive.ofMul (value (e.weightEquiv.symm (D.datum.root (e.indexEquiv j))) t) = 0
    rw [← he, LinearEquiv.symm_apply_apply]
    exact congrArg Additive.ofMul ((vanishing_roots p t).mp hr j)
  let χ := ((Q D).liftQ f hf).toAddMonoidHom.toMultiplicativeLeft
  obtain ⟨u, hu, hv⟩ := hs χ
  have heq : u = t := by
    apply ext_of_isSplitTorus p.isSplitTorus
    intro m
    rw [hv]
    change value (e.weightEquiv.symm (e.weightEquiv m)) t = value m t
    rw [LinearEquiv.symm_apply_apply]
  have : Mono z.hom.hom := hz.isRepresentedBy.1
  exact ⟨χ, (cancel_mono z.hom.hom).mp (by rw [← hu, heq, ht])⟩

end Langlands.Ngo.Local
