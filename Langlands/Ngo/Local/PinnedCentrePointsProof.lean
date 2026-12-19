import Langlands.Ngo.Local.PinnedCentrePoints
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # The root kernel on points of the split torus -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

open SplitCharacterPoint Multiplicative

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom]

private theorem realize_units (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (hT : IsSplitTorus T.toGrp) (f : Multiplicative (characterLattice T) →* Kˣ) :
    ∃ t : Lie.AffinePoints T.toGrp K, ∀ m, value m t = f (ofAdd m) := by
  let A := CommAlgCat.of (CommRingCat.of K) K
  let U := (algSpec (CommRingCat.of K)).obj (op A)
  let e := Gm.affineUnitsEquiv (CommRingCat.of K) A
  let d := Gm.pointsEquiv (Spec (CommRingCat.of K)) U
  obtain ⟨t, ht⟩ := (characterLattice.pointCharacters_bijective T hT U).surjective
    (d.toMonoidHom.comp (e.symm.toMonoidHom.comp f))
  refine ⟨t, fun m => ?_⟩
  have h := DFunLike.congr_fun ht (ofAdd m)
  rw [characterLattice.pointCharacters_apply] at h
  exact (congrArg e (d.injective h)).trans (e.apply_symm_apply _)

private theorem root_kernel (p : SplitPinning G) (t : Lie.AffinePoints p.torus.toGrp K) :
    (∀ α ∈ roots p.inclusion, characterLattice.pointCharacters p.torus _ t (ofAdd α) = 1) ↔
    ∀ i, value (p.rootDatum.root i) t = 1 := by
  rw [← p.isRootDatum.2.1, Set.forall_mem_range]
  simp only [characterLattice.pointCharacters_apply, value,
    map_eq_one_iff _ (Gm.pointsEquiv _ _).injective,
    map_eq_one_iff _ (Gm.affineUnitsEquiv _ _).injective]

set_option maxHeartbeats 1200000 in
theorem pinnedCentrePoints : PinnedCentrePointsStatement.{u} := by
  intro K _ G _ p Z z hz D
  let q := (Q D).mkQ
  let U := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) K))
  have hc := splitRootKernelCenter K G p.torus p.inclusion p.isConnectedReductive
    p.isSplitTorus p.isMaximalTorus U
  have ex : ∀ χ : Multiplicative (D.X ⧸ Q D) →* Kˣ,
      ∃ s : rationalPoints Z, ∃ t : Lie.AffinePoints p.torus.toGrp K,
        t ≫ p.inclusion.hom.hom = rationalPointEquiv K Z.X s ≫ z.hom.hom ∧
        ∀ m, value m t = χ (ofAdd (q m)) := by
    intro χ
    obtain ⟨t, ht⟩ := realize_units p.torus p.isSplitTorus
      (χ.comp q.toAddMonoidHom.toMultiplicative)
    have h : t ≫ p.inclusion.hom.hom ∈ (center G).carrier U := by
      refine (hc _).mpr ⟨t, rfl, (root_kernel p t).mpr (fun i => ?_)⟩
      rw [ht]
      change χ (ofAdd (q (D.datum.root i))) = 1
      have hq : q (D.datum.root i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (Q D)).mpr (Submodule.subset_span (Set.mem_range_self i))
      rw [hq, ofAdd_zero, map_one]
    rw [← hz.2] at h
    obtain ⟨s, hs⟩ := h
    refine ⟨(rationalPointEquiv K Z.X).symm s, t, ?_, ht⟩
    exact hs.symm.trans (congrArg (fun u : RingPoint K Z.X K => u ≫ z.hom.hom)
      ((rationalPointEquiv K Z.X).apply_symm_apply s).symm)
  choose s hs using ex
  refine ⟨s, ⟨?_, ?_⟩, hs⟩
  · intro χ ψ h
    obtain ⟨t, ht, ht'⟩ := hs χ
    obtain ⟨u, hu, hu'⟩ := hs ψ
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
    have eq : t = u := by rw [← cancel_mono p.inclusion.hom.hom, ht, hu, h]
    apply MonoidHom.ext
    intro a
    obtain ⟨m, hm⟩ := (Q D).mkQ_surjective a.toAdd
    change χ (ofAdd a.toAdd) = ψ (ofAdd a.toAdd)
    rw [← hm]
    exact (ht' m).symm.trans ((congrArg (value m) eq).trans (hu' m))
  · intro x
    have h : rationalPointEquiv K Z.X x ≫ z.hom.hom ∈ (center G).carrier U := by
      rw [← hz.2]
      exact ⟨rationalPointEquiv K Z.X x, rfl⟩
    obtain ⟨t, ht, hr⟩ := (hc _).mp h
    let f : D.X →ₗ[ℤ] Additive Kˣ := (valueHom t).toAdditiveRight.toIntLinearMap
    have hf : Q D ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrArg Additive.ofMul ((root_kernel p t).mp hr i)
    let χ := ((Q D).liftQ f hf).toAddMonoidHom.toMultiplicativeLeft
    obtain ⟨u, hu, hu'⟩ := hs χ
    have eq : u = t := ext_of_isSplitTorus p.isSplitTorus (fun m => hu' m)
    have : Mono z.hom.hom := hz.isRepresentedBy.1
    refine ⟨χ, (rationalPointEquiv K Z.X).injective ((cancel_mono z.hom.hom).mp ?_)⟩
    rw [← hu, eq, ht]

end Langlands.Ngo.Local
