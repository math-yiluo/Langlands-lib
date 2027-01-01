import Langlands.Endoscopy.Generic.OrbitalBounds
import Langlands.Endoscopy.Generic.WeylPatchesProof
import Langlands.Endoscopy.LieTrace.ImageReductionProof

/-! # Bounds and patches for orbital rows in coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory Filter Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances _root_.Topology

universe u i o y z t
namespace OrbitalBounds
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F} {Q : Kernel H ψ}
  {I : Type i} {R : OrbitalRows H I} {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z]
  {B : I → Distribution Z}

private theorem howe (b : Space H ≃ₜ+ Z) (s : Set I)
    (D : R.points s → Distribution (Space H)) (hd : ∀ x f, D x f = Q.J x.val f)
    (hh : HoweFinite D)
    (he : ∀ i g, B i g = R.values Q (pullback b.toHomeomorph g) i) :
    HoweFinite (fun i : s => B i) := by
  intro L hL
  let M := L.comap b.toAddEquiv.toAddMonoidHom
  have hm : IsOpen (M : Set (Space H)) := hL.preimage b.continuous
  let e : latticeInvariantTests L →ₗ[ℂ] latticeInvariantTests M :=
    ((pullback b.toHomeomorph).toLinearMap.comp (latticeInvariantTests L).subtype).codRestrict _
      (fun f v hv x => by
        change f.val (b (x + v)) = f.val (b x)
        rw [map_add]
        exact f.property (b v) hv (b x))
  let J := fun x => (D x).comp (latticeInvariantTests M).subtype
  let W := Submodule.span ℂ (Set.range J)
  have : FiniteDimensional ℂ W := hh M hm
  apply Submodule.finiteDimensional_of_le (S₂ := W.map e.dualMap)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let pt := fun j => (⟨R.point i.val j, i.val, i.property, j, rfl⟩ : R.points s)
  refine ⟨∑ j, R.weight i.val j • J (pt j), W.sum_mem (fun j _ => W.smul_mem _
    (Submodule.subset_span (Set.mem_range_self _))), ?_⟩
  apply LinearMap.ext
  intro f
  change (∑ j, R.weight i.val j • J (pt j)) (e f) = B i f.val
  rw [he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, J, LinearMap.comp_apply,
    Submodule.subtype_apply, hd, smul_eq_mul, OrbitalRows.values]
  rfl

private theorem outside {Y : Type y} [TopologicalSpace Y] (a : Space H ≃ₜ Y)
    {s : Set I} {K : Set Y}
    (hk : ∀ i j (g : rationalPoints H), g • R.point i j ∈ a ⁻¹' K → i ∈ s)
    {i : I} (hi : i ∉ s) {f : SchwartzBruhat Y} (hf : f ∈ SchwartzBruhat.supportedIn K) :
    R.values Q (pullback a f) i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [OrbitalRows.J_zero Q _ _ (fun g => not_ne_iff.mp (fun hn => hi
    (hk i j g (SchwartzBruhat.mem_supportedIn.mp hf _ hn)))), mul_zero]

private theorem localize {Ω : Type o} [TopologicalSpace Ω] {p : Ω → I}
    (h : OrbitalParameters.{u,i,o,t} R p) (w : Ω) (j : Fin (R.n (p w)))
    (g : rationalPoints H) (N : Set Ω) (hn : N ∈ 𝓝 w) :
    ∃ U ∈ 𝓝 (g • R.point (p w) j), ∀ v ∉ N, ∀ k (l : rationalPoints H),
      l • R.point (p v) k ∉ U := by
  obtain ⟨T, _, r, c, hr, hc⟩ := h.2
  rw [hr.nhds_eq_comap] at hn
  obtain ⟨W, hw, hsub⟩ := Filter.mem_comap.mp hn
  refine ⟨c ⁻¹' W, (hc w j g).1.preimage_mem_nhds (by rwa [(hc w j g).2]), ?_⟩
  intro v hv k l hz
  apply hv
  apply hsub
  change r v ∈ W
  rw [← (hc v k l).2]
  exact hz
end OrbitalBounds
open OrbitalBounds

set_option maxHeartbeats 1500000 in
theorem orbitalBounds : OrbitalBoundsStatement.{u,i,o,y,z,t} := by
  intro F _ _ _ _ _ G H _ _ _ _ ψ P Q E I X R Ω _ _ m p Y _ Z _ _ a b A B
    hq hcut hh hpar hw hA hB
  constructor
  · intro K hK
    obtain ⟨s, V, hv, -, hb, hk, hs⟩ := hcut _ (a.isCompact_preimage.mpr hK)
    let D := fun x : R.points s => ImageReduction.row Q hq.converges x.val
    have hd : ∀ x f, D x f = Q.J x.val f := fun _ _ => rfl
    have hvb (x : Space H) : b.toHomeomorph x ∈ b.symm ⁻¹' V ↔ x ∈ V := by
      change b.symm (b x) ∈ V ↔ x ∈ V
      rw [b.symm_apply_apply]
    refine ⟨s, b.symm ⁻¹' V, hv.preimage b.symm.continuous,
      howe b s D hd (hh _ hb D hd) hB, ?_, ?_, ?_⟩
    · intro i hi f hf
      rw [hA]
      exact outside a hk hi hf
    · intro i hi f
      rw [hB, hB]
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (_ * ·)
      apply OrbitalRows.J_congr
      intro g
      exact Set.indicator_of_mem ((hvb _).mpr ((hs i j g).mpr hi)) f.val
    · intro i hi f
      rw [hB]
      apply Finset.sum_eq_zero
      intro j _
      rw [OrbitalRows.J_zero Q _ _ (fun g => Set.indicator_of_notMem
        (mt (hvb _).mp (mt (hs i j g).mp hi)) f.val), mul_zero]
  · intro K hK
    have := locallyCompactSpace_of_finiteDimensional F (Space H)
    obtain ⟨s, _, -, -, ⟨L, hl, hmeet⟩, hk, -⟩ := hcut _ (a.isCompact_preimage.mpr hK)
    obtain ⟨M, hm, hLM⟩ := exists_compact_superset hl
    refine ⟨b '' M, hm.image b.continuous, ?_⟩
    rintro w ⟨f, hf, hne⟩ N hn
    have hs : p w ∈ s := by
      by_contra h
      exact hne ((hA _ _).trans (outside a hk h hf))
    obtain ⟨j, hj⟩ := hpar.1 w
    obtain ⟨g, hg⟩ := hmeet _ ⟨p w, hs, j, rfl⟩
    obtain ⟨U, hu, hu'⟩ := localize hpar w j g N hn
    obtain ⟨φ, hφ, hmass⟩ := weylPatches Q E R m p hq hw _ (RegularLocal.regular_smul g hj)
      _ (inter_mem hu (mem_interior_iff_mem_nhds.mp (hLM hg)))
    let test := (pullback b.toHomeomorph).symm φ
    have he (i : I) : B i test = R.values Q φ i := by
      rw [hB, LinearEquiv.apply_symm_apply]
    refine ⟨test, ?_, ?_, ?_⟩
    · apply SchwartzBruhat.mem_supportedIn.mpr
      intro x hx
      exact ⟨b.symm x, (SchwartzBruhat.mem_supportedIn.mp hφ _ hx).2, b.apply_symm_apply x⟩
    · intro v hv
      rw [he]
      apply Finset.sum_eq_zero
      intro k _
      rw [OrbitalRows.J_zero Q _ _ (fun l => not_ne_iff.mp (fun h => hu' v hv k l
        (SchwartzBruhat.mem_supportedIn.mp hφ _ h).1)), mul_zero]
    · simp only [he]
      exact hmass

end Langlands.Endoscopy.Generic
