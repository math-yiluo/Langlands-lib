import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizer

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LeviCentralizerProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K : Type u} [Field K]
variable {G B : GroupScheme (Spec (CommRingCat.of K))} {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- A cocharacter fixed by the automorphism whose parabolic and
centralizer are the two members of the given Borel pair. -/
structure InvariantBorelDirection (a : G ≅ G) (b : B ⟶ G) (t : T.toGrp ⟶ G) where
  cochar : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G
  fixed : cochar ≫ a.hom = cochar
  borel : (Dynamic.parabolic cochar).IsRepresentedBy b
  torus : (Dynamic.centralizer cochar).IsRepresentedBy t

namespace InvariantBorelDirection
variable {b : B ⟶ G} {t : T.toGrp ⟶ G} {a : G ≅ G} {e : B ≅ B} {d : T.toGrp ≅ T.toGrp}

private theorem translated (hb : b ≫ a.hom = e.hom ≫ b) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    (h : SubgroupFunctor.range b = Dynamic.parabolic χ) :
    SubgroupFunctor.range b = Dynamic.parabolic (χ ≫ a.hom) := by
  conv_rhs => rw [Dynamic.parabolic_eq_comap_of_iso _ a.symm, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← h]
  apply le_antisymm
  · intro S x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨y ≫ e.inv.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, inv_square hb.symm, Grp.comp_hom_hom]
    exact (Category.assoc y b.hom.hom a.inv.hom.hom).symm
  · intro S x hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (SubgroupFunctor.mem_comap.mp hx)
    refine SubgroupFunctor.mem_range.mpr ⟨y ≫ e.hom.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, ← hb, Grp.comp_hom_hom, ← Category.assoc,
      hy, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

open private adjointPower.restrict_power from Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
/-- If the full fixed subgroup is commutative, every fixed point
lies in the torus, functorially on test schemes. -/
theorem fixed_le_torus (D : InvariantBorelDirection a b t)
    {Z : GroupScheme (Spec (CommRingCat.of K))} {i : Z ⟶ G}
    (hi : (endomorphismFixedSubgroup a.hom).IsRepresentedBy i) [IsCommMonObj Z.X] :
    endomorphismFixedSubgroup a.hom ≤ SubgroupFunctor.range t := by
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  rw [D.torus.2, ← torusCentralizer_gm_eq_dynamicCentralizer, ← hi.2]
  intro U x hx V f y
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy := hle V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rw [← hi.2] at hy
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hy
  rw [← hw, ← Category.assoc]
  exact (Commute.all (f ≫ z) w).map ((yonedaGrp.map i).app (Opposite.op V)).hom

variable [IsAlgClosed K]

private theorem period (hG : IsConnectedReductive G) (hp : IsBorelPair b t)
    (hb : b ≫ a.hom = e.hom ≫ b) (ht : t ≫ a.hom = d.hom ≫ t)
    {k : ℕ} {x : rationalPoints G}
    (hx : (fun r : G ≅ G => r ≪≫ a)^[k] (Iso.refl _) = G.innerIso x) :
    t ≫ ((fun r : G ≅ G => r ≪≫ a)^[k] (Iso.refl _)).hom = t := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have hbk := adjointPower.restrict_power hb k
  have htk := adjointPower.restrict_power ht k
  rw [hx] at hbk htk ⊢
  have hn : x ∈ normalizerPoints t := ⟨CommGroupScheme.isoOfGroupIso _, htk⟩
  obtain ⟨hB, hT, f, hf⟩ := hp
  exact (mem_centralizerPoints t).mp
    ((weylBorelSimplyTransitive K G T t hT B b hB (SubgroupFunctor.range_le_of_factor f hf)).2.2
      x hn (by rw [hbk, SubgroupFunctor.range_iso_comp]))

open CommGroupScheme in
/-- A positive inner power of the automorphism suffices to choose a
fixed regular cocharacter adapted to a stable Borel pair. -/
theorem exists_of_inner_power (hG : IsConnectedReductive G) (hp : IsBorelPair b t)
    (hb : b ≫ a.hom = e.hom ≫ b) (ht : t ≫ a.hom = d.hom ≫ t)
    {k : ℕ} (hk : 0 < k) {x : rationalPoints G}
    (hx : (fun r : G ≅ G => r ≪≫ a)^[k] (Iso.refl _) = G.innerIso x) :
    Nonempty (InvariantBorelDirection a b t) := by
  classical
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have hper := period hG hp hb ht hx
  obtain ⟨hB, hT, f, hf⟩ := hp
  have : Mono t.hom.hom := hT.2.1.mono_overHom
  have hs := hT.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  obtain ⟨ζ, hζ, hp⟩ := (regularCocharacterBorel K G hG T t hs hT).2.2 B b f hB hf
  let ν : ℕ → cocharacterLattice T := fun n =>
    ζ ≫ (isoOfGroupIso ((fun r : T.toGrp ≅ T.toGrp => r ≪≫ d)^[n] (Iso.refl _))).hom
  have eq (n : ℕ) : groupHom (ν n) ≫ t = groupHom ζ ≫ t ≫
      ((fun r : G ≅ G => r ≪≫ a)^[n] (Iso.refl _)).hom := by
    rw [adjointPower.restrict_power ht n, ← Category.assoc]
    rfl
  have step (n : ℕ) : groupHom (ν n) ≫ t ≫ a.hom = groupHom (ν (n+1)) ≫ t := by
    rw [← Category.assoc, eq, eq, Function.iterate_succ_apply', Iso.trans_hom,
      Category.assoc, Category.assoc]
  have per : ν k = ν 0 := by
    have hv : groupHom (ν k) ≫ t = groupHom (ν 0) ≫ t := by
      rw [eq, eq, hper, Function.iterate_zero_apply, Iso.refl_hom, Category.comp_id]
    apply CommGroupScheme.hom_ext_points
    intro S y
    rw [← cancel_mono t.hom.hom, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, hv]
  let avg := ∑ n ∈ Finset.range k, ν n
  have hsum : ∑ n ∈ Finset.range k, ν (n+1) = avg := by
    apply add_right_cancel (b := ν 0)
    unfold avg
    rw [← Finset.sum_range_succ' ν, Finset.sum_range_succ, per]
  have hpavg : SubgroupFunctor.range b = Dynamic.parabolic (groupHom avg ≫ t) := by
    apply sum_parabolic t hG hs ν _ _ k hk
    intro n
    induction n with
    | zero => rw [eq, Function.iterate_zero_apply, Iso.refl_hom, Category.comp_id]; exact hp.2
    | succ n ih => rw [← step, ← Category.assoc]; exact translated hb _ ih
  have hg : IsGenericCocharacter t avg := by
    intro c hc hzero
    have hle := (RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hs t avg ζ).mp
      (by rw [← hpavg, ← hp.2])
    have hn := hle (-c) (neg_mem_roots_of_split_maximalTorus hG hs t hT hc)
    rw [map_neg, LinearMap.neg_apply, hzero, neg_zero, LinearMap.neg_apply] at hn
    exact hζ c hc (le_antisymm (neg_nonneg.mp (hn le_rfl)) (hle c hc hzero.ge))
  refine ⟨⟨groupHom avg ≫ t, ?_, ⟨hp.1, hpavg⟩, ⟨inferInstance, ?_⟩⟩⟩
  · unfold avg
    rw [Category.assoc, sum_shift t a ν step k, hsum]
  · rw [genericCentralizer K G hG T t (hT.isMaximalSplitTorus hs) avg hg,
      maximalTorusCentralizer K G hG T t hT]

end InvariantBorelDirection
end Langlands.Endoscopy.SimultaneousTransfer
