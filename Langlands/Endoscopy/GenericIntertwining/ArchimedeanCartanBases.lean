import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootMeasures
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallInversionVolume

/-! # Cartan pairing of root bases and the two wall bases -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Shimura Module Set

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L S : ParabolicPair R} {T : ParabolicPair L.zeroLevi}

/-- Compatibility with the differential of Cartan, away from weight zero. -/
def CartanPaired (B : RootBases S) : Prop :=
  ∀ i : Index S, i.1 ≠ 0 → -R.dagger (B.vector i) ∈ range B.vector

private theorem twice (X : 𝔸) : -R.dagger (-R.dagger X) = X := by
  rw [map_neg R.dagger.linear, neg_neg]
  exact AlgebraInvolution.apply_apply _ _

/-- Differential of Cartan on an individual root space. -/
def cartanRoot (S : ParabolicPair R) (α : Dual ℝ S.splitPart) :
    S.rootSpace (-α) ≃ₗ[ℝ] S.rootSpace α where
  toFun x := ⟨-R.dagger x, neg_mem (by simpa only [neg_neg] using S.dagger_mem_rootSpace x.property)⟩
  invFun x := ⟨-R.dagger x, neg_mem (S.dagger_mem_rootSpace x.property)⟩
  left_inv x := Subtype.ext (twice _)
  right_inv x := Subtype.ext (twice _)
  map_add' x y := Subtype.ext ((congrArg Neg.neg (map_add R.dagger.linear x.val y.val)).trans
    (neg_add _ _))
  map_smul' c x := Subtype.ext ((congrArg Neg.neg (map_smul R.dagger.linear c x.val)).trans
    (smul_neg _ _).symm)

variable (B : RootBases S)

/-- Keep the positive bases and use their Cartan images on negative roots. -/
def paired : RootBases S where
  basis α := if α S.regularElement < 0 then
    let A := (B.basis (-α)).map (cartanRoot S α)
    A.reindex (A.indexEquiv (B.basis α))
  else B.basis α

theorem paired_positive {α : Dual ℝ S.splitPart} (h : 0 < α S.regularElement) :
    B.paired.basis α = B.basis α := by simp [paired, h.not_gt]

private theorem paired_negative {α : Dual ℝ S.splitPart} (h : α S.regularElement < 0) :
    range (B.paired.basis α) = cartanRoot S α '' range (B.paired.basis (-α)) := by
  rw [B.paired_positive (show 0 < (-α) S.regularElement from neg_pos.mpr h)]
  simp only [paired, ite_eq_left h, Basis.range_reindex, Basis.coe_map, range_comp]

theorem cartanPaired_paired : B.paired.CartanPaired := by
  rintro ⟨α,i⟩ hα
  have hr : S.IsRoot α := by
    refine ⟨hα, (S.rootSpace α).ne_bot_iff.mpr ⟨_, (B.basis α i).property, ?_⟩⟩
    exact fun h => (B.basis α).ne_zero i (Subtype.ext h)
  rcases (S.isRoot_apply_regularElement_ne_zero hr).lt_or_gt with hn|hp
  · have hm : B.paired.basis α i ∈ range (B.paired.basis α) := mem_range_self i
    rw [B.paired_negative hn] at hm
    obtain ⟨_, ⟨j,rfl⟩, he⟩ := hm
    refine ⟨⟨-α,j⟩, ?_⟩
    change (B.paired.basis (-α) j : 𝔸) = -R.dagger (B.paired.basis α i)
    rw [← he]
    exact (twice _).symm
  · have hm : ∃ j, (B.paired.basis (-α) j : 𝔸) = -R.dagger (B.paired.basis α i) := by
      have aux (β : Dual ℝ S.splitPart) (hb : β S.regularElement < 0)
          (x : S.rootSpace (-β)) (hx : x ∈ range (B.paired.basis (-β))) :
          ∃ j, (B.paired.basis β j : 𝔸) = -R.dagger x := by
        have hy : cartanRoot S β x ∈ range (B.paired.basis β) := by
          rw [B.paired_negative hb]
          exact mem_image_of_mem _ hx
        obtain ⟨j,hj⟩ := hy
        exact ⟨j, congrArg Subtype.val hj⟩
      have he := aux (-α) (neg_neg_of_pos hp)
      rw [neg_neg] at he
      exact he _ (mem_range_self i)
    obtain ⟨j,hj⟩ := hm
    exact ⟨⟨-α,j⟩, hj⟩

variable (a : WeylLift S P) (b : WeylLift S Q) {w : WeylLift P Q}
  (h : Wall.Refines Q L T) (h' : Wall.Refines P L T.oppositePair) (hw : w.rep = 1)

/-- Transfer the target inversion basis to the inner nilradical of a wall. -/
def wallBasis : Basis (Fin (finrank ℝ w.reverseSpace)) ℝ T.nilradical :=
  (B.inversionBasis b w).map (LinearEquiv.ofEq _ _ (h.inner_eq_reverse h' hw)).symm

theorem wallBasis_coe (k) : (B.wallBasis b h h' hw k : 𝔸) = B.inversionBasis b w k := by
  rw [wallBasis, Basis.map_apply]
  rfl

theorem wallBasis_forward (k) :
    h.inversionBasis h' hw (B.wallBasis b h h' hw) k = B.inversionBasis b w k := by
  exact Subtype.ext ((h.inversionBasis_coe h' hw _ k).trans (B.wallBasis_coe b h h' hw k))

private theorem nonzero_weight {i : Index S} (hm : R.ad b.rep (B.vector i) ∈ w.reverseSpace)
    (hb : b.rep = 1) : i.1 ≠ 0 := by
  intro hz
  have hi : R.ad b.rep (B.vector i) ∈ Q.rootSpace (b.split.dualMap i.1) :=
    b.ad_rootSpace_le _ (B.basis i.1 i.2).property
  rw [hz, map_zero] at hi
  have hn : (0 : Dual ℝ Q.splitPart) ∉ w.inverseLift.inversions := fun h => h.1.1.1 rfl
  rw [w.reverseSpace_eq_biSup] at hm
  have he := Submodule.disjoint_def.mp (Q.iSupIndep_rootSpace.disjoint_biSup hn) _ hi hm
  rw [hb, R.ad_one] at he
  exact B.independent.ne_zero i he

theorem wallBasis_backward (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired) (k) :
    h'.inversionBasis h.twice (Wall.Refines.inverse_rep hw)
      (Wall.cartanBasis T (B.wallBasis b h h' hw)) k ∈ range (B.inversionBasis a w.inverseLift) := by
  obtain ⟨i,hi⟩ := (B.mem_inversionBasis b w _).mp (mem_range_self k)
  have hn := B.nonzero_weight b (w := w) (i := i) (hi.symm ▸ (B.inversionBasis b w k).property) hb
  obtain ⟨j,hj⟩ := hc i hn
  refine (B.mem_inversionBasis a w.inverseLift _).mpr ⟨j, ?_⟩
  rw [ha, R.ad_one, Wall.Refines.inversionBasis_coe, Wall.cartanBasis, Basis.map_apply,
    Wall.cartanLinear_coe, B.wallBasis_coe, ← hi, hb, R.ad_one]
  exact hj

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
