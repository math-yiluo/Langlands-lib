import Langlands.Stabilization.Local.WeightedPadic.ChamberValuation
import Langlands.Representation.Plancherel.DynamicCommonLeviGallery

/-! # Distance additivity from twisted chamber signs -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic.RationalChambers
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted GMFamily
open Plancherel Plancherel.DynamicCommonLeviComposition Plancherel.DynamicOppositeStandardIntertwining
open scoped Endoscopy.SimultaneousTransfer.PointInstances

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe v r

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}

private theorem avoid (x y : a)
    (h : ∀ β ∈ R, restrictedRoot a β ≠ 0 → ⟪β,(x : B)⟫ = 0 → ⟪β,(y : B)⟫ ≠ 0) :
    ∃ n : ℕ, IsRegular R a (↑(x + n • y) : B) := by
  have ha : ∀ᶠ n : ℕ in atTop, ∀ β : ↥R, restrictedRoot a β.val ≠ 0 →
      ⟪β.val,(x : B)⟫ + n * ⟪β.val,(y : B)⟫ ≠ 0 := by
    apply eventually_all.mpr
    intro β
    by_cases hb : restrictedRoot a β.val = 0
    · exact Eventually.of_forall fun _ hh => (hh hb).elim
    by_cases hy : ⟪β.val,(y : B)⟫ = 0
    · have hx := fun eq => h β.val β.property hb eq hy
      exact Eventually.of_forall fun _ _ => by rw [hy,mul_zero,add_zero]; exact hx
    by_cases he : ∃ m : ℕ, ⟪β.val,(x : B)⟫ + m * ⟪β.val,(y : B)⟫ = 0
    · obtain ⟨m,hm⟩ := he
      filter_upwards [eventually_gt_atTop m] with n hn _ heq
      have he' := mul_right_cancel₀ hy (add_left_cancel (heq.trans hm.symm))
      exact hn.ne (Nat.cast_injective he'.symm)
    exact Eventually.of_forall fun n _ hn => he ⟨n,hn⟩
  obtain ⟨n,hn⟩ := ha.exists
  refine ⟨n,Subtype.property _,fun β hβ hb => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,Submodule.coe_add,Submodule.coe_smul_of_tower,
    inner_add_right,real_inner_smul_right]
  exact hn ⟨β,hβ⟩ hb

private theorem opposite_sign {b c : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : c ≠ 0) (he : (m : ℝ) * b + (n : ℝ) * c = 0) : 0 < b ↔ ¬ 0 < c := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : 0 < (n : ℝ) := by exact_mod_cast hn
  have hneg : (n : ℝ) * c < 0 ↔ c < 0 := by
    exact ⟨fun h => lt_of_not_ge (fun h' => h.not_ge (mul_nonneg hq.le h')),
      mul_neg_of_pos_of_neg hq⟩
  rw [← mul_pos_iff_of_pos_left hp,eq_neg_of_add_eq_zero_left he,neg_pos,hneg,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left hc)

private theorem balance_regular {x y z : a} (hy : IsRegular R a y)
    (h : ∀ β ∈ R, (0 < ⟪β,(x : B)⟫ ↔ 0 < ⟪β,(z : B)⟫) →
      (0 < ⟪β,(x : B)⟫ ↔ 0 < ⟪β,(y : B)⟫))
    {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    ∃ j : ℕ, IsRegular R a (↑((m • x + n • y) + j • (m • z + k • y)) : B) := by
  apply avoid
  intro β hβ hr he hf
  simp only [← Nat.cast_smul_eq_nsmul ℝ,Submodule.coe_add,Submodule.coe_smul_of_tower,
    inner_add_right,real_inner_smul_right] at he hf
  have hx := opposite_sign hm hn (hy.2 β hβ hr) he
  have hz := opposite_sign hm hk (hy.2 β hβ hr) hf
  exact iff_not_self ((h β hβ (hx.trans hz.symm)).symm.trans hx)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : HeightImage M.α ≃+ Λ}
  {C : RationalChambers L e R a}
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {t : S.toGrp ⟶ M.G}
  (ht : IsSplitComponent t)

local notation "ι₀" => t ≫ L.L.levi ≫ L.L.incl
local notation "coch" => cocharacterLattice S
local notation "co" d:max => CommGroupScheme.groupHom d ≫ ι₀

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem balance {p q : coch} (f : coch →ₗ[ℤ] ℤ) (hp : 0 < f p) (hq : f q < 0) :
    f ((-f q).toNat • p + (f p).toNat • q) = 0 := by
  rw [map_add,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg hp.le]
  ring

variable {P Q T : ↥(parabolics R a)} {p q s : cocharacterLattice S}
  (hP : C.Presents (t := t) P p) (hQ : C.Presents (t := t) Q q) (hT : C.Presents (t := t) T s)
  (h : ∀ β ∈ R, (β ∈ P.val ↔ β ∈ T.val) → (β ∈ P.val ↔ β ∈ Q.val))

include ht hP hQ hT h in
private theorem between {α : characterLattice S} (hα : α ∈ relativeRoots ι₀)
    (hp : 0 < latticePairing S α p) (hs : 0 < latticePairing S α s) :
    0 < latticePairing S α q := by
  obtain ⟨x,d,hx,rx,px⟩ := C.chamberRay ht P
  obtain ⟨y,f,hy,ry,py⟩ := C.chamberRay ht Q
  obtain ⟨z,g,hz,rz,pz⟩ := C.chamberRay ht T
  let u := latticePairing S α
  have hd : 0 < u d := (hx.pos_iff ht rx px hP hα).mpr hp
  have hg : 0 < u g := (hz.pos_iff ht rz pz hT hα).mpr hs
  by_contra hq
  have hf : u f < 0 := lt_of_le_of_ne (le_of_not_gt fun h' =>
    hq ((hy.pos_iff ht ry py hQ hα).mp h')) (hy.generic ht ry α hα)
  have hxyz : ∀ β ∈ R, (0 < ⟪β,(x : B)⟫ ↔ 0 < ⟪β,(z : B)⟫) →
      (0 < ⟪β,(x : B)⟫ ↔ 0 < ⟪β,(y : B)⟫) := by
    intro β hβ
    simpa only [← px,← py,← pz,mem_posSet,hβ,true_and] using h β hβ
  obtain ⟨j,hj⟩ := balance_regular ry hxyz (m := (-u f).toNat) (n := (u d).toNat)
    (k := (u g).toNat) (by omega) (by omega) (by omega)
  have h₁ := (hx.nsmul (-u f).toNat).add (hy.nsmul (u d).toNat)
  have h₂ := (hz.nsmul (-u f).toNat).add (hy.nsmul (u g).toNat)
  apply (h₁.add (h₂.nsmul j)).generic ht hj α hα
  rw [map_add,map_nsmul,balance u hd hf,balance u hg hf,smul_zero,add_zero]

include ht hP hQ hT h in
/-- The twisted sign condition implies both dynamic radical inclusions. -/
theorem chamberDistance : IsDistanceAdditive (co p) (co q) (co s) := by
  have := X.D.reductive.smooth
  have := X.D.reductive.connectedSpace
  constructor
  · apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots inferInstance inferInstance ht.1.1.1 ι₀
    intro α hα hp
    exact between ht hP hQ hT h hα.1 hp hα.2
  · change radical (Dynamic.oppositeCocharacter (co p)) ⊓ radical (Dynamic.oppositeCocharacter (co s)) ≤
      radical (Dynamic.oppositeCocharacter (co q))
    simp only [← groupHom_neg_comp_eq_oppositeCocharacter]
    apply RelativeRoot.dynamicUnipotent_inf_le_of_positiveRoots inferInstance inferInstance ht.1.1.1 ι₀
    intro α hα hp
    have h' := between ht hP hQ hT h (neg_root ht hα.1)
    have hs := hα.2
    simp only [map_neg,LinearMap.neg_apply] at h' hp hs ⊢
    exact h' hp hs

end Langlands.Stabilization.Local.WeightedPadic.RationalChambers
