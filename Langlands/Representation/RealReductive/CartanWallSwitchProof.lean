import Langlands.Representation.RealReductive.CartanWallSwitchStatement
import Langlands.Representation.RealReductive.CartanWallFactorProof
import Langlands.Representation.RealReductive.CartanTriangularityProof
import Langlands.Representation.RealReductive.CoordinateMinorProof
import Langlands.Representation.RealReductive.Sl2RootSwitchProof
import Langlands.Representation.RealReductive.PositiveAdjointExpProof

open Module Langlands.LinearAlgebra.WeightedBasis Langlands.RealReductive.AdjointEnd
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

section
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

private theorem exp_cancel {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V]
    (E : V) (s : ℂ) : expAd V (s • E) * expAd V (-s • E) = 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Module.End ℂ V)
  rw [expAd_eq, expAd_eq, neg_smul, map_neg,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

end

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {i : Fin (finrank ℂ R.complexLieAlgebra)}
  {f d g : Dual ℝ (h →ₗ[ℝ] ℂ)} {T : Module.End ℂ R.complexLieAlgebra}

local notation "L" => R.complexLieAlgebra
local notation "N" => B.positive d
local notation "E" => B.b i
local notation "w" => d ∘ B.root

private structure WallUnit (B : R.CartanRootFrame h) (d : Dual ℝ (h →ₗ[ℝ] ℂ))
    (S : Module.End ℂ L) : Prop where
  lie : ∀ X Y, S ⁅X, Y⁆ = ⁅S X, S Y⁆
  stable : ∀ X ∈ B.positive d, S X ∈ B.positive d
  minor : B.positiveMinor d S = 1

private theorem WallUnit.mul {S U : Module.End ℂ L} (hs : B.WallUnit d S) (hu : B.WallUnit d U) :
    B.WallUnit d (S * U) where
  lie X Y := by rw [Module.End.mul_apply, hu.lie, hs.lie]; rfl
  stable X hX := hs.stable _ (hu.stable X hX)
  minor := by
    have he : B.positiveMinor d (S * U) = B.positiveMinor d S * B.positiveMinor d U :=
      (coordinateMinor_rules ℂ L _ B.b (fun j => 0 < d (B.root j)) U hu.stable).1 S
    rw [he, hs.minor, hu.minor, one_mul]

private theorem wallUnit_exp {X : L} (hx : X ∈ Wt B.b (w) 0) (hp : X ∈ B.positive f) :
    B.WallUnit d (expAd L X) := by
  obtain ⟨_, _, hpres, _, _, _, hdet⟩ := positiveAdjointExp L _ B.b _ (B.graded f) X hp
  refine ⟨fun Y Z => ?_, hpres _ ?_, hdet _⟩
  · exact LinearMap.congr_fun (exp_mul_ad (D := LieAlgebra.ad ℂ L X)
      (fun a b => by simp only [LieAlgebra.ad_apply]; exact leibniz_lie X a b) Y) Z
  · intro Y hY
    have hm := (B.graded d).lie_mem_fgt_right (wt_le_fge hx) (show Y ∈ Fgt B.b (w) 0 from hY)
    rw [zero_add] at hm
    exact hm

private theorem Crosses.exp_left (hc : B.Crosses i f d g) (t : ℂ) :
    B.WallUnit d (expAd L (t • E)) :=
  wallUnit_exp (f := f) (Submodule.smul_mem _ _ (basis_mem_supp B.b hc.zero))
    (Submodule.smul_mem _ _ (basis_mem_supp B.b ((hc.before i).mpr (.inr rfl))))

private theorem Crosses.exp_right (hc : B.Crosses i f d g) (q : B.RootTriple i) :
    B.WallUnit d (expAd L q.F) := by
  have hw : q.F ∈ Wt B.b (w) 0 := by
    have he := B.root_le_wt d _ q.memF
    rwa [map_neg, hc.zero, neg_zero] at he
  have hp := q.memF
  rw [B.space] at hp
  exact wallUnit_exp (f := g) hw (supp_mono B.b (fun j hj => (hc.after j).mpr (.inr hj)) hp)

private theorem Crosses.switch (hc : B.Crosses i f d g) (q : B.RootTriple i) (r : Bool) (s : ℂ) :
    B.WallUnit d (q.switch r s) := by
  cases r
  · exact hc.exp_left (-s)
  · exact (hc.exp_left s⁻¹).mul (((hc.exp_left (-1)).mul (hc.exp_right q)).mul (hc.exp_left (-1)))

private theorem root_scalar (hh : R.IsThetaStableCartan h) {α : h →ₗ[ℝ] ℂ} (ha : α ≠ 0)
    {X : L} (hx : X ∈ R.cartanRootSpace h α) (hn : X ≠ 0)
    {Y : L} (hy : Y ∈ R.cartanRootSpace h α) : ∃ c : ℂ, Y = c • X := by
  have hr : R.IsCartanRoot h α := ⟨ha, (R.cartanRootSpace h α).ne_bot_iff.mpr ⟨_, hx, hn⟩⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨X, hx⟩ : R.cartanRootSpace h α)
    (fun h => hn (congrArg Subtype.val h))).mp (R.finrank_cartanRootSpace_eq_one hh hr) ⟨Y, hy⟩
  exact ⟨c, congrArg Subtype.val hc.symm⟩

private theorem Crosses.lines (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (ht : B.FixesModuloPositive d T) :
    (∀ X ∈ N, T X ∈ N) ∧ ∃ a b : ℂ, a * b = 1 ∧ T E - a • E ∈ N ∧ T q.F - b • q.F ∈ N := by
  obtain ⟨hu, hr, hz⟩ := (cartanTriangularity R h hh B d).1 T hl ht
  have he : E ∈ Wt B.b (w) 0 := basis_mem_supp B.b hc.zero
  have hf : q.F ∈ Wt B.b (w) 0 := by
    have hm := B.root_le_wt d _ q.memF
    rwa [map_neg, hc.zero, neg_zero] at hm
  obtain ⟨a, ha⟩ := root_scalar hh q.nonzero (B.mem i) q.triple.e_ne_zero (hr _ _ (B.mem i))
  obtain ⟨b, hb⟩ := root_scalar hh (neg_ne_zero.mpr q.nonzero) q.memF q.triple.f_ne_zero
    (hr _ _ q.memF)
  refine ⟨fun _ hX => hu.mapsTo_fgt hX, a, b, ?_, ha ▸ hu.sub_gr_mem he, hb ▸ hu.sub_gr_mem hf⟩
  have heq := projEq_lie (B.graded d) Langlands.LinearAlgebra.WeightedBasis.isUpper_one hu he hf
  rw [Module.End.one_apply, ← hl, gr_one, Module.End.one_apply,
    projEq_apply T ((B.graded d).lie_mem_wt he hf), q.triple.lie_e_f, hz _ q.memH,
    ha, hb, smul_lie a E (b • q.F), lie_smul b E q.F, q.triple.lie_e_f, smul_smul] at heq
  exact (smul_left_injective ℂ q.triple.h_ne_zero) (heq.symm.trans (one_smul ℂ q.H).symm)

private theorem Crosses.cartan_action (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (ht : B.FixesModuloPositive f T) :
    ∀ Y ∈ R.cartanRootSpace h 0, T Y - expAd L (q.parameter T • E) Y ∈ N := by
  intro Y hy
  obtain ⟨a, ha, ha'⟩ := q.pair Y hy
  have hact := (sl2RootSwitch L _ _ _ q.triple (q.parameter T)).2.2.2.2.2 Y a ha ha'
  rw [hact.1]
  exact (cartanWallFactor R h hh B i).2 q f d hc.zero
    (fun j hj => ((hc.before j).mp hj).symm) T hl ht Y hy a ha

private theorem Crosses.factor (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (ht : B.FixesModuloPositive f T) :
    let s := q.parameter T
    (∀ X ∈ N, T X ∈ N) ∧ ∃ a b : ℂ, a * b = 1 ∧ T E - a • E ∈ N ∧
      T q.F - b • expAd L (s • E) q.F ∈ N := by
  intro s
  let S := expAd L (-s • E) * T
  have he : expAd L (s • E) * S = T := by rw [← mul_assoc, exp_cancel, one_mul]
  have hs : B.FixesModuloPositive d S := by
    intro Y hy
    obtain ⟨a, ha, ha'⟩ := q.pair Y hy
    have hact := (sl2RootSwitch L _ _ _ q.triple s).2.2.2.2.2 Y a ha ha'
    have hm := (hc.exp_left (-s)).stable _ (hc.cartan_action q hh hl ht Y hy)
    rw [map_sub, hact.2.1] at hm
    exact hm
  have hls (X Y) : S ⁅X, Y⁆ = ⁅S X, S Y⁆ := by
    rw [show S = expAd L (-s • E) * T from rfl, Module.End.mul_apply, hl, (hc.exp_left (-s)).lie]
    rfl
  obtain ⟨hstable, a, b, hab, ha, hb⟩ := hc.lines q hh hls hs
  refine ⟨?_, a, b, hab, ?_, ?_⟩
  · intro X hX
    rw [← he]
    exact (hc.exp_left s).stable _ (hstable X hX)
  · have hm := (hc.exp_left s).stable _ ha
    rw [map_sub, map_smul, (sl2RootSwitch L _ _ _ q.triple s).1, ← Module.End.mul_apply,
      he] at hm
    exact hm
  · have hm := (hc.exp_left s).stable _ hb
    rw [map_sub, map_smul, ← Module.End.mul_apply, he] at hm
    exact hm

private theorem Crosses.velocity (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (ht : ∀ X ∈ N, T X ∈ N) (X : L) (hx : X ∈ B.positive f) :
    -(B.b.repr (T ⁅X, q.H⁆) i) / 2 = B.b.repr (T E) i * B.b.repr X i := by
  classical
  let a := B.b.repr X i
  have hr : X - a • E ∈ Fgt B.b (w) 0 := by
    intro j hj
    rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, B.b.repr_self, Finsupp.single_apply]
    split_ifs with he
    · subst j; simp [a]
    · rw [smul_zero, sub_zero]
      exact hx j (fun hp => he (((hc.before j).mp hp).resolve_left hj).symm)
  have hw := B.root_le_wt d _ q.memH
  rw [map_zero] at hw
  have hm := (B.graded d).lie_mem_fgt_left hr (wt_le_fge hw)
  rw [zero_add] at hm
  have hzero := ht _ hm i (not_lt.mpr hc.zero.le)
  have hskew : ⁅E, q.H⁆ = -((2 : ℂ) • E) := by rw [← lie_skew, q.triple.lie_h_e_smul ℂ]
  rw [sub_lie, smul_lie a E q.H, hskew, map_sub, map_smul, map_neg, map_smul, map_sub,
    Finsupp.sub_apply, map_smul, Finsupp.smul_apply, map_neg, Finsupp.neg_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hzero
  dsimp only [a] at hzero
  linear_combination -hzero / 2

private theorem Crosses.new_cartan (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (ht : B.FixesModuloPositive f T) (r : Bool) (hr : r = true → q.parameter T ≠ 0) :
    B.FixesModuloPositive g (q.switch r (q.parameter T) * T) := by
  intro Y hy
  obtain ⟨a, ha, ha'⟩ := q.pair Y hy
  let s := q.parameter T
  have hact := (sl2RootSwitch L _ _ _ q.triple s).2.2.2.2.2 Y a ha ha'
  have hm := (hc.switch q r s).stable _ (hc.cartan_action q hh hl ht Y hy)
  rw [map_sub] at hm
  have hn : N ≤ B.positive g := supp_mono B.b (fun j hj => (hc.after j).mpr (.inl hj))
  have he : q.switch r s (expAd L (s • E) Y) - Y ∈ B.positive g := by
    cases r
    · rw [show q.switch false s (expAd L (s • E) Y) = Y from hact.2.1, sub_self]
      exact Submodule.zero_mem _
    · rw [show q.switch true s (expAd L (s • E) Y) = Y + (s * a) • q.F from hact.2.2 (hr rfl),
        add_sub_cancel_left]
      have hf := q.memF
      rw [B.space] at hf
      exact Submodule.smul_mem _ _ (supp_mono B.b (fun j hj => (hc.after j).mpr (.inr hj)) hf)
  have hs := add_mem (hn hm) he
  rw [sub_add_sub_cancel] at hs
  exact hs

private theorem Crosses.minor_after (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (ht : ∀ X ∈ N, T X ∈ N)
    (b : ℂ) (hb : T q.F - b • q.F ∈ N) : B.positiveMinor g T = b * B.positiveMinor d T := by
  have hα : R.IsCartanRoot h (-B.root i) := ⟨neg_ne_zero.mpr q.nonzero,
    (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨_, q.memF, q.triple.f_ne_zero⟩⟩
  obtain ⟨j, hj, hj'⟩ := B.unique _ hα
  have hjm : B.b j ∈ R.cartanRootSpace h (-B.root i) := hj ▸ B.mem j
  obtain ⟨u, hu⟩ := root_scalar hh hα.1 q.memF q.triple.f_ne_zero hjm
  have hbj : T (B.b j) - b • B.b j ∈ N := by
    rw [hu, map_smul, smul_comm b u, ← smul_sub]
    exact Submodule.smul_mem _ _ hb
  have hz : d (B.root j) = 0 := by rw [hj, map_neg, hc.zero, neg_zero]
  refine (coordinateMinor_rules ℂ L _ B.b (fun k => 0 < d (B.root k)) T ht).2 j
    (not_lt.mpr hz.le) b hbj (fun k => 0 < g (B.root k)) (fun k => ?_)
  rw [hc.after]
  exact or_congr_right ⟨hj' k, fun he => he.symm ▸ hj⟩

private theorem Crosses.minors (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (ht : ∀ X ∈ N, T X ∈ N)
    (a b : ℂ) (hab : a * b = 1) (ha : T E - a • E ∈ N)
    (hb : T q.F - b • expAd L (q.parameter T • E) q.F ∈ N)
    (r : Bool) (hr : r = true → q.parameter T ≠ 0) :
    B.positiveMinor g (q.switch r (q.parameter T) * T) * a ^ 2 =
      (if r then q.parameter T ^ 2 else 1) * B.positiveMinor f T := by
  let s := q.parameter T
  let S := q.switch r s
  let m := if r then s ^ 2 else 1
  have hs : B.WallUnit d S := hc.switch q r s
  have he : S (expAd L (s • E) q.F) = m • q.F := by
    have he' := (sl2RootSwitch L _ _ _ q.triple s).2.2.2
    cases r
    · change q.switch false s (expAd L (s • E) q.F) = (1 : ℂ) • q.F
      rw [one_smul]; exact he'.1
    · exact he'.2.1 (hr rfl)
  have hsf : (S * T) q.F - (b * m) • q.F ∈ N := by
    have hm := hs.stable _ hb
    rw [map_sub, map_smul, he, smul_smul] at hm
    exact hm
  have hst (X) (hX : X ∈ N) : (S * T) X ∈ N := hs.stable _ (ht _ hX)
  have hmin := coordinateMinor_rules ℂ L _ B.b (fun j => 0 < d (B.root j)) T ht
  have h0 : B.positiveMinor f T = a * B.positiveMinor d T :=
    hmin.2 i (not_lt.mpr hc.zero.le) a ha _ hc.before
  have h1 : B.positiveMinor d (S * T) = B.positiveMinor d T := by
    change coordinateMinor B.b _ (S * T) = _
    rw [hmin.1]
    exact (congrArg (· * B.positiveMinor d T) hs.minor).trans (one_mul _)
  change B.positiveMinor g (S * T) * a ^ 2 = m * B.positiveMinor f T
  rw [hc.minor_after q hh hst _ hsf, h1, h0]
  linear_combination a * m * B.positiveMinor d T * hab

private theorem Crosses.laws (hc : B.Crosses i f d g) (q : B.RootTriple i)
    (hh : R.IsThetaStableCartan h) (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (ht : B.FixesModuloPositive f T) : q.SwitchLaws f d g T := by
  obtain ⟨hn, a, b, hab, ha, hb⟩ := hc.factor q hh hl ht
  have he := ha i (not_lt.mpr hc.zero.le)
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, B.b.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at he
  subst a
  refine ⟨left_ne_zero_of_mul_eq_one hab, hn, hc.velocity q hn, fun r hr =>
    ⟨fun X Y => ?_, hc.new_cartan q hh hl ht r hr, hc.minors q hh hn _ _ hab ha hb r hr⟩⟩
  rw [Module.End.mul_apply, hl, (hc.switch q r _).lie]
  rfl

end RealReductiveGroup.CartanRootFrame

/-- Crossing a root wall preserves triangularity in the new chamber and
transforms the positive determinant by the indicated rank-one factor. -/
theorem cartanWallSwitch {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanWallSwitchStatement R := by
  intro h hh B i q f d g hc T hl ht
  exact hc.laws q hh hl ht

end Langlands.RealReductive
