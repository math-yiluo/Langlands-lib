import Langlands.Endoscopy.GenericIntertwining.StandardNilradicalWeights
import Langlands.Endoscopy.Classical.TitsUnitaryClassificationProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof

/-! # Computing the nilradical weights of a standard matrix parabolic -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight
open EvenOrthogonal (Cuts)
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v g r

namespace ArthurNormalization

variable {k : Kind} {n : ℕ} {K : Type r} [Field K] {G : Type g} [Group G]

/-- Dominance excludes negative coroots, and the level detects every nonzero
restriction of a positive coroot. -/
theorem nilradicalWeights_of_dominant {A : Frame k n K G} {L : Levi k n} {H : Subgroup G}
    (h : L.Standard) (hl : NonnegativeOn A H L.level)
    (hd : ∀ y ∈ L.splitCenter, NonnegativeOn A H y → ∀ r ∈ positive k n, 0 ≤ dotProduct r y) :
    nilradicalWeights A L H = positiveWeights L := by
  ext β
  constructor
  · intro hβ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
    obtain ⟨hr, y, hy, hn, hp⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_erase.mpr
    refine ⟨fun he => ?_, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
    · exact hp.ne' ((restrict_eval r y hy).symm.trans (congrFun he y))
    rcases Finset.mem_union.mp hr with hr | hr
    · exact hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    rw [neg_dotProduct] at hp
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (hd y hy hn s hs))) hp)
  · intro hβ
    have hp := eval_level_pos h hβ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
    rw [restrict_eval r L.level (level_mem h)] at hp
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ hr, L.level, level_mem h, hl, hp⟩, rfl⟩

private theorem antitone_of_steps {d : ℕ} {f : Fin d → ℤ}
    (h : ∀ i j : Fin d, i.val + 1 = j.val → f j ≤ f i) : Antitone f := by
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d => exact Fin.antitone_iff_succ_le.mpr fun i => h _ _ rfl

private theorem dominant_of_antitone {y : Lattice n} (h : Antitone (exponent k y))
    (r : Lattice n) (hr : r ∈ positive k n) : 0 ≤ dotProduct r y := by
  have hle (i j : Fin n) (hij : i < j) : y j ≤ y i := by
    have e := h (show left k i ≤ left k j from hij.le)
    rwa [exponent_left, exponent_left] at e
  have hnn (hk : k ≠ .linear) (i : Fin n) : 0 ≤ y i := by
    have hdim := two_mul_le_dim (n := n) k hk
    have e := h (show left k i ≤ (left k i).rev by
      rw [Fin.le_def, Fin.val_rev]; simp only [left]; omega)
    rw [exponent_left, exponent_rev_left _ hk] at e
    omega
  rcases Coroot.positive_iff.mp hr with ⟨i, j, hij, rfl⟩ | ⟨hk, i, j, _, rfl⟩ |
      ⟨hk, i, rfl⟩ | ⟨hk, i, rfl⟩ <;>
    simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul]
  · exact sub_nonneg.mpr (hle i j hij)
  · exact add_nonneg (hnn hk i) (hnn hk j)
  · have hi := hnn (by simp [hk]) i
    exact add_nonneg hi hi
  · exact hnn (by simp [hk]) i

attribute [local instance] SplitBC.padic_charZero

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  (b : SplitBC.Family) (c : Cuts n)

theorem splitBC_nilradicalWeights :
    nilradicalWeights (BC.frame F b n) (BC.level b c) (SplitBC.standardParabolic (b := b) F c).P =
      positiveWeights (BC.level b c) := by
  apply nilradicalWeights_of_dominant (BC.geometry F b n c).1.2.1
  · intro g hg i j hij
    apply neg_le_neg_iff.mp
    change BC.Transporter.lab b c i ≤ BC.Transporter.lab b c j
    rw [BC.Transporter.lab_eq, BC.Transporter.lab_eq]
    apply le_of_not_gt
    intro hlt
    apply hij
    have he := (SelfDualBlocks.mem_parabolic_iff F.Carrier
      (SplitBC.cutLabel_monotone (b := b) c) g.val).mp hg _ _ hlt
    cases b <;> exact he
  intro y _ hy
  apply dominant_of_antitone
  apply antitone_of_steps
  intro i j hij
  obtain ⟨g, _, hup, hne⟩ := BC.Transporter.step_raw (b := b) (n := n) F.Carrier
    (fun _ => 0) (by intro; simp) (BC.Transporter.idx i) (BC.Transporter.idx j) hij rfl
  apply hy g _ i j
  · cases b <;> exact hne
  exact (SelfDualBlocks.mem_parabolic_iff F.Carrier (SplitBC.cutLabel_monotone (b := b) c)
    g.val).mpr fun x y hxy => hup x y (lt_of_not_ge fun h =>
      hxy.not_ge (SplitBC.cutLabel_monotone c h))

theorem unitary_nilradicalWeights :
    nilradicalWeights (Unitary.frame F E b n) (Unitary.level b c)
      (QuasiSplitUnitary.standardParabolic F E b c).P = positiveWeights (Unitary.level b c) := by
  apply nilradicalWeights_of_dominant (Unitary.geometry F E b n c).1.2.1
  · intro g hg i j hij
    have hle : SplitBC.cutLabel b c i ≤ SplitBC.cutLabel b c j := by
      exact le_of_not_gt fun hlt => hij ((SelfDualBlocks.mem_parabolic_iff E.Carrier
        (SplitBC.cutLabel_monotone (b := b) c) g.val).mp hg i j hlt)
    have he (x : SplitBC.Index b n) : exponent .linear (Unitary.level b c).level x =
        -SplitBC.cutLabel b c x := exponent_left .linear _ x
    exact (he j).le.trans ((neg_le_neg hle).trans (he i).ge)
  intro y _ hy
  apply dominant_of_antitone
  apply antitone_of_steps
  intro i j hij
  obtain ⟨g, _, hup, hne⟩ := Unitary.Transporter.step_raw (QuasiSplitUnitary.conjugation F E)
    (QuasiSplitUnitary.conjugation_sq F E) (l := fun _ => 0) (by intro; simp) monotone_const
    i j hij rfl
  refine hy g ?_ i j hne
  exact (SelfDualBlocks.mem_parabolic_iff E.Carrier (SplitBC.cutLabel_monotone (b := b) c)
    g.val).mpr fun x y hxy => hup x y (lt_of_not_ge fun h =>
      hxy.not_ge (SplitBC.cutLabel_monotone c h))

end ArthurNormalization

theorem standardNilradicalWeights : StandardNilradicalWeightsStatement.{u,v} :=
  ⟨fun F b _ c => ArthurNormalization.splitBC_nilradicalWeights F b c,
   fun F E _ _ b _ c => ArthurNormalization.unitary_nilradicalWeights F E b c⟩

end Langlands.Endoscopy.GenericIntertwining
