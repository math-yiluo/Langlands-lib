import Langlands.Endoscopy.Classification.OrderedJacquet
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Filtration.FixedCentralTrace
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Recovering the ordered Jacquet identity from positive translates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet HarmonicAnalysis Filter MeasureTheory
open scoped Classical
universe u v w i g r o a

namespace OrderedJacquetProof

/-- Sequences whose integer translates belong to a common finite-dimensional space. -/
def recurrent : Submodule ℂ (ℤ → ℂ) where
  carrier := { f | ∃ S : Submodule ℂ (ℤ → ℂ), S.FG ∧ ∀ i : ℤ, (fun n => f (n+i)) ∈ S }
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro f h ⟨S, hS, hf⟩ ⟨T, hT, hh⟩
    refine ⟨S ⊔ T, hS.sup hT, fun i => ?_⟩
    exact Submodule.add_mem_sup (hf i) (hh i)
  smul_mem' := by
    rintro c f ⟨S, hS, hf⟩
    exact ⟨S, hS, fun i => S.smul_mem c (hf i)⟩

theorem mul_mem {f h : ℤ → ℂ} (hf : f ∈ recurrent) (hh : h ∈ recurrent) :
    (fun n => f n * h n) ∈ recurrent := by
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hh⟩ := hh
  exact ⟨S * T, hS.mul hT, fun i => Submodule.mul_mem_mul (hf i) (hh i)⟩

theorem unit_mem (z : ℂˣ) : (fun n : ℤ => (z : ℂ) ^ n) ∈ recurrent := by
  let f := fun n : ℤ => (z : ℂ) ^ n
  refine ⟨Submodule.span ℂ {f}, Submodule.fg_span_singleton _, fun i => ?_⟩
  change (fun n => (z : ℂ) ^ (n + i)) ∈ _
  convert (Submodule.span ℂ {f}).smul_mem (f i) (Submodule.subset_span (Set.mem_singleton f)) using 1
  ext n
  simp [f, zpow_add₀ (Units.ne_zero z), mul_comm]

/-- A common tail kills finitely many generators of the translate space. -/
theorem eq_zero {f : ℤ → ℂ} (hf : f ∈ recurrent) (ht : ∀ᶠ n : ℕ in atTop, f n = 0) :
    f 0 = 0 := by
  obtain ⟨S, hS, hs⟩ := hf
  let F := fun i n : ℤ => f (n+i)
  let V := Submodule.span ℂ (Set.range F)
  have hVS : V ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  have hV : V.FG := (Submodule.fg_iff_finiteDimensional V).mpr
    (Submodule.finiteDimensional_of_le hVS)
  have htail : ∀ g ∈ V, ∀ᶠ n : ℕ in atTop, g (n : ℤ) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      obtain ⟨m, hm⟩ := eventually_atTop.1 ht
      filter_upwards [eventually_ge_atTop (m + i.natAbs)] with n hn
      change f ((n : ℤ) + i) = 0
      rw [show (n : ℤ) + i = (((n : ℤ) + i).toNat : ℤ) by omega]
      apply hm
      omega
    | zero => exact Eventually.of_forall fun _ => rfl
    | add g h _ _ hg hh =>
      filter_upwards [hg, hh] with n h1 h2 using by simp [h1, h2]
    | smul c g _ hg => filter_upwards [hg] with n h1 using by simp [h1]
  obtain ⟨s, hs⟩ := hV
  have h : ∀ᶠ n : ℕ in atTop, ∀ g ∈ s, g (n : ℤ) = 0 := by
    refine (eventually_all_finset s).2 fun g hg => htail g ?_
    rw [← hs]
    exact Submodule.subset_span hg
  obtain ⟨n, hn⟩ := h.exists
  have hk : V ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℤ => ℂ) (n : ℤ)) := by
    rw [← hs]
    exact Submodule.span_le.mpr (fun g hg => hn g hg)
  have h0 : F (-(n : ℤ)) ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have he : f ((n : ℤ) + -(n : ℤ)) = 0 := hk h0
  simpa using he

section Character

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- The range of every translate is contained in the same space of fixed vectors. -/
theorem character_mem (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (z : Subgroup.center G)
    (f : SchwartzBruhat G) : (fun n : ℤ =>
      Character.distribution μ ρ hρ (GroupAction.leftTests (z.val ^ n) f)) ∈ recurrent := by
  obtain ⟨K, _, _, hK, h⟩ :=
    Hecke.exists_common_finiteDimensional_fixedVectors μ ρ hρ {f} ⊤
  let S := fixedVectors ρ K.toSubgroup
  let A := Hecke.integratedAction μ ρ hρ.1
  let T := fun i : ℤ => GroupAction.leftTests (z.val ^ i) f
  let R := fun i : ℤ => fixedCentralEnd ρ K.toSubgroup (z ^ i)
  have hf : (A f).range ≤ S := h f (Finset.mem_singleton_self f)
  have he (i : ℤ) (v : V) : A (T i) v = ρ (z ^ i).val (A f v) := by
    rw [Subgroup.coe_zpow]
    exact Hecke.integratedAction_leftTranslate μ ρ hρ.1 _ _ _
  have hT (i : ℤ) : (A (T i)).range ≤ S := by
    rintro _ ⟨v, rfl⟩
    rw [he]
    exact (R i ⟨A f v, hf ⟨v, rfl⟩⟩).property
  let B (i : ℤ) := FiniteRankEnd.onSubspace (A (T i)) S (hT i)
  let L : Module.End ℂ S →ₗ[ℂ] (ℤ → ℂ) :=
    { toFun := fun U n => LinearMap.trace ℂ S ((R n).comp U)
      map_add' := by intro U V; funext n; simp only [LinearMap.comp_add, map_add, Pi.add_apply]
      map_smul' := by intro c U; funext n; simp only [LinearMap.comp_smul, map_smul,
        RingHom.id_apply, Pi.smul_apply] }
  refine ⟨L.range, Submodule.fg_range L, fun i => ⟨B i, ?_⟩⟩
  funext n
  change LinearMap.trace ℂ S ((R n).comp (B i)) = Character.distribution μ ρ hρ (T (n+i))
  rw [Character.distribution_eq_subspace μ ρ hρ _ S (hT (n+i))]
  congr 1
  ext v
  change ρ (z ^ n).val (A (T i) v.val) = A (T (n+i)) v.val
  rw [he, he, zpow_add, Subgroup.coe_mul, map_mul, Module.End.mul_apply]

end Character

theorem levi_mem {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {P : Type}
    (C : LocalGroup.Cuts.{g,r} L H P) (p : P) (v : L.Irr.{g,r} →₀ ℂ)
    (z : Subgroup.center (C.cut p).M) (f : SchwartzBruhat (C.cut p).M) :
    (fun n : ℤ => C.levi p v (GroupAction.leftTests (z.val ^ n) f)) ∈ recurrent := by
  induction v using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact recurrent.zero_mem
  | add v w hv hw =>
    simp only [map_add, LinearMap.add_apply]
    exact recurrent.add_mem hv hw
  | single π c =>
    let := (C.cut p).lcM
    let := (C.cut p).haarM
    simp only [LocalGroup.Cuts.levi, Finsupp.linearCombination_single, LinearMap.smul_apply]
    exact recurrent.smul_mem c (character_mem _ _ (C.admissible p π) z f)

theorem tensor_mem {G H : Type g} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
    {T : Distribution G} {U : Distribution H}
    (ht : ∀ (b : Subgroup.center G) (f : SchwartzBruhat G),
      (fun n : ℤ => T (GroupAction.leftTests (b.val ^ n) f)) ∈ recurrent)
    (hu : ∀ (c : Subgroup.center H) (h : SchwartzBruhat H),
      (fun n : ℤ => U (GroupAction.leftTests (c.val ^ n) h)) ∈ recurrent)
    (d : Subgroup.center (G × H)) (k : SchwartzBruhat (G × H)) :
    (fun n : ℤ => Distribution.tensor T U (GroupAction.leftTests (d.val ^ n) k)) ∈ recurrent := by
  let b : Subgroup.center G := ⟨d.val.1, Subgroup.mem_center_iff.mpr fun x =>
    congrArg Prod.fst (Subgroup.mem_center_iff.mp d.property (x, 1))⟩
  let c : Subgroup.center H := ⟨d.val.2, Subgroup.mem_center_iff.mpr fun y =>
    congrArg Prod.snd (Subgroup.mem_center_iff.mp d.property (1, y))⟩
  obtain ⟨m, f, h, rfl⟩ := Distribution.TensorProductProof.exists_eq_sum_tensor k
  have hprod (n : ℤ) (j : Fin m) :
      GroupAction.leftTests (d.val ^ n) ((f j).tensor (h j)) =
        (GroupAction.leftTests (b.val ^ n) (f j)).tensor
          (GroupAction.leftTests (c.val ^ n) (h j)) := by
    ext x
    change f j ((d.val ^ n)⁻¹ * x).1 * h j ((d.val ^ n)⁻¹ * x).2 =
      f j ((b.val ^ n)⁻¹ * x.1) * h j ((c.val ^ n)⁻¹ * x.2)
    simp [b, c]
  simp only [map_sum, hprod, Distribution.tensor_apply_tensor]
  have hs := recurrent.sum_mem (t := Finset.univ)
    (fun j _ => mul_mem (ht b (f j)) (hu c (h j)))
  convert hs using 1
  funext n
  rw [Finset.sum_apply]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)

/-- The comparison holds for any independently chosen matches at the Levi. -/
theorem compare (hr : Y.Realizes) (hl : Y.Lifts)
    {v vp vn} (hv : D.SpectralPair x s v vp vn)
    (p : Y.P) (h : SchwartzBruhat (Y.ambient.cut p).M) (hh : Y.Supported p h)
    (k : ∀ z, Y.PairTest (Y.rows.target p z))
    (hk : ∀ z, (Y.leviOrbits p z).Matches h (k z)) :
    Y.ambient.levi p v h = ∑ z, Y.jacquetPair (Y.rows.target p z) vp vn (k z) := by
  obtain ⟨b, d, χ, N, f, t, hmatch, hv', hpair⟩ := hl p h hh k hk
  let F := fun n : ℤ => Y.ambient.levi p v (GroupAction.leftTests (b.val ^ n) h)
  let G := fun z (n : ℤ) => (χ z : ℂ) ^ n * Y.jacquetPair (Y.rows.target p z) vp vn
    (GroupAction.leftTests ((d z).val ^ n) (k z))
  have hF : F ∈ recurrent := levi_mem Y.ambient p v b h
  have hG (z) : G z ∈ recurrent :=
    mul_mem (unit_mem (χ z)) (tensor_mem
      (levi_mem Y.pos (Y.rows.target p z).1 vp)
      (levi_mem Y.neg (Y.rows.target p z).2 vn) (d z) (k z))
  have hrec := recurrent.sub_mem hF (recurrent.sum_mem
    (t := Finset.univ) (fun z _ => hG z))
  have ht : ∀ᶠ n : ℕ in atTop, (F - ∑ z, G z) (n : ℤ) = 0 := by
    filter_upwards [hmatch, hv' v, hpair vp vn] with n hm h1 h2
    simp only [Pi.sub_apply, Finset.sum_apply, F, G, zpow_natCast, sub_eq_zero]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun j _ =>
      hv _ (hm j).1 _ ((hr _ (hm j).1 _).mpr (hm j).2)
  have h0 := eq_zero hrec ht
  simpa only [Pi.sub_apply, Finset.sum_apply, F, G, zpow_zero, map_one,
    Module.End.one_apply, one_mul, sub_eq_zero] using h0

end OrderedJacquetProof

theorem orderedJacquet : OrderedJacquetStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x s Y hr hs hl v vp vn hv p
  choose T hT using hs p
  let J := fun z => Y.jacquetPair (Y.rows.target p z) vp vn
  refine ⟨fun z => (J z).comp (T z), ?_, ?_⟩
  · intro z h hh k hk
    let F := fun j => T j h
    let G := Function.update F z k
    have hF : ∀ j, (Y.leviOrbits p j).Matches h (F j) := fun j => hT j h hh
    have hG : ∀ j, (Y.leviOrbits p j).Matches h (G j) := by
      intro j
      by_cases hj : j = z
      · subst j
        simpa only [G, Function.update_self] using hk
      · simpa only [G, Function.update_of_ne hj] using hF j
    have he : ∑ j, J j (F j) = ∑ j, J j (G j) :=
      (OrderedJacquetProof.compare Y hr hl hv p h hh F hF).symm.trans
        (OrderedJacquetProof.compare Y hr hl hv p h hh G hG)
    have he' : ∑ j ∈ Finset.univ.erase z, J j (F j) =
        ∑ j ∈ Finset.univ.erase z, J j (G j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show G j = F j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z),
      ← Finset.sum_erase_add _ (fun j => J j (G j)) (Finset.mem_univ z), he'] at he
    have hz := add_left_cancel he
    rw [show G z = k from Function.update_self _ _ _] at hz
    exact hz
  · intro h hh
    exact OrderedJacquetProof.compare Y hr hl hv p h hh (fun z => T z h) (fun z => hT z h hh)

end Langlands.Endoscopy.Classification.PacketTable.Transfers
