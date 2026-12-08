import Langlands.Covering.KazhdanPatterson.KPSeparatedScalarJacquet
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductWeakSupport
import Langlands.Representation.Geometric.CentralScalarQuotient

/-! # The least block scalar modulus in a Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The selected block has room for exactly the weak support entries of smallest
scalar modulus. All entries have a common positive rank. -/
def HasKPWeakSupportScalarCut (s d : ℕ) (a : Fˣ) (b : ℝ)
    (least rest : Multiset (KPWeakClass hn K H c D ε)) : Prop :=
  0 < d ∧ 0 < b ∧ s = least.card * d ∧
    (∀ x ∈ least, x.1 = d ∧ ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ = b) ∧
    ∀ x ∈ rest, x.1 = d ∧ b < ‖kpWeakClassScalarValue hn K H c D ε hA a x‖

private theorem pow_card_le_prod_map {X : Type*} (S : Multiset X) (v : X → ℝ)
    {b : ℝ} (hb : 0 < b) (h : ∀ x ∈ S, b ≤ v x) : b ^ S.card ≤ (S.map v).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    have hx := h x (Multiset.mem_cons_self _ _)
    exact mul_le_mul hx (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))
      (pow_nonneg hb.le _) (hb.le.trans hx)

private theorem eq_of_minimal_prod_map {X : Type*} (S : Multiset X) (v : X → ℝ)
    {b : ℝ} (hb : 0 < b) (h : ∀ x ∈ S, b ≤ v x) (heq : (S.map v).prod = b ^ S.card) :
    ∀ x ∈ S, v x = b := by
  classical
  intro x hx
  apply le_antisymm _ (h x hx)
  by_contra! hlt
  have hrem (y : X) (hy : y ∈ S.erase x) : b ≤ v y := h y (Multiset.mem_of_mem_erase hy)
  have he := Multiset.cons_erase hx
  have hmul := lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (pow_pos hb (S.erase x).card))
    (mul_le_mul_of_nonneg_left (pow_card_le_prod_map (S.erase x) v hb hrem)
      (hb.le.trans (h x hx)))
  have hcard : S.card = (S.erase x).card + 1 := by
    rw [← Multiset.card_cons x, he]
  have hprod : (S.map v).prod = v x * ((S.erase x).map v).prod := by
    rw [← Multiset.prod_cons, ← Multiset.map_cons, he]
  rw [← pow_succ', ← hcard, ← hprod, heq] at hmul
  exact (lt_irrefl _) hmul

set_option maxHeartbeats 6000000 in
/-- The partition of the total weak support is forced at the selected block when the
factor in that block attains the least possible scalar modulus. -/
theorem HasKPWeakSupportScalarCut.separates_block_supports
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} {B : BlockShape r} {i : Fin B.length} {d : ℕ} {a : Fˣ} {b : ℝ}
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (B.size i) d a b least rest)
    {π : ∀ j : Fin B.length, KPFamilyRep K H c ε D (B.size j)}
    {S : Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hS : ∀ j, IsKPWeakCuspidalSupport hn hA K H c D ε (π j) (S j))
    (hπ : letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (htotal : least + rest = ∑ j, S j)
    (hmin : ‖kpBlockScalarPowerValue K H c D ε (π i) a‖ = b ^ least.card) :
    S i = least ∧ HasKPSeparatedWeakSupport hn K H c D ε hA B π i d a b := by
  classical
  obtain ⟨hd, hb, hsize, hleast, hrest⟩ := hcut
  let v (x : KPWeakClass hn K H c D ε) := ‖kpWeakClassScalarValue hn K H c D ε hA a x‖
  have hle (j : Fin B.length) : S j ≤ least + rest := by
    rw [htotal]
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)
  have hentry (j : Fin B.length) (x : KPWeakClass hn K H c D ε) (hx : x ∈ S j) :
      x.1 = d ∧ b ≤ v x := by
    rcases Multiset.mem_add.mp (Multiset.mem_of_le (hle j) hx) with hx | hx
    · exact ⟨(hleast x hx).1, (hleast x hx).2.ge⟩
    · exact ⟨(hrest x hx).1, (hrest x hx).2.le⟩
  have hcard : (S i).card = least.card := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      (S i).card * d = ((S i).map (fun _ => d)).sum := by simp
      _ = ((S i).map Sigma.fst).sum := congrArg Multiset.sum
        (Multiset.map_congr rfl fun x hx => (hentry i x hx).1.symm)
      _ = B.size i := (hS i).sum_fst_eq
      _ = least.card * d := hsize
  have hprod : ((S i).map v).prod = b ^ (S i).card := by
    rw [← Multiset.norm_prod_map, ← (hS i).scalarPowerValue_eq_prod hn K H c D ε hA hmd hπ a,
      ← norm_kpBlockScalarPowerValue hn K H c D ε hA, hmin, hcard]
  have hvalues := eq_of_minimal_prod_map (S i) v hb (fun x hx => (hentry i x hx).2) hprod
  have hchosen : S i = least := by
    let p : KPWeakClass hn K H c D ε → Prop := fun x => v x = b
    have hs : (S i).filter p = S i := Multiset.filter_eq_self.mpr hvalues
    have hs₀ : least.filter p = least := Multiset.filter_eq_self.mpr fun x hx => (hleast x hx).2
    have hs₁ : rest.filter p = 0 := Multiset.filter_eq_nil.mpr fun x hx => (ne_of_gt (hrest x hx).2)
    have h := Multiset.filter_le_filter (p := p) (hle i)
    rw [Multiset.filter_add, hs, hs₀, hs₁, add_zero] at h
    exact Multiset.eq_of_le_of_card_le h hcard.ge
  refine ⟨hchosen, hd, hb, fun j => ⟨S j, hS j, ?_⟩⟩
  intro x hx
  refine ⟨(hentry j x hx).1, ?_, ?_⟩
  · rintro rfl
    exact hvalues x hx
  · intro hj
    have hij : i ≠ j := Ne.symm hj
    have hpair : S i + S j ≤ least + rest := by
      rw [htotal, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
    have hjrest : S j ≤ rest := by simpa [hchosen] using hpair
    exact (hrest x (Multiset.mem_of_le hjrest hx)).2

set_option maxHeartbeats 8000000 in
/-- A nonzero scalar subquotient of a two-block Jacquet module is irreducible if the original
irreducible representation has a weak support with a scalar cut at the chosen block and the
subquotient attains the modulus of that cut. -/
theorem isIrreducible_of_minimalScalarJacquetSubquotient
    (hmd : ∀ (s : ℕ) (T : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle T (fun k => K (T.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (T.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {I : Finset (Fin (r - 1))}
    (hlen : (kpRootShape r I).length = 2)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (kpRootShape r I) (fun j => K ((kpRootShape r I).size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((kpRootShape r I).leviEmbedding F))
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    {i : Fin (kpRootShape r I).length} {d : ℕ} {a : Fˣ} {b : ℝ}
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA ((kpRootShape r I).size i) d a b least rest) :
    letI := (D r).topology
    ∀ (W : SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 r) I)) [Nontrivial W],
      W.IsSubquotient ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj)) →
      ∀ γ : ℂ, ‖γ‖ = b ^ least.card →
        (∀ w : W, W.representation
          (coveredLeviBlockScalarPower (kpRootShape r I) (𝒢 r)
            (fun j => K ((kpRootShape r I).size j)) H c m n i a) w = γ • w) → W.IsIrreducible := by
  classical
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  intro W _ hW γ hγ hWscalar
  let B := kpRootShape r I
  have hB : 0 < B.length := by simp [B, hlen]
  let L : kpStandardLevi (𝒢 r) I :=
    coveredLeviBlockScalarPower B (𝒢 r) (fun j => K (B.size j)) H c m n i a
  let z : Subgroup.center (kpStandardLevi (𝒢 r) I) :=
    ⟨L, coveredLeviBlockScalarPower_mem_center B (𝒢 r) (fun j => K (B.size j)) H c m n hA i a⟩
  let Jac := kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)
  let Ind := kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)
  let P' := SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj
  have hP' : P'.IsIrreducible := (smoothPullback_isIrreducible_iff _ P.obj).mpr hP
  let Q := ((kpNormalizedJacquet (𝒢 r) (D r) hn ε B).obj P)
  let eQ : Q.obj ≅ Jac.obj P' := kpNormalizedJacquetWholeLeviIso (𝒢 r) (D r) hn ε I P
  have hJfin := kpLeviJacquet_hasFiniteLength_of_isIrreducible (𝒢 r) (D r) hn
    (Finset.subset_univ I) P' hP'
  obtain ⟨Y, hY, hYquot, hYscalar⟩ := SmoothRep.exists_irreducible_quotient_of_scalar_subquotient
    z γ hJfin hW hWscalar
  let Y' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B :=
    ⟨Y, GenuineSmoothRep.property_of_subquotient _ ε
      (hYquot.isSubquotient.of_iso_right eQ.symm) Q.property⟩
  obtain ⟨π, ω, hπ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    B n (𝒢 r) hn (D r) ε (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB
    Y' hY (leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn B Y hY)
  have hYP : P'.IsSubrepresentation (Ind.obj Y) := by
    obtain ⟨q, hq⟩ := hYquot
    have hq0 : q ≠ 0 := by
      intro hz
      obtain ⟨y, hy⟩ := FiniteIndexRestriction.exists_ne_zero _ hY
      obtain ⟨x, hx⟩ := hq y
      rw [hz] at hx
      exact hy hx.symm
    let adj := kpLeviFirstAdjunction (𝒢 r) (D r) hn (Finset.subset_univ I)
    let f := (adj.homEquiv P' Y) q
    have hJac := kpLeviJacquet_mapsShortExactIntertwiners (𝒢 r) (D r) hn (Finset.subset_univ I)
      ((kpLeviParabolicGeometry F r n (𝒢 r) (D r) hn).2.1 I Finset.univ (Finset.subset_univ I))
    let : Jac.PreservesZeroMorphisms :=
      Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Jac hJac
    have hf : SmoothRep.hom f ≠ 0 := by
      intro hf
      have hf' : f = 0 := congrArg (fun g => SmoothRep.ofHom g) hf
      have he := (adj.homEquiv P' Y).symm_apply_apply q
      change (adj.homEquiv P' Y).symm f = q at he
      rw [hf', Adjunction.homEquiv_counit] at he
      exact hq0 (by simpa only [Functor.map_zero, Limits.zero_comp] using he.symm)
    let : P'.representation.IsIrreducible := hP'
    exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom f)).resolve_right hf⟩
  let V := (kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj Y'
  let eV : SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) V.obj ≅ Ind.obj Y :=
    kpNormalizedInductionWholeLeviIso (𝒢 r) (D r) hn ε I Y'
  have hPV : P.obj.IsSubrepresentation V.obj := by
    obtain ⟨f, hf⟩ := hYP.of_iso_right eV.symm
    let e := kpWholeLeviEquiv (𝒢 r) (D r)
    let j : P.obj ⟶ V.obj := SmoothRep.ofHom
      { toLinearMap := (SmoothRep.hom f).toLinearMap
        isIntertwining' := fun g => by
          obtain ⟨k, rfl⟩ := e.surjective g
          exact (SmoothRep.hom f).isIntertwining' k }
    exact ⟨j, hf⟩
  obtain ⟨J, hJ, ρ, hρ, hρc, j, hj⟩ := (kpLeviCuspidalTheory F r n (𝒢 r) (D r) hn I).1 Y hY
  obtain ⟨_, _, α, hα, _, _, _, _, hrows⟩ :=
    exists_isKPWeakBlockSupport_of_rootEmbedding hn K H c D ε hA hmd hJ hB π hπ m ω Y' hτ
      ρ hρ hρc ⟨j, hj⟩
  let S (l : Fin B.length) : Multiset (KPWeakClass hn K H c D ε) :=
    ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B (kpLeviRefinementOfSubset hJ) k = l),
      {kpWeakClassOf hn K H c D ε (α k) (hα k)}
  have hS (l : Fin B.length) : IsKPWeakCuspidalSupport hn hA K H c D ε (π l) (S l) := hrows l
  have hV : IsKPInducedProduct hn hA K H c D ε B hB π ω V :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ
  have hsum := hV.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc hr hπ hS hP hPV hU
  have hact : ∀ y : Y, Y.representation L y = kpBlockScalarPowerValue K H c D ε (π i) a • y := by
    rw [kpBlockScalarPowerValue, (hS i).scalarPowerValue_eq_prod hn K H c D ε hA hmd (hπ i) a]
    exact hτ.blockScalarPower_action_of_weakSupport hn K H c D ε hA hmd B hB π m ω Y' i
      (hπ i) (hS i) a
  obtain ⟨y, hy⟩ := FiniteIndexRestriction.exists_ne_zero _ hY
  have hscalar : γ = kpBlockScalarPowerValue K H c D ε (π i) a :=
    smul_left_injective ℂ hy ((hYscalar y).symm.trans (hact y))
  have hmin : ‖kpBlockScalarPowerValue K H c D ε (π i) a‖ = b ^ least.card := hscalar ▸ hγ
  have hsep := (hcut.separates_block_supports hn K H c D ε hA hmd hS (hπ i) hsum hmin).2
  have hJac := kpLeviJacquet_mapsShortExactIntertwiners (𝒢 r) (D r) hn (Finset.subset_univ I)
    ((kpLeviParabolicGeometry F r n (𝒢 r) (D r) hn).2.1 I Finset.univ (Finset.subset_univ I))
  obtain ⟨f, hf⟩ := hYP
  have hJsub : (Jac.obj P').IsSubrepresentation (Jac.obj (Ind.obj Y)) :=
    ⟨Jac.map f, ExactSmoothTransport.map_injective Jac hJac f hf⟩
  have hWX := smoothSubquotientTransitivity ℂ _ (Jac.obj (Ind.obj Y)) (Jac.obj P') W
    hW hJsub.isSubquotient
  exact isIrreducible_of_scalar_subquotient_kpLeviJacquet_kpLeviInduction
    hn K H c D ε hA hmd hlen hπ hτ hsep W hWX (fun w => hscalar ▸ hWscalar w)

end Langlands.KazhdanPatterson
