import Langlands.Representation.RealReductive.PrincipalBracketPairingStatement
import Langlands.Representation.RealReductive.PrincipalLoweringProof
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # The principal bracket pairing from principal lowering -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem principal_mem_root_sum {H : P.splitPart} {r : ℝ} {Y : 𝔸}
    (hY : Y ∈ R.lieAlgebra) (hEig : adOp (H : 𝔸) Y = r • Y) :
    Y ∈ ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H = r), P.rootSpace α := by
  let A := ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H = r), P.rootSpace α
  let B := ⨆ α : Module.Dual ℝ P.splitPart, ⨆ (_ : α H ≠ r), P.rootSpace α
  let E := (adOp (H : 𝔸)).eigenspace
  have hr (α : Module.Dual ℝ P.splitPart) : P.rootSpace α ≤ E (α H) :=
    fun Z hZ => Module.End.mem_eigenspace_iff.mpr ((P.mem_rootSpace.mp hZ).2 H)
  have hA : A ≤ E r := iSup₂_le fun α hα => hα ▸ hr α
  have hB : B ≤ ⨆ s : ℝ, ⨆ (_ : s ≠ r), E s :=
    iSup₂_le fun α hα => (hr α).trans (le_iSup₂_of_le (α H) hα le_rfl)
  have hAB : Y ∈ A ⊔ B := by
    rw [← iSup_split (fun α => P.rootSpace α) (fun α => α H = r),
      P.iSup_rootSpace_eq_lieAlgebra]
    exact hY
  obtain ⟨X, hX, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hAB
  have hsum : X + Z ∈ E r := Module.End.mem_eigenspace_iff.mpr hEig
  have hz : Z ∈ E r := by simpa using (E r).sub_mem hsum (hA hX)
  have hdisjoint := iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (adOp (H : 𝔸))) r
  have hz₀ := Submodule.disjoint_def.mp hdisjoint Z hz (hB hZ)
  simpa only [hz₀, add_zero] using hX

private theorem principal_positive_root {D : P.splitPart}
    (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    {α : Dual ℝ P.splitPart} (ha : P.rootSpace α ≠ ⊥) (ht : 0 < α D) :
    α ∈ P.positiveRoots := by
  have hr : P.IsRoot α := ⟨by rintro rfl; exact lt_irrefl _ ht, ha⟩
  refine ⟨hr, ?_⟩
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hr) with hn | hp
  · have hD : D ∈ P.openPositiveChamber :=
      P.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr fun i => by rw [hd]; norm_num
    have h := hD (-α) ⟨P.isRoot_neg hr, by simpa only [LinearMap.neg_apply, neg_pos] using hn⟩
    rw [LinearMap.neg_apply, neg_pos] at h
    exact (ht.asymm h).elim
  · exact hp

private theorem principal_degree_one {D : P.splitPart}
    (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    {α : Dual ℝ P.splitPart} (ha : P.rootSpace α ≠ ⊥) (ht : α D = 1) :
    α ∈ P.simpleRestrictedRoots := by
  have lb (β : Dual ℝ P.splitPart) (hb : β ∈ P.positiveRoots) : 1 ≤ β D := by
    have hD : D ∈ P.openPositiveChamber :=
      P.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr fun i => by rw [hd]; norm_num
    obtain ⟨n, hn⟩ := P.exists_sum_simpleRestrictedRoots hb
    have he : β D = ((∑ i, n i : ℕ) : ℝ) := by
      rw [hn]
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        hd, smul_eq_mul, mul_one, Nat.cast_sum]
    have hp := hD β hb
    rw [he] at hp ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hp)
  refine ⟨P.principal_positive_root hd ha (by rw [ht]; norm_num), ?_⟩
  intro β hb γ hg e
  rw [e, LinearMap.add_apply] at ht
  linarith [lb β hb, lb γ hg]

private theorem principal_mem_nil {D : P.splitPart}
    (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    {t : ℝ} (ht : 0 < t) {X : 𝔸} (hx : X ∈ R.lieAlgebra) (he : adOp (D : 𝔸) X = t • X) :
    X ∈ P.nilradical := by
  refine (show (⨆ α : Dual ℝ P.splitPart, ⨆ (_ : α D = t), P.rootSpace α) ≤ P.nilradical
    from iSup₂_le fun α ha => ?_) (P.principal_mem_root_sum hx he)
  by_cases hz : P.rootSpace α = ⊥
  · exact hz.le.trans bot_le
  exact P.rootSpace_le_nilradical (P.principal_positive_root hd hz (ha.symm ▸ ht))

private theorem principal_represent (R : RealReductiveGroup 𝔸 G) (V : Submodule ℝ 𝔸)
    (f : Dual ℝ 𝔸) : ∃ X ∈ V, ∀ Y ∈ V, f Y = traceForm (R.dagger X) Y := by
  let B : V →ₗ[ℝ] Dual ℝ V := LinearMap.mk₂ ℝ (fun X Y : V => traceForm (R.dagger X) Y)
    (fun X Y Z => by
      change traceForm (R.dagger.linear ((X : 𝔸) + Y)) Z = _
      rw [map_add, traceForm_add_left])
    (fun r X Z => by
      change traceForm (R.dagger.linear (r • (X : 𝔸))) Z = _
      rw [map_smul, traceForm_smul_left, smul_eq_mul])
    (fun X Y Z => traceForm_add_right _ _ _)
    (fun r X Y => traceForm_smul_right _ _ _)
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    by_contra hn
    have h := traceForm_dagger_self_pos (R := R) (X := (X : 𝔸)) (fun e => hn (Subtype.ext e))
    exact h.ne' (LinearMap.congr_fun hX X)
  obtain ⟨X, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi (f.comp V.subtype)
  exact ⟨X, X.property, fun Y hy => (LinearMap.congr_fun hx ⟨Y,hy⟩).symm⟩

private theorem principal_orthogonal {i j : P.simpleRestrictedRoots} (hne : i ≠ j)
    {X Y : 𝔸} (hx : X ∈ P.rootSpace i.val) (hy : Y ∈ P.rootSpace j.val) :
    traceForm (R.dagger X) Y = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : P.splitPart, i.val H ≠ j.val H := by
    by_contra! h
    exact hne (Subtype.ext (LinearMap.ext h))
  have ht := traceForm_commutator_left (R.dagger X) (H : 𝔸) Y
  have hd := (P.mem_rootSpace.mp (P.dagger_mem_rootSpace hx)).2 H
  have he : R.dagger X * (H : 𝔸) - H * R.dagger X = i.val H • R.dagger X := by
    rw [LinearMap.neg_apply, neg_smul] at hd
    rw [← neg_sub, hd, neg_neg]
  rw [he, (P.mem_rootSpace.mp hy).2 H, traceForm_smul_left, traceForm_smul_right] at ht
  exact (mul_eq_zero.mp (by rw [sub_mul, ht, sub_self] :
    (i.val H - j.val H) * traceForm (R.dagger X) Y = 0)).resolve_left (sub_ne_zero.mpr hH)

private theorem principal_witness (hp : P.IsMinimal) {D : P.splitPart}
    (hc : D ∈ P.centralSplitOrthogonal) (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    (f : Dual ℝ 𝔸) (hf : ∀ i : P.simpleRestrictedRoots, ∃ X ∈ P.rootSpace i.val, f X ≠ 0) :
    ∃ S ∈ R.lieAlgebra, adOp (D : 𝔸) S = (-1 : ℝ) • S ∧
      (∀ t : ℝ, 0 < t → ∀ X : 𝔸, adOp (D : 𝔸) X = t • X → adOp S X = 0 → X = 0) ∧
      (∀ Y ∈ R.lieAlgebra, adOp (D : 𝔸) Y = (1 : ℝ) • Y → f Y = traceForm S Y) := by
  classical
  choose X hx hrep using fun i : P.simpleRestrictedRoots =>
    principal_represent R (P.rootSpace i.val) f
  have hn (i) : X i ≠ 0 := by
    obtain ⟨Y, hy, hY⟩ := hf i
    intro e
    apply hY
    rw [hrep i Y hy, e]
    rw [map_zero, traceForm_zero_left]
  let S := ∑ i, R.dagger (X i)
  refine ⟨S, R.lieAlgebra.toSubmodule.sum_mem fun i _ =>
    R.dagger_mem_lieAlgebra (P.mem_rootSpace.mp (hx i)).1, ?_,
    principalLowering P hp D hc hd X hx hn, ?_⟩
  · unfold S
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adOp_apply, (P.mem_rootSpace.mp (P.dagger_mem_rootSpace (hx i))).2 D,
      LinearMap.neg_apply, hd]
  · have hb (i : P.simpleRestrictedRoots) (Y : 𝔸) (hy : Y ∈ P.rootSpace i.val) :
        f Y = traceForm S Y := by
      let T : Dual ℝ 𝔸 := {
        toFun := fun Z => traceForm Z Y
        map_add' := fun Z W => traceForm_add_left Z W Y
        map_smul' := fun r Z => traceForm_smul_left r Z Y }
      change f Y = T (∑ j, R.dagger (X j))
      rw [map_sum, Finset.sum_eq_single i]
      · exact hrep i Y hy
      · exact fun j _ hji => P.principal_orthogonal hji (hx j) hy
      · simp
    intro Y hy he
    let V : Submodule ℝ 𝔸 := {
      carrier := {Z | f Z = traceForm S Z}
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, traceForm_comm, traceForm_zero_left]
      add_mem' := fun {Z W} hz hw => by
        change f (Z + W) = _
        rw [map_add, traceForm_add_right, show f Z = _ from hz, show f W = _ from hw]
      smul_mem' := fun r Z hz => by
        change f (r • Z) = _
        rw [map_smul, traceForm_smul_right, smul_eq_mul, show f Z = _ from hz] }
    refine (show (⨆ α : Dual ℝ P.splitPart, ⨆ (_ : α D = 1), P.rootSpace α) ≤ V from
      iSup₂_le fun α ha => ?_) (P.principal_mem_root_sum hy he)
    by_cases hz : P.rootSpace α = ⊥
    · exact hz.le.trans bot_le
    exact fun Z hZ => hb ⟨α, P.principal_degree_one hd hz ha⟩ Z hZ

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
private theorem principal_ad_grade {D X Y : 𝔸} {s t : ℝ}
    (hx : adOp D X = s • X) (hy : adOp D Y = t • Y) :
    adOp D (adOp X Y) = (s + t) • adOp X Y := by
  have h : adOp D (adOp X Y) - adOp X (adOp D Y) = adOp (adOp D X) Y := by
    rw [adOp_apply D X, adOp_commutator]
    rfl
  rw [hx, hy, adOp_smul, LinearMap.smul_apply, map_smul] at h
  rw [sub_eq_iff_eq_add.mp h, add_smul]

private theorem principal_dagger_ad (R : RealReductiveGroup 𝔸 G) (X Y : 𝔸) :
    R.dagger (adOp X Y) = adOp (R.dagger Y) (R.dagger X) := by
  change R.dagger.linear (X * Y - Y * X) = _
  rw [map_sub]
  change R.dagger (X * Y) - R.dagger (Y * X) = _
  rw [Langlands.Shimura.AlgebraInvolution.apply_mul,
    Langlands.Shimura.AlgebraInvolution.apply_mul, adOp_apply]

private theorem principal_dagger_grade {D : P.splitPart} {X : 𝔸} {s : ℝ}
    (hx : adOp (D : 𝔸) X = s • X) : adOp (D : 𝔸) (R.dagger X) = (-s) • R.dagger X := by
  have h := principal_dagger_ad R (D : 𝔸) X
  rw [hx, P.dagger_eq _ D.property] at h
  change R.dagger.linear (s • X) = _ at h
  rw [map_smul] at h
  rw [neg_smul, adOp_apply, ← neg_sub]
  exact congrArg Neg.neg h.symm

private theorem principal_higher {D : P.splitPart}
    (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    (f : Dual ℝ 𝔸) (hb : ∀ X Y : 𝔸, X ∈ R.lieAlgebra → Y ∈ R.lieAlgebra → X ∈ P.nilradical → Y ∈ P.nilradical →
      f (adOp X Y) = 0)
    {S : 𝔸} (hs : S ∈ R.lieAlgebra) (he : adOp (D : 𝔸) S = (-1 : ℝ) • S)
    (hi : ∀ t : ℝ, 0 < t → ∀ X : 𝔸, adOp (D : 𝔸) X = t • X → adOp S X = 0 → X = 0)
    {t : ℝ} (ht : 1 < t) {X : 𝔸} (hx : X ∈ R.lieAlgebra) (hX : adOp (D : 𝔸) X = t • X) :
    f X = 0 := by
  let V := R.lieAlgebra.toSubmodule ⊓ (adOp (D : 𝔸)).eigenspace t
  obtain ⟨Z, hz, hrep⟩ := principal_represent R V f
  have hZ := Module.End.mem_eigenspace_iff.mp hz.2
  let W := adOp S Z
  have hw : W ∈ R.lieAlgebra := R.lieAlgebra.lie_mem hs hz.1
  have hW : adOp (D : 𝔸) W = (-1 + t) • W := principal_ad_grade he hZ
  have hr := R.dagger_mem_lieAlgebra hs
  have hR := P.principal_dagger_grade he
  rw [neg_neg] at hR
  have hm : adOp (R.dagger S) W ∈ V := by
    refine ⟨R.lieAlgebra.lie_mem hr hw, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [principal_ad_grade hR hW, show (1 : ℝ) + (-1 + t) = t by ring]
  have hzW := hb (R.dagger S) W hr hw (P.principal_mem_nil hd one_pos hr hR)
    (P.principal_mem_nil hd (by linarith : 0 < -1 + t) hw hW)
  rw [hrep _ hm, adOp_apply, ← traceForm_commutator_left,
    ← adOp_apply, ← principal_dagger_ad] at hzW
  have hw0 : W = 0 := by
    by_contra hn
    exact (traceForm_dagger_self_pos (R := R) hn).ne' hzW
  have hz0 := hi t (by linarith) Z hZ hw0
  rw [hrep X ⟨hx, Module.End.mem_eigenspace_iff.mpr hX⟩, hz0, map_zero, traceForm_zero_left]

/-- The pairing for a specified grading element of simple-root height one. -/
theorem principalBracketPairing : PrincipalBracketPairing.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hp f hf hb d hD
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := R.lieAlgebra.toSubmodule) f
  have he (X : R.lieAlgebra) : F (X : 𝔸) = f X := LinearMap.congr_fun hF X
  let D := d.val
  have hf' (i : P.simpleRestrictedRoots) : ∃ X ∈ P.rootSpace i.val, F X ≠ 0 := by
    obtain ⟨X, hx, hn⟩ := hf i
    exact ⟨X, hx, by rw [he]; exact hn⟩
  obtain ⟨S, hs, hS, hi, hrep⟩ := P.principal_witness hp d.property hD F hf'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk X hx
    exact P.principal_mem_nil hD (by exact_mod_cast hk : 0 < (k : ℝ)) X.property
      (congrArg Subtype.val hx)
  · intro k hk X hx
    rw [← he]
    refine P.principal_higher hD F ?_ hs hS hi (by exact_mod_cast hk : 1 < (k : ℝ)) X.property
      (congrArg Subtype.val hx)
    intro Y Z hy hz hY hZ
    exact (he ⁅⟨Y, hy⟩, ⟨Z, hz⟩⁆).trans (hb _ _ hY hZ)
  · intro k hk X hx hn
    have hX : adOp (D : 𝔸) X = (k : ℝ) • (X : 𝔸) := congrArg Subtype.val hx
    let W := adOp S X
    have hw : W ∈ R.lieAlgebra := R.lieAlgebra.lie_mem hs X.property
    have hw0 : W ≠ 0 := fun h => hn (Subtype.ext (hi k (by exact_mod_cast hk) _ hX h))
    let Y : R.lieAlgebra := ⟨R.dagger W, R.dagger_mem_lieAlgebra hw⟩
    have hY : adOp (D : 𝔸) Y = (1 - (k : ℝ)) • (Y : 𝔸) := by
      have h := P.principal_dagger_grade (principal_ad_grade hS hX)
      rw [show -(-1 + (k : ℝ)) = 1 - (k : ℝ) by ring] at h
      exact h
    refine ⟨Y, Subtype.ext ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_one]
      exact hY
    · have hxy : adOp (D : 𝔸) (adOp (X : 𝔸) Y) = (1 : ℝ) • adOp (X : 𝔸) Y := by
        rw [principal_ad_grade hX hY, show (k : ℝ) + (1 - k) = 1 by ring]
      rw [← he, hrep _ ⁅X,Y⁆.property hxy]
      change traceForm S ((X : 𝔸) * Y - Y * X) ≠ 0
      rw [← traceForm_commutator_left, traceForm_comm]
      exact (traceForm_dagger_self_pos (R := R) hw0).ne'

end Langlands.RealReductive.ParabolicPair
