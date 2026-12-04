import Langlands.Covering.KazhdanPatterson.BruhatPowerRootMoves
import Langlands.Covering.KazhdanPatterson.TrivialDefectTorus
import Langlands.Covering.KazhdanPatterson.RankOneSubgroupSplitting

/-! # Splitting a special-linear cover with trivial coroot defects -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {A : Type u} [CommGroup A] {r n : ℕ}
  (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

local notation "p" => projection σ
local notation "hp" => projection_surjective σ
local notation "hc" => CentralTwoCocycle.ker_projection_le_center σ
local notation "hk" => CentralTwoCocycle.ker_projection_pow σ n hA
local notation "M" => powerMonomialLiftData n hp hn
local notation "S" => SpecialLinearGroup (Fin (r + 1)) F
local notation "W" => MonomialLiftData.weylLift M
local notation "X" => transvectionPowerLift n hp

variable (hdefect : ∀ {i j : Fin (r + 1)} (hij : i ≠ j) (x y : Fˣ),
  (rootCorootPowerDefect n (projection_surjective σ) hn
    (CentralTwoCocycle.ker_projection_le_center σ) (CentralTwoCocycle.ker_projection_pow σ n hA)
    hij x y).val = 1)

local notation "T" => splitTorusOfTrivialDefects σ hn hA hdefect

include hdefect in
private def splitBruhatLiftData : BruhatLiftData p := by
  let t (m : {x : S // IsSpecialLinearMonomial x}) : σ.Extension :=
    let b := slMonomialWeylEquiv.symm m
    T b.1 * W b.2
  apply BruhatLiftData.ofSurjectiveCentralKernel hp n hn hc hk t
  · intro m
    let b := slMonomialWeylEquiv.symm m
    change p (T b.1 * W b.2) = m.val
    rw [map_mul, projection_splitTorusOfTrivialDefects, MonomialLiftData.weylLift_projects]
    exact (slMonomialWeylEquiv_apply_val b.1 b.2).symm.trans
      (congrArg Subtype.val (slMonomialWeylEquiv.apply_symm_apply m))
  · have h : slMonomialWeylEquiv (1, 1) = ⟨(1 : S), isSpecialLinearMonomial_one⟩ := by
      apply Subtype.ext
      rw [slMonomialWeylEquiv_apply_val]
      simp
    change t (⟨1, isSpecialLinearMonomial_one⟩ : {x : S // IsSpecialLinearMonomial x}) = 1
    rw [← h]
    change T (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (1, 1))).1 *
      W (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (1, 1))).2 = 1
    rw [Equiv.symm_apply_apply]
    simp

local notation "L" => splitBruhatLiftData σ hn hA hdefect
local notation "U" => BruhatLiftData.unipotent L
local notation "B" => BruhatLiftData.sectionMap L
local notation "N" => MonomialLiftData.simpleWeyl M
local notation "inversions" => GeneralLinear.permutationInversionCount (r + 1)

private theorem splitBruhatLiftData_factors (u v : slUpperUnipotent (r + 1) F)
    (t : slDiagonalTorus r F) (w : Equiv.Perm (Fin (r + 1))) :
    B (u.val * t.val * weylMatrix w * v.val) = U u * T t * W w * U v := by
  let a : BruhatFactors (u.val * t.val * weylMatrix w * v.val) :=
    ⟨u, slMonomialWeylEquiv (t, w), v, by rw [slMonomialWeylEquiv_apply_val, mul_assoc u.val]⟩
  rw [(L).sectionMap_eq a]
  change U u * (T (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (t, w))).1 *
    W (slMonomialWeylEquiv.symm (slMonomialWeylEquiv (t, w))).2) * U v = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (· * U v) (mul_assoc (U u) (T t) (W w)).symm

private theorem splitBruhatLiftData_exists_factors (g : S) :
    ∃ (u v : slUpperUnipotent (r + 1) F) (t : slDiagonalTorus r F)
      (w : Equiv.Perm (Fin (r + 1))), B g = U u * T t * W w * U v := by
  obtain ⟨⟨t, w⟩, hw⟩ := slMonomialWeylEquiv.surjective (bruhatFactors g).middle
  have h : g = (bruhatFactors g).left.val * t.val * weylMatrix w * (bruhatFactors g).right.val := by
    calc
      g = (bruhatFactors g).left.val * (bruhatFactors g).middle.val *
          (bruhatFactors g).right.val := (bruhatFactors g).factorization
      _ = _ := by
        rw [← hw, slMonomialWeylEquiv_apply_val]
        simp only [mul_assoc]
  exact ⟨(bruhatFactors g).left, (bruhatFactors g).right, t, w,
    (congrArg (B) h).trans (splitBruhatLiftData_factors σ hn hA hdefect _ _ _ _)⟩

private theorem move_unipotent_right (u : slUpperUnipotent (r + 1) F) (t : slDiagonalTorus r F) :
    ∃ v, U u * T t = T t * U v := by
  let v : slUpperUnipotent (r + 1) F := ⟨_, diagonal_inv_conj_mem_slUpperUnipotent t u⟩
  refine ⟨v, unipotentLift_mul_eq_mul n hn hc hk U (L).unipotent_projects u v (T t) ?_⟩
  rw [projection_splitTorusOfTrivialDefects]
  change u.val * t.val = t.val * (t.val⁻¹ * u.val * t.val)
  group

private theorem move_unipotent_left (t : slDiagonalTorus r F) (u : slUpperUnipotent (r + 1) F) :
    ∃ v, T t * U u = U v * T t := by
  obtain ⟨v, h⟩ := move_unipotent_right σ hn hA hdefect u t⁻¹
  rw [map_inv] at h
  exact ⟨v, by calc
    _ = T t * (U u * (T t)⁻¹) * T t := by group
    _ = _ := by rw [h]; group⟩

private theorem move_torus_left (hr : 2 ≤ r) (w : Equiv.Perm (Fin (r + 1))) (t : slDiagonalTorus r F) :
    ∃ b, W w * T t = T b * W w := by
  obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) w
  have h : toGL (p (W w)) = GeneralLinear.monomialRepresentative w d := by
    rw [MonomialLiftData.weylLift_projects, hd]
  obtain ⟨b, hb⟩ := monomial_conj_mem_splitTorus σ hn hA hdefect hr (W w) w d h t
  exact ⟨b, mul_inv_eq_iff_eq_mul.mp hb.symm⟩

private theorem move_upper_root_left (w : Equiv.Perm (Fin (r + 1))) {i j : Fin (r + 1)}
    (hij : i ≠ j) (h : w i < w j) (a : F) :
    ∃ u : slUpperUnipotent (r + 1) F, W w * X hij a = U u * W w := by
  obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) w
  have hw : toGL (p (W w)) = GeneralLinear.monomialRepresentative w d := by
    rw [MonomialLiftData.weylLift_projects, hd]
  let b := ((d i / d j : Fˣ) : F) * a
  refine ⟨upperSLTransvection h b, mul_inv_eq_iff_eq_mul.mp ?_⟩
  rw [BruhatLiftData.unipotent_upperSLTransvection n hp hn hc hk]
  exact conj_transvectionPowerLift n hp hc hk (W w) hij h.ne ((d i / d j : Fˣ) : F)
    (monomial_conj_transvection (p (W w)) w d hw hij) a

private theorem move_root_coroot_left (hr : 2 ≤ r) (w : Equiv.Perm (Fin (r + 1)))
    {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    ∃ t, W w * rootCorootPowerLift n hp hij a = T t * W w := by
  obtain ⟨t, ht⟩ := rootCorootPowerLift_mem_splitTorus σ hn hA hdefect hr hij a
  rw [← ht]
  exact move_torus_left σ hn hA hdefect hr w t

private theorem weyl_mul_simple (hr : 2 ≤ r) (w : Equiv.Perm (Fin (r + 1))) (i : Fin r) :
    ∃ t, W w * N i = T t * W (w * simpleSwap i) := by
  have braid := powerSimpleWeyl_satisfiesBraidRelations n hp hn hc hk
  have hn' : W (simpleSwap i) = N i := (M).weylLift_simpleSwap braid i
  have hlen : inversions (simpleSwap i) = 1 := by
    rw [← typeAWeylCoxeterSystem_length, ← typeAWeylCoxeterSystem_simple, CoxeterSystem.length_simple]
  have h := (typeAWeylCoxeterSystem r).length_mul_simple w i
  simp only [typeAWeylCoxeterSystem_simple, typeAWeylCoxeterSystem_length] at h
  rcases h with h | h
  · refine ⟨1, ?_⟩
    rw [map_one, one_mul, ← hn', (M).weylLift_mul_of_length_add braid _ _ (by rw [hlen]; exact h)]
  · have hws : (w * simpleSwap i) * simpleSwap i = w := by
      rw [mul_assoc, show simpleSwap i * simpleSwap i = 1 from Equiv.swap_mul_self _ _, mul_one]
    have heq : W w = W (w * simpleSwap i) * N i := by
      rw [← hn']
      exact (congrArg (W) hws.symm).trans
        ((M).weylLift_mul_of_length_add braid _ _ (by rw [hws, hlen, h]))
    have hsq : N i * N i = rootCorootPowerLift n hp (Fin.castSucc_lt_succ (i := i)).ne (-1) :=
      rootWeylPowerLift_negOne_sq n hp hn hc hk _
    rw [heq, mul_assoc, hsq]
    exact move_root_coroot_left σ hn hA hdefect hr _ _ _

include hdefect in
private abbrev splitBruhatRange : Set σ.Extension := Set.range (B)

local notation "R" => splitBruhatRange σ hn hA hdefect

private theorem bruhat_product_mem (u v : slUpperUnipotent (r + 1) F)
    (t : slDiagonalTorus r F) (w : Equiv.Perm (Fin (r + 1))) :
    U u * T t * W w * U v ∈ R :=
  ⟨_, splitBruhatLiftData_factors σ hn hA hdefect u v t w⟩

private theorem bruhatRange_mul_torus (hr : 2 ≤ r) (x : σ.Extension) (hx : x ∈ R)
    (t' : slDiagonalTorus r F) : x * T t' ∈ R := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨u, v, t, w, hg⟩ := splitBruhatLiftData_exists_factors σ hn hA hdefect g
  obtain ⟨v', hv⟩ := move_unipotent_right σ hn hA hdefect v t'
  obtain ⟨b, hb⟩ := move_torus_left σ hn hA hdefect hr w t'
  have heq : B g * T t' = U u * T (t * b) * W w * U v' := by
    calc
      _ = U u * T t * W w * (U v * T t') := by rw [hg, mul_assoc]
      _ = U u * T t * (W w * T t') * U v' := by rw [hv]; group
      _ = _ := by rw [hb, map_mul]; group
  rw [heq]
  exact bruhat_product_mem σ hn hA hdefect u v' (t * b) w

set_option maxHeartbeats 1500000 in
private theorem bruhatRange_mul_simple (hr : 2 ≤ r) (x : σ.Extension) (hx : x ∈ R) (i : Fin r) :
    x * N i ∈ R := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨u, v, t, w, hg⟩ := splitBruhatLiftData_exists_factors σ hn hA hdefect g
  obtain ⟨a, v₀, v₁, hv, hvs⟩ := slUpperUnipotent_adjacent_factor i v
  let h := Fin.castSucc_lt_succ (i := i)
  let s := N i
  have hU : U v₀ * s = s * U v₁ := by
    apply unipotentLift_mul_eq_mul n hn hc hk U (L).unipotent_projects
    rw [show p s = simpleWeylMatrix i from (M).simpleWeyl_projects i]
    exact hvs
  have hv' : U v * s = X h.ne a * s * U v₁ := by
    rw [hv, map_mul, BruhatLiftData.unipotent_upperSLTransvection n hp hn hc hk, mul_assoc, hU]
    exact (mul_assoc _ _ _).symm
  have step : B g * s = U u * T t * (W w * X h.ne a * s) * U v₁ := by
    rw [hg, mul_assoc, hv']
    group
  change B g * s ∈ R
  rw [step]
  obtain ⟨t₁, ht₁⟩ := weyl_mul_simple σ hn hA hdefect hr w i
  have hs : W w * s = T t₁ * W (w * simpleSwap i) := ht₁
  by_cases ha : a = 0
  · have hzero : X h.ne 0 = 1 := (transvectionPowerHom n hp hc hk hn h.ne).map_one
    rw [ha, hzero, mul_one, hs]
    have hmem := bruhat_product_mem σ hn hA hdefect u v₁ (t * t₁) (w * simpleSwap i)
    simpa only [map_mul, mul_assoc] using hmem
  have hd : w i.castSucc ≠ w i.succ := w.injective.ne h.ne
  rcases lt_or_gt_of_ne hd with hpos | hneg
  · obtain ⟨v₂, hv₂⟩ := move_upper_root_left σ hn hA hdefect w h.ne hpos a
    obtain ⟨v₃, hv₃⟩ := move_unipotent_left σ hn hA hdefect t v₂
    have heq : U u * T t * (W w * X h.ne a * s) * U v₁ =
        U (u * v₃) * T (t * t₁) * W (w * simpleSwap i) * U v₁ := by
      calc
        _ = U u * (T t * U v₂) * (W w * s) * U v₁ := by rw [hv₂]; group
        _ = _ := by rw [hv₃, hs, map_mul, map_mul]; group
    rw [heq]
    exact bruhat_product_mem σ hn hA hdefect (u * v₃) v₁ (t * t₁) (w * simpleSwap i)
  · let b := Units.mk0 a ha
    let c := rootCorootPowerLift n hp h.ne b
    let z := -((b⁻¹ : Fˣ) : F)
    have hb : X h.ne a * s = X h.ne.symm ((b⁻¹ : Fˣ) : F) * c * X h.ne z :=
      transvectionPowerLift_mul_rootWeyl_negOne n hp hn hc hk h.ne b
    obtain ⟨v₂, hv₂⟩ := move_upper_root_left σ hn hA hdefect w h.ne.symm hneg ((b⁻¹ : Fˣ) : F)
    obtain ⟨v₃, hv₃⟩ := move_unipotent_left σ hn hA hdefect t v₂
    obtain ⟨t₂, ht₂⟩ := move_root_coroot_left σ hn hA hdefect hr w h.ne b
    let v₄ := upperSLTransvection h z
    have hv₄ : U v₄ = X h.ne z := BruhatLiftData.unipotent_upperSLTransvection n hp hn hc hk (L) h z
    have heq : U u * T t * (W w * X h.ne a * s) * U v₁ =
        U (u * v₃) * T (t * t₂) * W w * U (v₄ * v₁) := by
      calc
        _ = U u * T t * (W w * (X h.ne a * s)) * U v₁ := by group
        _ = U u * (T t * U v₂) * (W w * c) * (U v₄ * U v₁) := by
          rw [hb, ← hv₄, ← mul_assoc (W w), ← mul_assoc (W w), hv₂]; group
        _ = _ := by rw [hv₃, show W w * c = _ from ht₂, map_mul, map_mul, map_mul]; group
    rw [heq]
    exact bruhat_product_mem σ hn hA hdefect (u * v₃) (v₄ * v₁) (t * t₂) w

include hdefect in
private def bruhatRightStabilizer : Submonoid σ.Extension where
  carrier := {x | ∀ y ∈ R, y * x ∈ R}
  one_mem' := fun y hy => by simpa only [mul_one] using hy
  mul_mem' := by
    intro a b ha hb y hy
    change y * (a * b) ∈ R
    rw [← mul_assoc]
    exact hb (y * a) (ha y hy)

local notation "P" => bruhatRightStabilizer σ hn hA hdefect

private theorem section_mem_bruhatRightStabilizer (hr : 2 ≤ r) (g : S) : B g ∈ P := by
  have hU (v : slUpperUnipotent (r + 1) F) : U v ∈ P := by
    intro x hx
    obtain ⟨g, rfl⟩ := hx
    exact ⟨g * v.val, (L).sectionMap_mul_unipotent_right g v⟩
  have hT (t : slDiagonalTorus r F) : T t ∈ P := fun x hx =>
    bruhatRange_mul_torus σ hn hA hdefect hr x hx t
  have hN (i : Fin r) : N i ∈ P := fun x hx => bruhatRange_mul_simple σ hn hA hdefect hr x hx i
  have hW (w : Equiv.Perm (Fin (r + 1))) : W w ∈ P := by
    change ((weylReducedWord w).map (N)).prod ∈ P
    apply (P).list_prod_mem
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hN i
  obtain ⟨u, v, t, w, h⟩ := splitBruhatLiftData_exists_factors σ hn hA hdefect g
  rw [h]
  exact (P).mul_mem ((P).mul_mem ((P).mul_mem (hU u) (hT t)) (hW w)) (hU v)

include hdefect in
/-- The diagonal and Bruhat lifts form a section homomorphism in rank at least two. -/
def splitBruhatOfTrivialDefects (hr : 2 ≤ r) : S →* σ.Extension where
  toFun := B
  map_one' := (B).normalized
  map_mul' x y := by
    have hmem := section_mem_bruhatRightStabilizer σ hn hA hdefect hr y (B x) ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := hmem
    have h : g = x * y := by
      have he := congrArg p hg
      rw [(B).right_inv, map_mul, (B).right_inv, (B).right_inv] at he
      exact he
    exact h ▸ hg

@[simp]
theorem projection_splitBruhatOfTrivialDefects (hr : 2 ≤ r) (g : S) :
    p (splitBruhatOfTrivialDefects σ hn hA hdefect hr g) = g := (B).right_inv g

include hdefect in
/-- A finite-exponent special-linear central cover with trivial coroot defects splits. -/
theorem exists_splitSLOfTrivialDefects (hr : 0 < r) :
    ∃ s : S →* σ.Extension, ∀ g, p (s g) = g := by
  by_cases h : r = 1
  · subst r
    let f : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
    let s := rankOneCoordinateLift f σ n hn hA (fun α a b => hdefect (f.injective.ne α.property) a b)
    refine ⟨s, fun g => (projection_rankOneCoordinateLift f σ n hn hA _ g).trans ?_⟩
    apply Subtype.ext
    ext i j
    exact coordinateMatrixEmbedding_apply_inside f g.val i j
  · have hr' : 2 ≤ r := by omega
    exact ⟨splitBruhatOfTrivialDefects σ hn hA hdefect hr', projection_splitBruhatOfTrivialDefects σ hn hA hdefect hr'⟩

end Langlands.KazhdanPatterson
