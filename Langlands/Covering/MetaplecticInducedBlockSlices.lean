import Langlands.Covering.MetaplecticInducedSliceDifferential
import Langlands.Global.AdelicBlockCompactEmbedding
import Langlands.Covering.CoveredBlockProductProof

/-! # Archimedean block slices of induced functions on the Levi cover -/

noncomputable section

open Filter Topology Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic (blockShapeSingleEmbedding)

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

private theorem list_prod_ite_single {I G : Type*} [DecidableEq I] [Monoid G]
    (j : I) (x : G) (l : List I) (hl : l.Nodup) :
    (l.map fun i => if i = j then x else 1).prod = if j ∈ l then x else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hil, hnodup⟩ := List.nodup_cons.mp hl
    by_cases hij : i = j
    · subst i
      simp [ih hnodup, hil]
    · simp [ih hnodup, hij, Ne.symm hij]

/-- An ordered product supported at a single index is its value at that index. -/
theorem ordered_prod_ite_single {d : ℕ} {G : Type*} [Monoid G] (j : Fin d) (x : G) :
    (List.ofFn fun i : Fin d => if i = j then x else 1).prod = x := by
  rw [List.ofFn_eq_map, list_prod_ite_single j x _ (List.nodup_finRange _)]
  simp

omit [TopologicalSpace E] in
/-- The projection of the product of lifts of the blocks is the block diagonal matrix
of their projected coordinates. -/
theorem projection_coveredBlockProduct
    (h : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) :
    p ((coveredBlockProduct p B n s hs h : coveredLevi p B) : E) =
      B.leviEmbedding (Adeles K) (fun i => coveredBlockProjection p B i (h i).val) := by
  rw [← leviEmbedding_coveredLeviCoordinates, coe_coveredBlockProduct, map_list_prod,
    List.map_ofFn]
  apply congrArg (B.leviEmbedding (Adeles K))
  change (List.ofFn fun i => coveredLeviCoordinates p B ((h i).val : coveredLevi p B)).prod = _
  simp only [coveredLeviCoordinates_coveredBlock, ordered_prod_mulSingle]

private theorem exists_blockSliceLift (hp : IsLocalHomeomorph p) (hn : 0 < n) (i : Fin B.length) :
    ∃ q : InfiniteAdelicGL K (B.size i) → coveredBlockRationalPowerSubgroup p B n s hs i,
      Tendsto (fun x => (q x).val) (𝓝 1) (𝓝 (1 : coveredBlock p B i)) ∧
      ∀ᶠ x in 𝓝 1, coveredBlockProjection p B i (q x).val = AdelicGL.ofInfinite K (B.size i) x := by
  classical
  let d := B.size i
  let j := (blockShapeSingleEmbedding B (Adeles K) i).comp (AdelicGL.ofInfinite K d).toMonoidHom
  have hj : Continuous j :=
    (continuous_blockShapeSingleEmbedding (K := K) B i).comp (AdelicGL.ofInfinite K d).continuous
  obtain ⟨c, h1, hcp⟩ := hp 1
  have htarget : (1 : AdelicGL K r) ∈ c.target := by
    simpa only [← hcp, map_one] using c.map_source h1
  have hjt : Tendsto j (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using (hj.continuousAt (x := 1)).tendsto
  let lift (x : InfiniteAdelicGL K d) := c.symm (j x)
  have hlift : Tendsto lift (𝓝 1) (𝓝 1) := by
    have hc1 : c.symm 1 = 1 := by simpa only [← hcp, map_one] using c.left_inv h1
    change Tendsto (c.symm ∘ j) (𝓝 1) (𝓝 (1 : E))
    rw [← hc1]
    exact (c.continuousAt_symm htarget).tendsto.comp hjt
  have hproj : ∀ᶠ x in 𝓝 1, p (lift x) = j x := by
    filter_upwards [hjt.eventually (c.open_target.mem_nhds htarget)] with x hx
    exact (congrFun hcp _).trans (c.right_inv hx)
  have hdet : ∀ᶠ x : InfiniteAdelicGL K d in 𝓝 1,
      Matrix.GeneralLinearGroup.det (AdelicGL.ofInfinite K d x) ∈
        (powMonoidHom (α := Ideles K) n).range := by
    let det := Matrix.GeneralLinearGroup.det (n := Fin d) (R := InfiniteAdeles K)
    have hd : Tendsto det (𝓝 1) (𝓝 1) := by
      simpa only [map_one] using (Matrix.GeneralLinearGroup.continuous_det.continuousAt
        (x := (1 : InfiniteAdelicGL K d))).tendsto
    have hone : (1 : (InfiniteAdeles K)ˣ) ∈ (powMonoidHom (α := (InfiniteAdeles K)ˣ) n).range :=
      Subgroup.one_mem _
    filter_upwards [hd.eventually ((isOpen_infiniteIdelePowers (K := K) n hn).mem_nhds hone)]
      with x hx
    obtain ⟨z, hz⟩ := hx
    change z ^ n = det x at hz
    change Matrix.GeneralLinearGroup.det (AdelicGL.pair K d x 1) ∈ _
    rw [determinant_adelicPair, map_one]
    refine ⟨(ideleProductEquiv K).symm (z, 1), ?_⟩
    rw [powMonoidHom_apply, ← map_pow]
    exact congrArg (ideleProductEquiv K).symm (Prod.ext hz (one_pow n))
  let P (x : InfiniteAdelicGL K d) :=
    ∃ b : coveredBlockRationalPowerSubgroup p B n s hs i,
      (((b.val : coveredLevi p B) : E) = lift x) ∧
      coveredBlockProjection p B i b.val = AdelicGL.ofInfinite K d x
  have hP : ∀ᶠ x in 𝓝 1, P x := by
    filter_upwards [hproj, hdet] with x hx hd
    let m : coveredLevi p B := ⟨lift x, by
      rw [mem_coveredLevi_iff, hx]
      exact ⟨Pi.mulSingle i (AdelicGL.ofInfinite K d x), rfl⟩⟩
    let b : coveredBlock p B i :=
      ⟨m, (mem_coveredBlock_iff m).mpr ⟨AdelicGL.ofInfinite K d x, hx.symm⟩⟩
    have hb : coveredBlockProjection p B i b = AdelicGL.ofInfinite K d x := by
      apply blockShapeSingleEmbedding_injective B (Adeles K) i
      exact (blockShapeSingleEmbedding_coveredBlockProjection b).trans hx
    have hbp : b ∈ coveredBlockPowerSubgroup p B n i := by
      simpa only [coveredBlockPowerSubgroup, Subgroup.mem_comap, MonoidHom.comp_apply, hb] using hd
    have hle : coveredBlockPowerSubgroup p B n i ≤ coveredBlockRationalPowerSubgroup p B n s hs i :=
      le_sup_right
    exact ⟨⟨b, hle hbp⟩, rfl, hb⟩
  let q (x : InfiniteAdelicGL K d) := if h : P x then h.choose else 1
  have hq : ∀ᶠ x in 𝓝 1,
      (((q x).val : coveredLevi p B) : E) = lift x ∧
      coveredBlockProjection p B i (q x).val = AdelicGL.ofInfinite K d x := by
    filter_upwards [hP] with x hx
    simpa only [q, dite_eq_left hx] using hx.choose_spec
  refine ⟨q, ?_, hq.mono fun _ hx => hx.2⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  have hqEq : (fun x => (((q x).val : coveredLevi p B) : E)) =ᶠ[𝓝 1] lift :=
    hq.mono fun _ hx => hx.1
  exact (tendsto_congr' hqEq).mpr hlift

variable [IsTopologicalGroup E]

private theorem eventually_commute_of_purely_finite {X : Type*} {l : Filter X}
    (hp : IsLocalHomeomorph p) (u : coveredLevi p B)
    (hu : AdelicGL.infinite K r (p u) = 1) (v : X → coveredLevi p B)
    (hv : Tendsto v l (𝓝 1)) (y : X → InfiniteAdelicGL K r)
    (hy : ∀ᶠ x in l, p (v x) = AdelicGL.ofInfinite K r (y x)) :
    ∀ᶠ x in l, Commute u (v x) := by
  obtain ⟨c, h1, hcp⟩ := hp 1
  have hvE : Tendsto (fun x => (v x : E)) l (𝓝 1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hv
  have huE : Tendsto (fun x => (u : E) * (v x : E) * (u : E)⁻¹) l (𝓝 1) := by
    simpa only [mul_one, mul_inv_cancel] using (hvE.const_mul (u : E)).mul_const (u : E)⁻¹
  have hsource : c.source ∈ 𝓝 (1 : E) := c.open_source.mem_nhds h1
  filter_upwards [hvE.eventually hsource, huE.eventually hsource, hy] with x hvx hux hyx
  have hcomm : Commute (p u) (p (v x)) := by
    rw [hyx]
    apply (AdelicGL.split K r).injective
    simp only [map_mul]
    apply Prod.ext
    · change AdelicGL.infinite K r (p u) *
          AdelicGL.infinite K r (AdelicGL.pair K r (y x) 1) =
        AdelicGL.infinite K r (AdelicGL.pair K r (y x) 1) * AdelicGL.infinite K r (p u)
      simp only [hu, one_mul, mul_one]
    · change AdelicGL.finite K r (p u) *
          AdelicGL.finite K r (AdelicGL.pair K r (y x) 1) =
        AdelicGL.finite K r (AdelicGL.pair K r (y x) 1) * AdelicGL.finite K r (p u)
      simp only [AdelicGL.finite_pair, mul_one, one_mul]
  have heq : (u : E) * (v x : E) * (u : E)⁻¹ = (v x : E) := by
    apply c.injOn hux hvx
    rw [← hcp, map_mul, map_mul, map_inv, hcomm.eq, mul_inv_cancel_right]
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp heq)

variable {J : Type w} [Fintype J]

/-- At a purely finite right translate, the restricted germ of an induced function is the
finite sum of products of the block slice germs of the corresponding translated restriction. -/
theorem inducedLeviSlice_eventuallyEq
    (hp : IsLocalHomeomorph p) (hn : 0 < n) {φ : coveredLevi p B → ℂ}
    (hmul : ∀ h h' : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i,
      coveredBlockProduct p B n s hs (h * h') =
        coveredBlockProduct p B n s hs h * coveredBlockProduct p B n s hs h')
    (h : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i)
    (t k : coveredLevi p B) (htk : AdelicGL.infinite K r (p (t * k : coveredLevi p B)) = 1)
    (hk : ∀ x, φ (x * k) = φ x) {f : SmoothFunctions K r}
    (hf : IsArchimedeanSlice (coveredLeviProjection p B) φ
      ((coveredBlockProduct p B n s hs h).val * t * k) f.val)
    (a : J → ℂ) (g : J → ∀ i, coveredBlock p B i → ℂ)
    (hsep : ∀ h' : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i,
      φ ((coveredBlockProduct p B n s hs h').val * t) = ∑ j, a j * ∏ i, g j i (h' i).val)
    (fblock : J → ∀ i, SmoothFunctions K (B.size i))
    (hblock : ∀ j i, IsArchimedeanSlice (coveredBlockProjection p B i) (g j i) (h i).val
      (fblock j i).val) :
    (fun x => f.val (B.leviEmbedding (InfiniteAdeles K) x)) =ᶠ[𝓝 1]
      fun x => ∑ j, a j * ∏ i, (fblock j i).val (x i) := by
  classical
  let X := B.Levi (InfiniteAdeles K)
  choose q hq hproj using fun i => exists_blockSliceLift (s := s) (hs := hs) hp hn i
  have hcoord (i : Fin B.length) : Tendsto (fun x : X => x i) (𝓝 1) (𝓝 1) :=
    (continuous_apply i).continuousAt.tendsto
  let v (x : X) := (coveredBlockProduct p B n s hs (fun i => q i (x i))).val
  have hv : Tendsto v (𝓝 1) (𝓝 1) := by
    have hv' (i : Fin B.length) :
        Tendsto (fun x : X => ((q i (x i)).val : coveredLevi p B)) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((hq i).comp (hcoord i))
    simpa only [v, coe_coveredBlockProduct, List.map_ofFn, Function.comp_id, List.ofFn_const,
      List.prod_replicate, one_pow] using
        (tendsto_list_prod (a := fun _ => (1 : coveredLevi p B))
          (List.ofFn (id : Fin B.length → Fin B.length)) fun i _ => hv' i)
  have hpv : ∀ᶠ x : X in 𝓝 1, p (v x) =
      AdelicGL.ofInfinite K r (B.leviEmbedding (InfiniteAdeles K) x) := by
    have hall := eventually_all.mpr fun i => (hcoord i).eventually (hproj i)
    filter_upwards [hall] with x hx
    dsimp only [v]
    rw [projection_coveredBlockProduct]
    have hcoords : (fun i => coveredBlockProjection p B i (q i (x i)).val) =
        fun i => AdelicGL.ofInfinite K (B.size i) (x i) := funext hx
    rw [hcoords]
    exact AdelicBlockParabolic.leviEmbedding_infiniteOnly B K x
  have hcomm := eventually_commute_of_purely_finite hp (t * k) htk v hv
    (B.leviEmbedding (InfiniteAdeles K)) hpv
  have hblocks : ∀ᶠ x : X in 𝓝 1, ∀ j i,
      g j i ((h i).val * (q i (x i)).val) = (fblock j i).val (x i) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    filter_upwards [((hq i).comp (hcoord i)).eventually (hblock j i),
      (hcoord i).eventually (hproj i)] with x hbx hpx
    exact hbx (x i) hpx
  filter_upwards [hv.eventually hf, hpv, hcomm, hblocks] with x hfx hpx hcx hbx
  have hleft := hfx (B.leviEmbedding (InfiniteAdeles K) x) hpx
  have hmove :
      ((coveredBlockProduct p B n s hs h).val * t * k) * v x =
        (((coveredBlockProduct p B n s hs h).val * v x) * t) * k := by
    calc
      _ = (coveredBlockProduct p B n s hs h).val * ((t * k) * v x) := by
        simp only [mul_assoc]
      _ = (coveredBlockProduct p B n s hs h).val * (v x * (t * k)) :=
        congrArg ((coveredBlockProduct p B n s hs h).val * ·) hcx.eq
      _ = _ := by simp only [mul_assoc]
  rw [← hleft, hmove, hk]
  dsimp only [v]
  rw [← Subgroup.coe_mul, ← hmul, hsep]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (a j * ·) (Finset.prod_congr rfl fun i _ => hbx j i)

end Langlands.Covering.GenuineAutomorphic
