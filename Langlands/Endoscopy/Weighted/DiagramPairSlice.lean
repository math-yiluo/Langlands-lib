import Langlands.Endoscopy.Weighted.DiagramPairAction

/-! # Kernel and diagonal conditions for the two exceptional tests -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs.InDatum
open Nonstandard DiagramRootSymmetry WeylCup Principal Adjacent
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum D.I X Y}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  (w : a.AdjacentChamber h i) {p : C.WallPairs i.val} (d : p.InDatum Q)
  {M N : Type*} [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {K : Type} [CommGroup K] {U : AbsoluteTorus Q Z K} (q : U.Cover)
  {δ : Λ →* MulAut K} (c : a.orientation.signs.Coordinates δ Z)
  {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g)
  (hf : ∀ x, f x = x - ∑ j ∈ C.highestLifts i.val, (Q.coroot' j x) • Q.root j)
  (hg : ∀ y, g y = y - ∑ j ∈ C.highestLifts i.val, (Q.root' j y) • Q.coroot j)
  (hτ : U.τ = T.θ.indexEquiv ∨ U.τ = T.θ.indexEquiv.symm)

omit [Fintype D.I] in
include hb hτ in
theorem same_value (u : M) (hu : Z.d u = 1) {j k : D.I}
    (e : diagramRestriction C j = diagramRestriction C k) : U.root j (q.π u) = U.root k (q.π u) := by
  have h₁ (l) : U.root l (q.π u) = U.root (U.τ l) (q.π u) :=
    div_eq_one.mp (by rw [← q.diff,hu,map_one])
  have h₂ (l) : U.root l (q.π u) = U.root (T.θ.indexEquiv l) (q.π u) := by
    rcases hτ with hτ|hτ
    · rw [← hτ]; exact h₁ l
    · simpa only [hτ,Equiv.symm_apply_apply] using (h₁ (T.θ.indexEquiv l)).symm
  obtain ⟨n,rfl⟩ := ((C.sameCycle_iff hb).mpr e).exists_nat_pow_eq
  clear e
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,← h₂,ih]

include hb hτ in
theorem folded (j : a.Pos) (t : K) :
    (d.sc q).α ((c.reorient w.signs).coroot j t) = (d.sc q).β ((c.reorient w.signs).coroot j t) := by
  funext k
  exact same_value hb q hτ _ ((c.reorient w.signs).killed j t)
    ((p.restrict k false).trans (p.restrict k true).symm)

include hb hτ in
theorem diff_kernel (u : M) (hu : u ∈ (d.sc q).kernel) : Z.d u ∈ (d.ad q).kernel := by
  have hu' := (d.kernel_iff hb q (q.π u)).mp hu
  refine (d.kernel_iff hb q _).mpr fun k hk => ?_
  have hk' : U.τ k ∈ C.lifts i.val := C.mem_lifts.mpr
    ((C.twist_restrict _ hτ k).trans (C.mem_lifts.mp hk))
  rw [q.diff,hu' _ hk,hu' _ hk',div_one]

/-- Root transport on the absolute torus in the pullback convention. -/
def Pulls (a : DiagramRootSymmetry C Λ) (U : AbsoluteTorus Q Z K) (δ : Λ →* MulAut K) : Prop :=
  ∀ b k, ∃ l, diagramRestriction C l = (diagramRestriction C k).comp (a.act b) ∧
    ∀ v, U.root k (Z.act₁ b v) = δ b (U.root l v)

variable (ht : Pulls a U δ)

include hb w ha hf ht in
theorem stable (b : Λ) (hcomm : b * h = h * b) (v : N) (hv : v ∈ (d.ad q).kernel) :
    Z.act₁ b v ∈ (d.ad q).kernel := by
  have hv' := (d.kernel_iff hb q v).mp hv
  have he : a.orientation.signs.back b i = i :=
    (a.orientation.signs.reorient w.signs).back_central h i w.single w.back hcomm
  have hr := a.back b i
  rw [he] at hr
  refine (d.kernel_iff hb q _).mpr fun k hk => ?_
  obtain ⟨l,hl,hv₀⟩ := ht b k
  rw [C.mem_lifts.mp hk] at hl
  rw [hv₀]
  suffices e : U.root l v = 1 by rw [e,map_one]
  split at hr
  · obtain ⟨m,hm,hv₁⟩ := ht h l
    have hml : m ∈ C.lifts i.val := by
      apply C.mem_lifts.mpr
      rw [hm,hl,show i.val.val.comp (a.act b) = -i.val.val from neg_eq_iff_eq_neg.mp hr.symm]
      ext y
      simp only [LinearMap.comp_apply,LinearMap.neg_apply,w.reverse,neg_neg]
    have h₁ := hv₁ v
    rw [d.fixed_ad q ha hf v hv,hv' _ hml,map_one] at h₁
    exact h₁
  · exact hv' l (C.mem_lifts.mpr (hl.trans hr.symm))

variable (hs : ∀ t, δ h t = t)

include hb hs ha hf hg ht hτ in
theorem slice (hc : ∃ z : K →* K, ∀ v, c.root i v = z (∏ j ∈ C.lifts i.val, U.root j v)) :
    SliceAction (d.sc q) (d.ad q) (c.reorient w.signs) h i := by
  refine ⟨w.single,w.back,hs,d.fixed_sc q ha hg,d.fixed_ad q ha hf,?_,
    d.stable hb w q ha hf ht,d.diff_kernel hb q hτ⟩
  intro v hv
  obtain ⟨z,hz⟩ := hc
  have hp := (d.kernel_iff hb q v).mp hv
  simp only [RootSigns.Coordinates.reorient,w.unchanged,Bool.false_eq_true,ite_false,hz,
    Finset.prod_eq_one hp,map_one]

include hb hs ha hf hg ht hτ in
theorem slice_of_norm (z : K →* K)
    (hc : ∀ v, c.root i v = z (U.ad v (Multiplicative.ofAdd
      (∑ j ∈ C.lifts i.val, Q.rootSpanMem ℤ j)))) :
    SliceAction (d.sc q) (d.ad q) (c.reorient w.signs) h i := by
  refine d.slice hb w q c ha hf hg hτ ht hs ⟨z,fun v => ?_⟩
  rw [hc,ofAdd_sum,map_prod]
  rfl

variable (he : ∀ j b, g (Q.coroot (p.leg j b)) = -Q.coroot (p.leg j (!b)))

include hs ha he in
theorem corner (l : K →* (C.highestLifts i.val → K))
    (hl : ∀ t, c.coroot i t = U.coroots (C.highestLifts i.val) (l t)) :
    CornerAction (d.sc q) (c.reorient w.signs) h i l := by
  refine ⟨w.single,w.back,hs,reflect_member ha he false,reflect_member ha he true,?_⟩
  intro t
  simp only [RootSigns.Coordinates.reorient,w.unchanged,Bool.false_eq_true,ite_false,d.highest q,hl]

end Langlands.Endoscopy.Weighted.DiagramAmbient.WallPairs.InDatum
