import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegral

/-!
# Kernel elements of the full Steinberg group in the `n`-fold cover

Let `St` be the full Steinberg group, `π : St → C(F)` the projection to the simply connected
cover (`proj`) and `λ : St → Cover hζ S` the map to the `n`-fold cover (`lift`, the
`steinbergLift` of `S` for the Hilbert symbol). This module records the elementary facts used to
compare words of `St` through the pair `(λ, π)`:

* `gen_add`, `gen_zero`, `gen_neg`: the root generators `x_α(t)` (`gen`) are additive in `t`;
* `lift_mem_range_inl`: if `π w = 1`, then `λ w` lies in the image of `μₙ(F)`; it is therefore
  central (`commute_lift`) and its `n`-th power is trivial (`lift_pow_eq_one`);
* `lift_conj_eq_of_proj`: **uniqueness of lifts.** If conjugation by `g ∈ St` carries
  `π(x_β(t))` to `π(x_γ(c t))` for every `t`, then it carries `λ(x_β(t))` to `λ(x_γ(c t))`. The
  defect `t ↦ λ(g x_β(t) g⁻¹ x_γ(c t)⁻¹)` is an additive map into the `n`-torsion of the centre,
  and every element of `F` is `n` times another because `n ≠ 0` in `F` (`natCast_ne_zero`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

namespace IntegralKernel

/-- The map `λ : St → Cover hζ S`. -/
abbrev lift : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo) →* Cover hζ S :=
  SplitK2CoverPushout.steinbergLift S (hilbertNormResidueSteinbergSymbol hζ)

variable (q M) in
/-- The projection `π : St → C(F)`. -/
abbrev proj : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo) →* rationalPoints C :=
  pinnedFullSteinbergProjection q.pinning M

/-- The root generator `x_α(t)` of the full Steinberg group. -/
abbrev gen (α : q.pinning.rootIndex) (t : F) :
    FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo) :=
  FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) α t

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem gen_add (α : q.pinning.rootIndex) (s t : F) :
    gen (CD := CD) α (s + t) = gen α s * gen α t :=
  ((FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations
    (F := F) (chevalleySteinbergData CD .atLeastTwo)).1.1 α s t).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem gen_zero (α : q.pinning.rootIndex) : gen (F := F) (CD := CD) α 0 = 1 := by
  have h := gen_add (F := F) (CD := CD) α 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem gen_neg (α : q.pinning.rootIndex) (t : F) :
    gen (CD := CD) α (-t) = (gen α t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gen_add, neg_add_cancel, gen_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hζ in
/-- `n` is nonzero in `F`: `F` contains a primitive `n`-th root of unity. -/
theorem natCast_ne_zero : (n : F) ≠ 0 := by
  obtain ⟨ζ, hζ'⟩ := hζ
  exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ').neZero'.out

/-- The map `λ` lies over `G(F)` through `π`. -/
theorem rightHom_lift (w : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)) :
    (extension hζ S).rightHom (lift hζ S w) =
      derivedMap (p.derivedCoverChoice d π h) (proj q M w) :=
  SplitK2CoverPushout.rightHom_steinbergLift S _ w

/-- An element of the kernel of `π` maps into the image of `μₙ(F)`. -/
theorem lift_mem_range_inl {w : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)}
    (hw : proj q M w = 1) : lift hζ S w ∈ (extension hζ S).inl.range := by
  rw [(extension hζ S).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, rightHom_lift, hw]
  exact map_one _

/-- An element of the kernel of `π` maps to a central element. -/
theorem commute_lift {w : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)}
    (hw : proj q M w = 1) (z : Cover hζ S) : Commute (lift hζ S w) z :=
  (Subgroup.mem_center_iff.mp (central hζ S (lift_mem_range_inl hζ S hw)) z).symm

/-- An element of the kernel of `π` maps to an element of exponent dividing `n`. -/
theorem lift_pow_eq_one {w : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)}
    (hw : proj q M w = 1) : lift hζ S w ^ n = 1 := by
  obtain ⟨ζ, hζ'⟩ := lift_mem_range_inl hζ S hw
  have hζn : ζ ^ n = 1 := Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity n (ζ : Fˣ)).mp ζ.2
  rw [← hζ', ← map_pow, hζn, map_one]

/-- **Uniqueness of lifts of conjugation formulas.** If conjugation by `g` carries
`π(x_β(t))` to `π(x_β'(c t))` for every `t`, then it carries `λ(x_β(t))` to `λ(x_β'(c t))`. -/
theorem lift_conj_eq_of_proj (g : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo))
    (β β' : q.pinning.rootIndex) (c : F)
    (hproj : ∀ t, proj q M (g * gen β t * g⁻¹) = proj q M (gen β' (c * t))) (t : F) :
    lift hζ S (g * gen β t * g⁻¹) = lift hζ S (gen β' (c * t)) := by
  obtain ⟨dw, hdw_def⟩ : ∃ dw : F → FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo),
      ∀ t, dw t = g * gen β t * g⁻¹ * (gen β' (c * t))⁻¹ := ⟨_, fun _ => rfl⟩
  have hdw : ∀ t, proj q M (dw t) = 1 := fun t => by
    rw [hdw_def, map_mul, map_inv, hproj t, mul_inv_cancel]
  have hsplit : ∀ t, lift hζ S (dw t) =
      lift hζ S (g * gen β t * g⁻¹) * (lift hζ S (gen β' (c * t)))⁻¹ := fun t => by
    rw [hdw_def, map_mul, map_inv]
  have hadd : ∀ s t, lift hζ S (dw (s + t)) = lift hζ S (dw s) * lift hζ S (dw t) := by
    intro s t
    have he : dw (s + t) = (g * gen β s * g⁻¹) * dw t * (gen β' (c * s))⁻¹ := by
      rw [hdw_def, hdw_def, mul_add, gen_add, gen_add]
      group
    rw [he, map_mul, map_mul, map_inv, hsplit s, mul_assoc, (commute_lift hζ S (hdw t) _).eq,
      mul_assoc]
    exact (mul_assoc _ _ _).symm
  have hnat : ∀ (m : ℕ) (s : F), lift hζ S (dw ((m : F) * s)) = lift hζ S (dw s) ^ m := by
    intro m s
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, pow_zero, hdw_def, gen_zero, mul_zero, gen_zero, inv_one,
        mul_one, mul_one, mul_inv_cancel, map_one]
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  have hnF := natCast_ne_zero hζ
  have ht : t = (n : F) * (t * (n : F)⁻¹) := by
    rw [mul_left_comm, mul_inv_cancel₀ hnF, mul_one]
  have hone : lift hζ S (dw t) = 1 := by
    rw [ht, hnat, lift_pow_eq_one hζ S (hdw _)]
  rw [hsplit, mul_inv_eq_one] at hone
  exact hone

end IntegralKernel

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
