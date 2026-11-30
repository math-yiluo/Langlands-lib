import Langlands.Representation.Induction.CompactCoinvariantBijectivityProof
import Langlands.Representation.Induction.OpenAdjunction
import Langlands.Representation.Jacquet.ExactProof
import Langlands.Representation.Jacquet.LocalizationExactnessStatement
import Langlands.Analysis.Local.SplitKernelQuotient
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.Topology.Nonarchimedean.Subgroup
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-!
# Vanishing of kernel coinvariants of compact induction over a split group

Let `r : G →* L` be split by `s`, with kernel `N`, and let `H` be a closed
subgroup with `s (r h) ∈ H` for `h ∈ H`. If the restriction of a smooth
representation `σ` of `H` to `H ∩ N` has zero coinvariants, then every compactly
induced function lies in the `N`-relation span of `c-Ind_H^G σ`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration (splitKernelCoordinate continuous_splitKernelCoordinate)

namespace Langlands.Induction

universe uG uL uV

section Cover

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [IsTopologicalGroup G] in
/-- The quotient projection pulls the projected support back to the support. -/
theorem quotientMap_preimage_quotientSupport_eval (H : Subgroup G)
    (σ : Representation ℂ H V) (f : SmoothFunctions H σ) :
    quotientMap H ⁻¹' quotientSupport H (eval H σ f) = Function.support (eval H σ f) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    intro hx
    have hp : y * x⁻¹ ∈ H :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hxy.symm)
    have hf := f.1.2 ⟨y * x⁻¹, hp⟩ x
    have hzero : eval H σ f y = 0 := by
      change f.1.1 y = 0
      have hx' : f.1.1 x = 0 := hx
      simpa [mul_assoc, hx'] using hf
    exact hy hzero
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- A smooth induced function is locally constant. -/
theorem isLocallyConstant_eval (H : Subgroup G) (σ : Representation ℂ H V)
    (f : SmoothFunctions H σ) : IsLocallyConstant (eval H σ f) := by
  obtain ⟨K, hK⟩ := f.property
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun k => x * k) '' (K : Set G),
    isOpenMap_mul_left x _ K.isOpen, ⟨1, K.one_mem, mul_one x⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact congrArg (fun F : EquivariantFunctions H σ => F.1 x) (hK ⟨k, hk⟩)

/-- The projected support of a smooth induced function is closed. -/
theorem isClosed_quotientSupport_eval (H : Subgroup G) (σ : Representation ℂ H V)
    (f : SmoothFunctions H σ) : IsClosed (quotientSupport H (eval H σ f)) := by
  apply (isQuotientMap_quotient_mk'
    (s := QuotientGroup.rightRel H)).isCoinducing.isClosed_preimage.mp
  change IsClosed (quotientMap H ⁻¹' quotientSupport H (eval H σ f))
  rw [quotientMap_preimage_quotientSupport_eval]
  exact (isLocallyConstant_eval H σ f).isOpen_fiber 0 |>.isClosed_compl

/-- The support of a compactly induced function meets only finitely many double
cosets `H x W` of an open subgroup `W`. -/
theorem exists_finset_support_doubleCoset_cover (H : Subgroup G) (σ : Representation ℂ H V)
    (f : CompactFunctions H σ) (W : OpenSubgroup G) :
    ∃ t : Finset G, ∀ g : G, eval H σ f.1 g ≠ 0 →
      ∃ x ∈ t, ∃ h ∈ H, ∃ w ∈ W, g = h * x * w := by
  classical
  have hc : IsCompact (quotientSupport H (eval H σ f.1)) := f.2
  let U : G → Set (LeftQuotient H) := fun x =>
    quotientMap H '' ((fun w => x * w) '' (W : Set G))
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (QuotientIntegration.leftQuotient_isOpenQuotientMap H).isOpenMap _
      ((isOpenMap_mul_left x) _ W.isOpen)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU (by
    rintro _ ⟨g, -, rfl⟩
    exact Set.mem_iUnion.mpr ⟨g, ⟨g * 1, ⟨1, W.one_mem, rfl⟩, by simp⟩⟩)
  refine ⟨t, fun g hg => ?_⟩
  have hq : quotientMap H g ∈ quotientSupport H (eval H σ f.1) := ⟨g, hg, rfl⟩
  obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.mp (ht hq)
  obtain ⟨_, ⟨w, hw, rfl⟩, hyg⟩ := hgx
  have hmem : g * (x * w)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hyg)
  exact ⟨x, hx, _, hmem, w, hw, by group⟩

end Cover

section Split

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {L : Type uL} [Group L] [TopologicalSpace L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (r : G →* L) (H : Subgroup G) (σ : Representation ℂ H V)

/-- Conjugation by an element of `G` on the normal kernel `N = ker r`. -/
def kernelConj (x : G) : r.ker →* r.ker where
  toFun n := ⟨x * n * x⁻¹, (MonoidHom.normal_ker r).conj_mem _ n.2 x⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] in
@[simp] theorem coe_kernelConj (x : G) (n : r.ker) :
    (kernelConj r x n : G) = x * n * x⁻¹ := rfl

omit [TopologicalSpace L] in
theorem continuous_kernelConj (x : G) : Continuous (kernelConj r x) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- The values `n ↦ f (n * x)` of an induced function along the kernel. -/
def kernelRestrictFunction (x : G) (f : SmoothFunctions H σ) : r.ker → V :=
  fun n => eval H σ f ((n : G) * x)

omit [IsTopologicalGroup G] [TopologicalSpace L] in
theorem kernelRestrictFunction_covariant (x : G) (f : SmoothFunctions H σ)
    (p : H.comap r.ker.subtype) (n : r.ker) :
    kernelRestrictFunction r H σ x f (p * n) =
      σ.comp (r.ker.subtype.subgroupComap H) p (kernelRestrictFunction r H σ x f n) := by
  have hf := f.1.2 (r.ker.subtype.subgroupComap H p) ((n : G) * x)
  change f.1.1 (((p : r.ker) : G) * n * x) = σ (r.ker.subtype.subgroupComap H p)
    (f.1.1 ((n : G) * x))
  rw [mul_assoc]
  exact hf

/-- The kernel restriction of a smooth induced function is smooth. -/
def kernelRestrictSmooth (x : G) (f : SmoothFunctions H σ) :
    SmoothFunctions (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H)) :=
  smoothFunctionOf _ _ (kernelRestrictFunction r H σ x f)
    (kernelRestrictFunction_covariant r H σ x f)
    (OpenSubgroup.comap ((MulAut.conj x⁻¹).toMonoidHom.comp r.ker.subtype)
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      f.2.choose)
    (by
      intro k n
      have hk : x⁻¹ * (k : r.ker) * x⁻¹⁻¹ ∈ f.2.choose := k.2
      have h := congrArg (fun F : EquivariantFunctions H σ => F.1 ((n : G) * x))
        (f.2.choose_spec ⟨x⁻¹ * (k : r.ker) * x⁻¹⁻¹, hk⟩)
      change f.1.1 ((n : G) * x * (x⁻¹ * (k : r.ker) * x⁻¹⁻¹)) = f.1.1 ((n : G) * x) at h
      change f.1.1 (((n * (k : r.ker) : r.ker) : G) * x) = f.1.1 ((n : G) * x)
      rw [← h]
      simp [mul_assoc])

omit [TopologicalSpace L] in
@[simp] theorem eval_kernelRestrictSmooth (x : G) (f : SmoothFunctions H σ) (n : r.ker) :
    eval _ _ (kernelRestrictSmooth r H σ x f) n = eval H σ f ((n : G) * x) := rfl

/-- Evaluation of compactly induced functions at a point, as a linear map. -/
def evalLinear (g : G) : CompactFunctions H σ →ₗ[ℂ] V where
  toFun f := eval H σ f.1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace L] in
/-- Covariance of a compactly induced function under the inducing subgroup. -/
theorem eval_compactFunctions_mul (f : CompactFunctions H σ) (h : H) (y : G) :
    eval H σ f.1 ((h : G) * y) = σ h (eval H σ f.1 y) :=
  f.1.1.2 h y

end Split

section Compact

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G]
variable {L : Type uL} [Group L] [TopologicalSpace L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (r : G →* L) (s : L →* G) (hrs : ∀ l, r (s l) = l)
  (hr : Continuous r) (hs : Continuous s)
  (H : Subgroup G) (hHs : ∀ h ∈ H, s (r h) ∈ H) (σ : Representation ℂ H V)

omit [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [TopologicalSpace L] in
include hHs in
/-- If `n x = h y w` with `h ∈ H`, then `n` and the split-kernel coordinate of
`y w x⁻¹` have the same class modulo `H ∩ ker r`. -/
theorem quotientMap_kernel_eq_coordinate {n : r.ker} {x y h w : G} (hh : h ∈ H)
    (heq : (n : G) * x = h * y * w) :
    quotientMap (H.comap r.ker.subtype) n =
      quotientMap (H.comap r.ker.subtype) (splitKernelCoordinate r s hrs (y * w * x⁻¹)) := by
  apply Quotient.sound
  change QuotientGroup.rightRel _ _ _
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_comap]
  have hn : (n : G) = h * (y * w * x⁻¹) := by
    have h2 := congrArg (fun z => z * x⁻¹) heq
    simp only [mul_inv_cancel_right] at h2
    rw [h2]
    group
  have hrn : r (n : G) = 1 := n.2
  have hrz : r (y * w * x⁻¹) = (r h)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ← hn, hrn]
  change (s (r (y * w * x⁻¹)))⁻¹ * (y * w * x⁻¹) * (n : G)⁻¹ ∈ H
  rw [hn, hrz, map_inv, inv_inv]
  have hmem : s (r h) * h⁻¹ ∈ H := H.mul_mem (hHs h hh) (H.inv_mem hh)
  convert hmem using 1
  group

include hrs hr hs hHs in
/-- The kernel restriction of a compactly induced function has compact support
modulo `H ∩ ker r`. -/
theorem isCompact_quotientSupport_kernelRestrict (x : G) (f : CompactFunctions H σ) :
    IsCompact (quotientSupport (H.comap r.ker.subtype)
      (eval _ _ (kernelRestrictSmooth r H σ x f.1))) := by
  obtain ⟨W, hWc, -⟩ := compactOpenSubgroupBasis G Set.univ Filter.univ_mem
  obtain ⟨t, ht⟩ := exists_finset_support_doubleCoset_cover H σ f W
  let F : G → LeftQuotient (H.comap r.ker.subtype) := fun g =>
    quotientMap _ (splitKernelCoordinate r s hrs g)
  have hF : Continuous F :=
    continuous_quot_mk.comp (continuous_splitKernelCoordinate r s hrs hr hs)
  have hcomp : IsCompact (⋃ y ∈ t, F '' ((fun w => y * w * x⁻¹) '' (W : Set G))) :=
    t.isCompact_biUnion fun y _ =>
      (hWc.image ((continuous_const.mul continuous_id).mul continuous_const)).image hF
  refine hcomp.of_isClosed_subset (isClosed_quotientSupport_eval _ _ _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn' : eval H σ f.1 ((n : G) * x) ≠ 0 := hn
  obtain ⟨y, hy, h, hh, w, hw, heq⟩ := ht _ hn'
  exact Set.mem_iUnion₂.mpr ⟨y, hy, y * w * x⁻¹, ⟨w, hw, rfl⟩,
    (quotientMap_kernel_eq_coordinate r s hrs H hHs hh heq).symm⟩

/-- Restriction `f ↦ (n ↦ f (n * x))` from `c-Ind_H^G σ` to
`c-Ind_{H ∩ ker r}^{ker r} σ`, as a linear map. -/
def kernelRestrict (x : G) : CompactFunctions H σ →ₗ[ℂ]
    CompactFunctions (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H)) where
  toFun f := ⟨kernelRestrictSmooth r H σ x f.1,
    isCompact_quotientSupport_kernelRestrict r s hrs hr hs H hHs σ x f⟩
  map_add' _ _ := compactFunctions_ext _ _ fun _ => rfl
  map_smul' _ _ := compactFunctions_ext _ _ fun _ => rfl

@[simp] theorem eval_kernelRestrict (x : G) (f : CompactFunctions H σ) (n : r.ker) :
    eval _ _ (kernelRestrict r s hrs hr hs H hHs σ x f).1 n = eval H σ f.1 ((n : G) * x) :=
  rfl

/-- Kernel restriction at `x` intertwines translation by `x⁻¹ n x` with
translation by `n`. -/
theorem kernelRestrict_compactInduced (x : G) (n : r.ker) (f : CompactFunctions H σ) :
    kernelRestrict r s hrs hr hs H hHs σ x (compactInduced H σ (x⁻¹ * n * x) f) =
      compactInduced (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H)) n
        (kernelRestrict r s hrs hr hs H hHs σ x f) := by
  apply compactFunctions_ext
  intro m
  change eval H σ f.1 ((m : G) * x * (x⁻¹ * n * x)) = eval H σ f.1 (((m * n : r.ker) : G) * x)
  congr 1
  simp [mul_assoc]

/-- Kernel restriction at `x` intertwines the kernel action with its conjugate
by `x` on `c-Ind_{H ∩ ker r}^{ker r} σ`. -/
def kernelRestrictIntertwining (x : G) :
    Representation.IntertwiningMap ((compactInduced H σ).comp r.ker.subtype)
      ((compactInduced (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H))).comp
        (kernelConj r x)) :=
  (kernelRestrict r s hrs hr hs H hHs σ x).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro n f
    have h := kernelRestrict_compactInduced r s hrs hr hs H hHs σ x (kernelConj r x n) f
    have he : x⁻¹ * (kernelConj r x n : G) * x = (n : G) := by simp [mul_assoc]
    rw [he] at h
    exact h)

end Compact

section Averaging

variable {X : Type uG} [Group X] {W : Type uV} [AddCommGroup W] [Module ℂ W]

/-- Precomposing with a surjective homomorphism does not change an orbit. -/
theorem Compact.orbit_comp_surjective {Y : Type uL} [Group Y] (ρ : Representation ℂ X W)
    (c : Y →* X) (hc : Function.Surjective c) (v : W) :
    Compact.orbit (ρ.comp c) v = Compact.orbit ρ v := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨c y, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨y, rfl⟩ := hc g
    exact ⟨y, rfl⟩

/-- Precomposing with a surjective homomorphism does not change an orbit mean. -/
theorem Compact.orbitMean_comp_surjective {Y : Type uL} [Group Y]
    (ρ : Representation ℂ X W) (c : Y →* X) (hc : Function.Surjective c) (v : W) :
    Compact.orbitMean (ρ.comp c) v = Compact.orbitMean ρ v := by
  unfold Compact.orbitMean
  rw [Compact.orbit_comp_surjective ρ c hc v]

/-- A linear map killing every vector of a finite orbit kills its mean. -/
theorem Compact.map_orbitMean_eq_zero {Z : Type uL} [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ X W) (v : W) [Finite (Compact.orbit ρ v)] (E : W →ₗ[ℂ] Z)
    (hE : ∀ g, E (ρ g v) = 0) : E (Compact.orbitMean ρ v) = 0 := by
  classical
  let := Fintype.ofFinite (Compact.orbit ρ v)
  rw [Compact.orbitMean_eq_finiteMean]
  unfold Compact.finiteMean
  rw [map_smul, _root_.map_sum]
  rw [Finset.sum_eq_zero (fun x _ => by
    obtain ⟨g, hg⟩ := x.2
    rw [← hg]
    exact hE g), smul_zero]

/-- Relations along `a` are relations along `b` when the range of `a` lies in
the range of `b`. -/
theorem coinvariants_ker_comp_le_of_range {A B : Type*} [Group A] [Group B]
    (ρ : Representation ℂ X W) (a : A →* X) (b : B →* X) (hab : ∀ y, ∃ z, b z = a y) :
    Representation.Coinvariants.ker (ρ.comp a) ≤
      Representation.Coinvariants.ker (ρ.comp b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨y, v⟩, rfl⟩
  obtain ⟨z, hz⟩ := hab y
  exact Representation.Coinvariants.mem_ker_of_eq (ρ := ρ.comp b) z v _
    (by change ρ (b z) v - v = ρ (a y) v - v; rw [hz])

/-- Relations along `a` are relations along `c ∘ b` when the range of `a` lies
in the range of `c ∘ b`. -/
theorem coinvariants_ker_comp_le_of_range₂ {A B C : Type*} [Group A] [Group B] [Group C]
    (ρ : Representation ℂ X W) (a : A →* X) (c : C →* X) (b : B →* C)
    (hab : ∀ y, ∃ z, c (b z) = a y) :
    Representation.Coinvariants.ker (ρ.comp a) ≤
      Representation.Coinvariants.ker ((ρ.comp c).comp b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨y, v⟩, rfl⟩
  obtain ⟨z, hz⟩ := hab y
  exact Representation.Coinvariants.mem_ker_of_eq (ρ := (ρ.comp c).comp b) z v _
    (by change ρ (c (b z)) v - v = ρ (a y) v - v; rw [hz])

end Averaging

section KernelAverage

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {L : Type uL} [Group L] [TopologicalSpace L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (r : G →* L) (H : Subgroup G) (σ : Representation ℂ H V)

omit [TopologicalSpace L] in
/-- Compact induction restricted to the kernel is smooth. -/
theorem isSmooth_kernelCompactInduced :
    IsSmooth ((compactInduced H σ).comp r.ker.subtype) :=
  isSmooth_comp _ continuous_subtype_val (compactInduced_smooth H σ)

/-- Averaging a compactly induced function over a compact open subgroup of the
kernel. -/
abbrev kernelAverage (K : OpenSubgroup r.ker) (hK : IsCompact (K : Set r.ker)) :
    CompactFunctions H σ →ₗ[ℂ] CompactFunctions H σ :=
  Compact.averageMap _ (isSmooth_kernelCompactInduced r H σ) K hK

omit [TopologicalSpace L] in
/-- The kernel average vanishes at `g` if `f` vanishes on `g K`. -/
theorem eval_kernelAverage_eq_zero_of_forall (K : OpenSubgroup r.ker)
    (hK : IsCompact (K : Set r.ker)) (f : CompactFunctions H σ) (g : G)
    (hg : ∀ k ∈ K, eval H σ f.1 (g * k) = 0) :
    eval H σ (kernelAverage r H σ K hK f).1 g = 0 := by
  let := Compact.finite_orbit_of_smooth _ (isSmooth_kernelCompactInduced r H σ) K hK f
  exact Compact.map_orbitMean_eq_zero _ f (evalLinear H σ g) fun k => hg k.1 k.2

omit [TopologicalSpace L] in
/-- An element normalizing `K` and fixing `f` fixes the kernel average of `f`. -/
theorem kernelAverage_fixed_of_normalizes (K : OpenSubgroup r.ker)
    (hK : IsCompact (K : Set r.ker)) (w : G) (hw : ∀ k ∈ K, kernelConj r w k ∈ K)
    (hw' : ∀ k ∈ K, kernelConj r w⁻¹ k ∈ K) (f : CompactFunctions H σ)
    (hf : compactInduced H σ w f = f) :
    compactInduced H σ w (kernelAverage r H σ K hK f) = kernelAverage r H σ K hK f := by
  let ρK := ((compactInduced H σ).comp r.ker.subtype).comp K.toSubgroup.subtype
  let c : K.toSubgroup →* K.toSubgroup :=
    ((kernelConj r w).comp K.toSubgroup.subtype).codRestrict K.toSubgroup
      (fun k => hw k k.2)
  have hc : Function.Surjective c := by
    intro k
    refine ⟨⟨kernelConj r w⁻¹ k, hw' k k.2⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change w * (w⁻¹ * ((k : r.ker) : G) * w⁻¹⁻¹) * w⁻¹ = ((k : r.ker) : G)
    group
  let T : CompactFunctions H σ →ₗ[ℂ] CompactFunctions H σ := compactInduced H σ w
  have hT : ∀ (k : K.toSubgroup) (v : CompactFunctions H σ),
      T (ρK k v) = (ρK.comp c) k (T v) := by
    intro k v
    change compactInduced H σ w (compactInduced H σ ((k : r.ker) : G) v) =
      compactInduced H σ (w * ((k : r.ker) : G) * w⁻¹) (compactInduced H σ w v)
    have h1 : compactInduced H σ w (compactInduced H σ ((k : r.ker) : G) v) =
        compactInduced H σ (w * ((k : r.ker) : G)) v := by
      rw [map_mul (compactInduced H σ) w ((k : r.ker) : G)]; rfl
    have h2 : compactInduced H σ (w * ((k : r.ker) : G) * w⁻¹) (compactInduced H σ w v) =
        compactInduced H σ (w * ((k : r.ker) : G) * w⁻¹ * w) v := by
      rw [map_mul (compactInduced H σ) (w * ((k : r.ker) : G) * w⁻¹) w]; rfl
    rw [h1, h2, inv_mul_cancel_right]
  have hTf : T f = f := hf
  have hfin := Compact.finite_orbit_of_smooth _ (isSmooth_kernelCompactInduced r H σ) K hK f
  have hfin' : Finite (Compact.orbit (ρK.comp c) (T f)) := by
    rw [hTf, Compact.orbit_comp_surjective ρK c hc]
    exact hfin
  have hmap := Compact.orbitMean_map ρK (ρK.comp c) T hT f
    (sourceFinite := hfin) (targetFinite := hfin')
  change T (Compact.orbitMean ρK f) = Compact.orbitMean ρK f
  rw [hmap, hTf, Compact.orbitMean_comp_surjective ρK c hc]

end KernelAverage

section KernelAverageRestrict

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G]
variable {L : Type uL} [Group L] [TopologicalSpace L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (r : G →* L) (s : L →* G) (hrs : ∀ l, r (s l) = l)
  (hr : Continuous r) (hs : Continuous s)
  (H : Subgroup G) (hHs : ∀ h ∈ H, s (r h) ∈ H) (σ : Representation ℂ H V)

/-- The kernel average of `f` vanishes at `x` if the restriction of `f` along
`ker r * x` lies in the relations for the conjugate subgroup `x K x⁻¹`. -/
theorem eval_kernelAverage_eq_zero_of_kernelRestrict (x : G) (K : OpenSubgroup r.ker)
    (hK : IsCompact (K : Set r.ker)) (f : CompactFunctions H σ)
    (hf : kernelRestrict r s hrs hr hs H hHs σ x f ∈ Representation.Coinvariants.ker
      (((compactInduced (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H))).comp
        (kernelConj r x)).comp K.toSubgroup.subtype)) :
    eval H σ (kernelAverage r H σ K hK f).1 x = 0 := by
  let ρ' := (compactInduced (H.comap r.ker.subtype)
    (σ.comp (r.ker.subtype.subgroupComap H))).comp (kernelConj r x)
  have hρ' : IsSmooth ρ' :=
    isSmooth_comp _ (continuous_kernelConj r x) (compactInduced_smooth _ _)
  let Ψ := kernelRestrictIntertwining r s hrs hr hs H hHs σ x
  have hc := LinearMap.congr_fun (Compact.averageMap_commute _ ρ'
    (isSmooth_kernelCompactInduced r H σ) hρ' K hK Ψ) f
  have h0 : Compact.averageMap ρ' hρ' K hK (Ψ.toLinearMap f) = 0 :=
    (Compact.averageMap_eq_zero_iff ρ' hρ' K hK _).mpr hf
  have h1 : kernelRestrict r s hrs hr hs H hHs σ x (kernelAverage r H σ K hK f) = 0 :=
    hc.trans h0
  have h2 : eval _ _ (kernelRestrict r s hrs hr hs H hHs σ x
      (kernelAverage r H σ K hK f)).1 1 = 0 := by
    rw [h1]; rfl
  rw [eval_kernelRestrict] at h2
  simpa using h2

end KernelAverageRestrict

section KernelCoinvariants

variable {N : Type uG} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]
  [LocallyCompactSpace N] [T2Space N]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [T2Space N] in
/-- If every compact set lies in a compact subgroup, every compact set lies in a
compact open subgroup. -/
theorem exists_compactOpen_superset_of_limit
    (hlim : ∀ C : Set N, IsCompact C → ∃ K : Subgroup N, IsCompact (K : Set N) ∧ C ⊆ K)
    (S : Set N) (hS : IsCompact S) :
    ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧ S ⊆ K := by
  obtain ⟨C₀, hC₀, -⟩ := compactOpenSubgroupBasis N Set.univ Filter.univ_mem
  obtain ⟨K, hK, hsub⟩ := hlim ((C₀ : Set N) ∪ S) (hC₀.union hS)
  exact ⟨⟨K, Subgroup.isOpen_mono (fun x hx => hsub (Set.mem_union_left _ hx)) C₀.isOpen⟩,
    hK, fun x hx => hsub (Set.mem_union_right _ hx)⟩

/-- Over a group in which every compact set lies in a compact subgroup, compact
induction from a closed subgroup of a smooth representation with zero
coinvariants has zero coinvariants. -/
theorem compactInduced_mem_coinvariants_ker
    (hlim : ∀ C : Set N, IsCompact C → ∃ K : Subgroup N, IsCompact (K : Set N) ∧ C ⊆ K)
    (I : Subgroup N) (hI : IsClosed (I : Set N)) (τ : Representation ℂ I V)
    (hτ : IsSmooth τ) (hτ0 : ∀ v : V, v ∈ Representation.Coinvariants.ker τ)
    (F : CompactFunctions I τ) :
    F ∈ Representation.Coinvariants.ker (compactInduced I τ) := by
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace I := borel I
  have : BorelSpace I := ⟨rfl⟩
  let : MeasurableSpace (QuotientIntegration.LeftQuotient I) := borel _
  have : BorelSpace (QuotientIntegration.LeftQuotient I) := ⟨rfl⟩
  have : LocallyCompactSpace I := hI.locallyCompactSpace
  have hcover : ∀ n : N, ∃ C : OpenSubgroup N, IsCompact (C : Set N) ∧ n ∈ C := fun n => by
    obtain ⟨C, hC, hnC⟩ := exists_compactOpen_superset_of_limit hlim {n} isCompact_singleton
    exact ⟨C, hC, hnC rfl⟩
  have hu := Haar.compactOpenCoverUnimodularity hcover
  let μN : Measure N := Measure.haar
  let μI : Measure I := Measure.haar
  have : IsMulRightInvariant μN := hu.1 μN
  have : IsMulRightInvariant μI := hu.2 I hI μI
  obtain ⟨ν, hν⟩ := QuotientIntegration.compatibleMeasureExists I hI μN μI
  have : ν.Regular := hν.regular
  have hbij := compactCoinvariantIntegralBijective
    (fun O hO h1 => compactOpenSubgroupBasis N O (hO.mem_nhds h1)) I hI μN μI ν hν V τ hτ
  apply (Representation.Coinvariants.mk_eq_zero _).mp
  apply hbij.1
  rw [map_zero]
  obtain ⟨v, hv⟩ := Representation.Coinvariants.mk_surjective τ
    (compactCoinvariantDesc I τ ν hν.right_invariant (Representation.Coinvariants.mk _ F))
  rw [← hv]
  exact (Representation.Coinvariants.mk_eq_zero τ).mpr (hτ0 v)

end KernelCoinvariants

section Vanishing

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G]
variable {L : Type uL} [Group L] [TopologicalSpace L]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (r : G →* L) (s : L →* G) (hrs : ∀ l, r (s l) = l)
  (hr : Continuous r) (hs : Continuous s) (hN : IsClosed (r.ker : Set G))
  (H : Subgroup G) (hH : IsClosed (H : Set G)) (hHs : ∀ h ∈ H, s (r h) ∈ H)
  (σ : Representation ℂ H V) (hσ : IsSmooth σ)
  (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups r.ker)

omit [LocallyCompactSpace G] [TopologicalSpace L] in
include hlim in
/-- Inside the kernel, a compact open subgroup and a compact set lie in a compact
open subgroup normalized by a given compact subgroup `W` of `G`. -/
theorem exists_kernel_compactOpen_normalized (W : Subgroup G)
    (hW : IsCompact (W : Set G)) (C₀ : OpenSubgroup r.ker) (S : Set r.ker)
    (hS : IsCompact S) (hC₀S : (C₀ : Set r.ker) ⊆ S) :
    ∃ K : OpenSubgroup r.ker, IsCompact (K : Set r.ker) ∧ S ⊆ K ∧
      ∀ w ∈ W, ∀ k ∈ K, kernelConj r w k ∈ K := by
  let c : G × r.ker → r.ker := fun p => kernelConj r p.1 p.2
  have hc : Continuous c :=
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
      continuous_fst.inv).subtype_mk _
  obtain ⟨K₀, hK₀c, hK₀⟩ := hlim (c '' ((W : Set G) ×ˢ S)) ((hW.prod hS).image hc)
  let K : Subgroup r.ker := ⨅ w : W, K₀.comap (kernelConj r (w : G))
  have hmemK : ∀ k : r.ker, k ∈ K ↔ ∀ w ∈ W, kernelConj r w k ∈ K₀ := by
    intro k
    simp only [K, Subgroup.mem_iInf, Subgroup.mem_comap, Subtype.forall]
  have hKK₀ : (K : Set r.ker) ⊆ K₀ := by
    intro k hk
    have h1 := (hmemK k).mp hk 1 W.one_mem
    have he : kernelConj r 1 k = k := by ext; simp
    rwa [he] at h1
  have hKclosed : IsClosed (K : Set r.ker) := by
    have he : (K : Set r.ker) = ⋂ w : W, kernelConj r (w : G) ⁻¹' (K₀ : Set r.ker) := by
      ext k
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      exact (hmemK k).trans ⟨fun h w => h w w.2, fun h w hw => h ⟨w, hw⟩⟩
    rw [he]
    exact isClosed_iInter fun w => hK₀c.isClosed.preimage (continuous_kernelConj r w)
  have hSK : S ⊆ K := by
    intro k hk
    exact (hmemK k).mpr fun w hw => hK₀ ⟨(w, k), ⟨hw, hk⟩, rfl⟩
  have hC₀K : C₀.toSubgroup ≤ K := fun k hk => hSK (hC₀S hk)
  refine ⟨⟨K, Subgroup.isOpen_mono hC₀K C₀.isOpen⟩,
    hK₀c.of_isClosed_subset hKclosed hKK₀, hSK, ?_⟩
  intro w hw k hk
  change kernelConj r w k ∈ K
  refine (hmemK _).mpr fun w' hw' => ?_
  have he : kernelConj r w' (kernelConj r w k) = kernelConj r (w' * w) k := by
    ext; simp [mul_assoc]
  rw [he]
  exact (hmemK k).mp hk _ (W.mul_mem hw' hw)

include hrs hr hs hN hH hHs hσ hlim in
/-- **Kernel vanishing.** If `σ` restricted to `H ∩ ker r` has zero
coinvariants, every function in `c-Ind_H^G σ` lies in the `ker r`-relation span.
-/
theorem compactInduced_mem_kernel_coinvariants_ker
    (hσN : ∀ v : V,
      v ∈ Representation.Coinvariants.ker (σ.comp (r.ker.subtype.subgroupComap H)))
    (f : CompactFunctions H σ) :
    f ∈ Representation.Coinvariants.ker ((compactInduced H σ).comp r.ker.subtype) := by
  classical
  have : LocallyCompactSpace r.ker := hN.locallyCompactSpace
  obtain ⟨W₁, hW₁⟩ := compactInduced_smooth H σ f
  obtain ⟨W, hWc, hWW₁⟩ :=
    compactOpenSubgroupBasis G (W₁ : Set G) (W₁.isOpen.mem_nhds W₁.one_mem)
  have hWf : ∀ w ∈ W, compactInduced H σ w f = f := fun w hw => hW₁ ⟨w, hWW₁ hw⟩
  obtain ⟨t, ht⟩ := exists_finset_support_doubleCoset_cover H σ f W
  have hfin : ∀ S : Finset r.ker, ∃ K : OpenSubgroup r.ker,
      IsCompact (K : Set r.ker) ∧ ∀ g ∈ S, g ∈ K := by
    intro S
    obtain ⟨K, hK, hSK⟩ :=
      exists_compactOpen_superset_of_limit hlim (S : Set r.ker) S.finite_toSet.isCompact
    exact ⟨K, hK, fun g hg => hSK hg⟩
  have hC : ∀ x : G, ∃ C : OpenSubgroup r.ker, IsCompact (C : Set r.ker) ∧
      kernelRestrict r s hrs hr hs H hHs σ x f ∈ Representation.Coinvariants.ker
        ((compactInduced (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H))).comp
          C.toSubgroup.subtype) := fun x =>
    (coinvariants_mem_ker_iff_compact hfin _ _).mp
      (compactInduced_mem_coinvariants_ker hlim _ (hH.preimage continuous_subtype_val) _
        (isSmooth_comp _ ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) hσ)
        hσN _)
  choose C hCc hCf using hC
  obtain ⟨C₀, hC₀c, -⟩ := compactOpenSubgroupBasis r.ker Set.univ Filter.univ_mem
  let S : Set r.ker := (C₀ : Set r.ker) ∪ ⋃ x ∈ t, kernelConj r x⁻¹ '' (C x : Set r.ker)
  have hS : IsCompact S := hC₀c.union (t.isCompact_biUnion fun x _ =>
    (hCc x).image (continuous_kernelConj r x⁻¹))
  obtain ⟨K, hKc, hSK, hKW⟩ := exists_kernel_compactOpen_normalized r hlim W.toSubgroup hWc
    C₀ S hS Set.subset_union_left
  apply coinvariants_ker_comp_subgroup_le _ K.toSubgroup
  apply (Compact.averageMap_eq_zero_iff _ (isSmooth_kernelCompactInduced r H σ) K hKc f).mp
  change kernelAverage r H σ K hKc f = 0
  have haK : ∀ k ∈ K, compactInduced H σ ((k : r.ker) : G) (kernelAverage r H σ K hKc f) =
      kernelAverage r H σ K hKc f := fun k hk =>
    Compact.averageMap_mem_fixedVectors _ (isSmooth_kernelCompactInduced r H σ) K hKc f ⟨k, hk⟩
  have haW : ∀ w ∈ W, compactInduced H σ w (kernelAverage r H σ K hKc f) =
      kernelAverage r H σ K hKc f := fun w hw =>
    kernelAverage_fixed_of_normalizes r H σ K hKc w (hKW w hw) (hKW w⁻¹ (W.inv_mem hw)) f
      (hWf w hw)
  have hax : ∀ x ∈ t, eval H σ (kernelAverage r H σ K hKc f).1 x = 0 := by
    intro x hx
    apply eval_kernelAverage_eq_zero_of_kernelRestrict r s hrs hr hs H hHs σ x K hKc f
    refine coinvariants_ker_comp_le_of_range₂
      (compactInduced (H.comap r.ker.subtype) (σ.comp (r.ker.subtype.subgroupComap H)))
      (C x).toSubgroup.subtype (kernelConj r x) K.toSubgroup.subtype ?_ (hCf x)
    intro c
    refine ⟨⟨kernelConj r x⁻¹ c,
      hSK (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, (c : r.ker), c.2, rfl⟩))⟩, ?_⟩
    apply Subtype.ext
    change x * (x⁻¹ * ((c : r.ker) : G) * x⁻¹⁻¹) * x⁻¹ = ((c : r.ker) : G)
    group
  apply compactFunctions_ext
  intro g
  change eval H σ (kernelAverage r H σ K hKc f).1 g = 0
  by_cases hg : ∀ k ∈ K, eval H σ f.1 (g * k) = 0
  · exact eval_kernelAverage_eq_zero_of_forall r H σ K hKc f g hg
  · push Not at hg
    obtain ⟨k, hk, hne⟩ := hg
    obtain ⟨x, hx, h, hh, w, hw, heq⟩ := ht _ hne
    have hg' : g = h * (x * w * ((k⁻¹ : r.ker) : G)) := by
      rw [Subgroup.coe_inv,
        show h * (x * w * (k : G)⁻¹) = h * x * w * (k : G)⁻¹ by group, ← heq]
      group
    rw [hg', eval_compactFunctions_mul H σ _ ⟨h, hh⟩, ← eval_compactInduced,
      haK _ (K.inv_mem hk), ← eval_compactInduced, haW w hw, hax x hx, map_zero]

end Vanishing

end Langlands.Induction
