import Langlands.Covering.BrylinskiDeligne.IntegralKernelData
import Langlands.Group.RootGroupIwahori

/-!
# The Iwahori factorization for the image of the full Steinberg group

This module verifies the hypotheses `IntegralRootGroups.IwahoriHyp` of the module
`Langlands.Group.RootGroupIwahori` for the integral root groups `integralRootGroups` of the
image of the full Steinberg group in `Cover hζ S × GL_r(F)`, where `r` is the Chevalley representation dimension.

* the height is the height `ℓ` of the Chevalley data;
* the commutator relations are the relations (B) of the full Steinberg group, whose terms are
  the integral Chevalley commutator terms (`comm_mem`);
* the **rank-one exchange** for a simple root `α` (`exchange_simple`): if `a c ∈ 𝔭` and
  `u = 1 + a c`, then
  `Ψ(x_α(a)) Ψ(x_{-α}(c)) = Ψ(x_{-α}(c/u)) Ψ(h_α(u)) Ψ(x_α(a/u))`.

The exchange is computed from the identities `x_{-α}(c) = x_α(c⁻¹) w_α(-c⁻¹) x_α(c⁻¹)` and
`x_α(t) = x_{-α}(t⁻¹) x_α(-t) w_α(t)` of the full Steinberg group, the identity
`w_α(t) = h_α(t) w_α(1)`, the torus conjugation `h_α(u) x_α(t) h_α(u)⁻¹ = x_α(u² t)` (which holds
in the matrices and therefore for `Ψ` by the uniqueness principle `psi_conj_eq_of_mat`), and the
multiplicativity `λ(h_α(u y)) = λ(h_α(u)) λ(h_α(y))` for the principal unit `u`: the defect is a
power of the Hilbert symbol `(u, y)ₙ`, which is trivial in the tame case because the tame symbol
of a principal unit is trivial.

The results are the Iwahori factorization and `hfac` (`exists_mul_x_of_mem_B`) of the kernel
criterion for this group.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitCoverSteinbergRootData
  SplitReductiveCoverAssembly ValuativeRel Langlands.Group.RootGroupBruhat

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

namespace IntegralKernel

section Principal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- In the tame case the Hilbert symbol `(u, y)ₙ` of a principal unit `u` is trivial. -/
theorem hilbertNormResidue_eq_one_of_principal (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) {u : Fˣ} (hu : valuation F ((u : F) - 1) < 1)
    (y : Fˣ) : hilbertNormResidue hζ u y = 1 := by
  have hν : discreteLocalValuation F ((u : F) - 1) < 1 :=
    ((Valuation.vlt_one_iff (valuation F)).symm.trans (Valuation.vlt_one_iff _)).mp hu
  rw [hilbertNormResidue_tame hn hζ u y, tameSymbol_principalUnit_left _ u y hν, map_one,
    inv_one, map_one]

/-- `1 + t` is a unit of order zero for `t ∈ 𝔭`. -/
theorem exists_principal_unit {t : F} (ht : t ∈ maxIdeal F) :
    ∃ w ∈ U0 (F := F), (w : F) = 1 + t := by
  have h1 : valuation F (1 + t) = 1 := Valuation.map_one_add_of_lt _ ht
  refine exists_unit_of_not_mem_maxIdeal ?_ ?_
  · exact (Valuation.mem_integer_iff _ _).mpr h1.le
  · intro h
    have h2 : valuation F (1 + t) < 1 := h
    rw [h1] at h2
    exact lt_irrefl _ h2

end Principal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  (hn : (n : 𝓀[F]) ≠ 0)

/-! ### Identities in the full Steinberg group -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem weylWord_neg (j : q.pinning.rootIndex) (w : Fˣ) :
    FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (-w) =
      (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j w)⁻¹ := by
  rw [weylWord_eq_gen, weylWord_eq_gen]
  simp only [Units.val_neg, inv_neg, neg_neg, gen_neg]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `x_{-α}(-w⁻¹) = x_α(-w) w_α(w) x_α(-w)`. -/
theorem gen_negIndex_eq (j : q.pinning.rootIndex) (w : Fˣ) :
    gen (CD := CD) (negIndex q.pinning.rootDatum j) (-(w : F)⁻¹) =
      gen j (-(w : F)) * FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j w *
        gen j (-(w : F)) := by
  rw [weylWord_eq_gen]
  simp only [gen_neg]
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `x_α(w) = x_{-α}(w⁻¹) x_α(-w) w_α(w)`. -/
theorem gen_eq_mul_weylWord (j : q.pinning.rootIndex) (w : Fˣ) :
    gen (CD := CD) j (w : F) =
      gen (negIndex q.pinning.rootDatum j) ((w : F)⁻¹) * gen j (-(w : F)) *
        FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j w := by
  rw [weylWord_eq_gen]
  simp only [gen_neg]
  group

/-! ### The image of the simple torus words -/

include hn in
/-- `λ(h_α(u y)) = λ(h_α(u)) λ(h_α(y))` for a principal unit `u`. -/
theorem lift_simpleTorus_mul_of_principal (i : q.pinning.base.support) {u : Fˣ}
    (hu : valuation F ((u : F) - 1) < 1) (y : Fˣ) :
    lift hζ S (simpleTorus (CD := CD) i (u * y)) =
      lift hζ S (simpleTorus (CD := CD) i u) * lift hζ S (simpleTorus (CD := CD) i y) := by
  rw [lift_simpleTorus, lift_simpleTorus, lift_simpleTorus, ← map_mul]
  congr 1
  have hc := (Subgroup.mem_center_iff.mp (LocalTorusCover.central hζ p.isSplitTorus δ.bisector
    ⟨etaSymbol hζ (δ := δ) i y, rfl⟩)
    (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector (corootPoint (q := q) i u)))
  have hs : LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector (corootPoint (q := q) i u) *
      LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector (corootPoint (q := q) i y) =
      LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector (corootPoint (q := q) i (u * y)) := by
    have h0 := LocalTorusCover.sectionMap_mul_same_cocharacter hζ p.isSplitTorus δ.bisector
      (p.rootDatum.coroot (q.simpleEquiv i)) u y
    rw [hilbertNormResidue_eq_one_of_principal hn hζ hu y, one_zpow, map_one, one_mul] at h0
    exact h0
  rw [etaSymbol_mul, map_mul, ← hs]
  generalize (LocalTorusCover.groupExtension hζ p.isSplitTorus δ.bisector).inl
    (etaSymbol hζ (δ := δ) i u) = A
  generalize (LocalTorusCover.groupExtension hζ p.isSplitTorus δ.bisector).inl
    (etaSymbol hζ (δ := δ) i y) = B at hc ⊢
  generalize LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector
    (corootPoint (q := q) i u) = X at hc ⊢
  generalize LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector
    (corootPoint (q := q) i y) = Z
  calc A * B * (X * Z) = A * (B * X) * Z := by group
    _ = A * (X * B) * Z := by rw [hc]
    _ = A * X * (B * Z) := by group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem pairing_self (α : q.pinning.rootIndex) :
    q.pinning.rootDatum.toLinearMap (q.pinning.rootDatum.root α)
      (q.pinning.rootDatum.coroot α) = 2 := by
  rw [q.pinning.rootDatum.root_coroot_eq_pairing, RootPairing.pairing_same]

/-- `Ψ(h_α(u)) Ψ(x_α(t)) Ψ(h_α(u))⁻¹ = Ψ(x_α(u² t))` for a simple root `α`. -/
theorem psi_simpleTorus_conj_self (i : q.pinning.base.support) (u : Fˣ) (t : F) :
    psi hζ S (simpleTorus (CD := CD) i u) * psi hζ S (gen (i : q.pinning.rootIndex) t) *
        (psi hζ S (simpleTorus (CD := CD) i u))⁻¹ =
      psi hζ S (gen (i : q.pinning.rootIndex) ((u : F) ^ 2 * t)) := by
  rw [← map_inv, ← map_mul, ← map_mul]
  refine psi_conj_eq_of_mat hζ S _ (i : q.pinning.rootIndex) (i : q.pinning.rootIndex) _
    (fun t => ?_) t
  rw [mat_torusWord_conj, pairing_self]
  congr 2

/-! ### The rank-one exchange -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rank-one identity of the full Steinberg group: for `c ≠ 0` and a unit `w = 1 + a c`,
`x_α(a) x_{-α}(c) = x_{-α}(w⁻¹ c) x_α(-w c⁻¹) h_α(w c⁻¹) h_α(c⁻¹)⁻¹ x_α(c⁻¹)`. -/
theorem gen_mul_gen_negIndex (i : q.pinning.base.support) (a c : F) (hc : c ≠ 0) (w : Fˣ)
    (hw : (w : F) = 1 + a * c) :
    gen (CD := CD) (i : q.pinning.rootIndex) a *
        gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) c =
      gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) ((w : F)⁻¹ * c) *
        gen (i : q.pinning.rootIndex) (-((w : F) * c⁻¹)) *
        (simpleTorus (CD := CD) i (w * (Units.mk0 c hc)⁻¹) *
          (simpleTorus (CD := CD) i (Units.mk0 c hc)⁻¹)⁻¹) *
        gen (i : q.pinning.rootIndex) c⁻¹ := by
  have hsum1 : a + c⁻¹ = (w : F) * c⁻¹ := by
    rw [hw, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hc, mul_one, add_comm]
  have hA : gen (CD := CD) (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) c =
      gen (i : q.pinning.rootIndex) c⁻¹ *
        FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
          (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹) *
        gen (i : q.pinning.rootIndex) c⁻¹ := by
    have h0 := gen_negIndex_eq (CD := CD) (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹)
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0, inv_neg, inv_inv,
      neg_neg] at h0
    exact h0
  have hB : gen (CD := CD) (i : q.pinning.rootIndex) ((w : F) * c⁻¹) =
      gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) ((w : F)⁻¹ * c) *
        gen (i : q.pinning.rootIndex) (-((w : F) * c⁻¹)) *
        FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
          (i : q.pinning.rootIndex) (w * (Units.mk0 c hc)⁻¹) := by
    have h0 := gen_eq_mul_weylWord (CD := CD) (i : q.pinning.rootIndex) (w * (Units.mk0 c hc)⁻¹)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv, inv_inv] at h0
    exact h0
  have hD : FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
        (i : q.pinning.rootIndex) (w * (Units.mk0 c hc)⁻¹) *
      FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
        (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹) =
      simpleTorus (CD := CD) i (w * (Units.mk0 c hc)⁻¹) *
        (simpleTorus (CD := CD) i (Units.mk0 c hc)⁻¹)⁻¹ := by
    rw [weylWord_neg (i : q.pinning.rootIndex) (Units.mk0 c hc)⁻¹,
      weylWord_eq_torusWord_mul (i : q.pinning.rootIndex) (w * (Units.mk0 c hc)⁻¹),
      weylWord_eq_torusWord_mul (i : q.pinning.rootIndex) (Units.mk0 c hc)⁻¹]
    group
  rw [hA]
  calc gen (CD := CD) (i : q.pinning.rootIndex) a * (gen (i : q.pinning.rootIndex) c⁻¹ *
        FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
          (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹) *
        gen (i : q.pinning.rootIndex) c⁻¹)
      = gen (CD := CD) (i : q.pinning.rootIndex) (a + c⁻¹) *
          FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
            (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹) *
          gen (i : q.pinning.rootIndex) c⁻¹ := by
        rw [gen_add]
        simp only [mul_assoc]
    _ = gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) ((w : F)⁻¹ * c) *
          gen (i : q.pinning.rootIndex) (-((w : F) * c⁻¹)) *
          (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
            (i : q.pinning.rootIndex) (w * (Units.mk0 c hc)⁻¹) *
          FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo)
            (i : q.pinning.rootIndex) (-(Units.mk0 c hc)⁻¹)) *
          gen (i : q.pinning.rootIndex) c⁻¹ := by
        rw [hsum1, hB]
        simp only [mul_assoc]
    _ = _ := by rw [hD]

include hn in
/-- **The rank-one exchange for a simple root.** If `a c ∈ 𝔭`, then with the unit
`u = 1 + a c`, `Ψ(x_α(a)) Ψ(x_{-α}(c)) = Ψ(x_{-α}(u⁻¹ c)) Ψ(h_α(u)) Ψ(x_α(u⁻¹ a))`. -/
theorem exchange_simple (i : q.pinning.base.support) (a c : F) (hac : a * c ∈ maxIdeal F) :
    ∃ v ∈ U0 (F := F), ∃ g ∈ torusPart hζ S hn (CD := CD),
      psi hζ S (gen (i : q.pinning.rootIndex) a) *
          psi hζ S (gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) c) =
        psi hζ S (gen (negIndex q.pinning.rootDatum (i : q.pinning.rootIndex)) ((v : F) * c)) *
          g * psi hζ S (gen (i : q.pinning.rootIndex) ((v : F) * a)) := by
  by_cases hc : c = 0
  · refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
    subst hc
    simp [gen_zero]
  obtain ⟨w, hwU, hw⟩ := exists_principal_unit hac
  have hw1 : valuation F ((w : F) - 1) < 1 := by rw [hw, add_sub_cancel_left]; exact hac
  have hw0 : (w : F) ≠ 0 := w.ne_zero
  refine ⟨w⁻¹, inv_mem hwU, tau hζ S hn i ⟨w, hwU⟩,
    le_iSup (fun i => (tau hζ S hn i).range) i ⟨_, rfl⟩, ?_⟩
  have ecoe : ((⟨w, hwU⟩ : U0 (F := F)) : Fˣ) = w := rfl
  rw [tau_apply, ecoe, Units.val_inv_eq_inv_val]
  have hE : psi hζ S (simpleTorus (CD := CD) i (w * (Units.mk0 c hc)⁻¹)) =
      psi hζ S (simpleTorus (CD := CD) i w) *
        psi hζ S (simpleTorus (CD := CD) i (Units.mk0 c hc)⁻¹) := by
    refine Prod.ext ?_ ?_
    · exact lift_simpleTorus_mul_of_principal hζ S hn i hw1 _
    · simp only [psi_apply, Prod.snd_mul]
      rw [mat_simpleTorus, mat_simpleTorus, mat_simpleTorus, corootCharS_mul, map_mul]
  have hF : psi hζ S (gen (i : q.pinning.rootIndex) (-((w : F) * c⁻¹))) *
        psi hζ S (simpleTorus (CD := CD) i w) =
      psi hζ S (simpleTorus (CD := CD) i w) *
        psi hζ S (gen (i : q.pinning.rootIndex) (-((w : F)⁻¹ * c⁻¹))) := by
    have h0 := psi_simpleTorus_conj_self hζ S i w (-((w : F)⁻¹ * c⁻¹))
    have e : (w : F) ^ 2 * -((w : F)⁻¹ * c⁻¹) = -((w : F) * c⁻¹) := by
      calc (w : F) ^ 2 * -((w : F)⁻¹ * c⁻¹) = -((w : F) * ((w : F) * (w : F)⁻¹) * c⁻¹) := by
            ring
        _ = -((w : F) * c⁻¹) := by rw [mul_inv_cancel₀ hw0, mul_one]
    rw [e] at h0
    rw [← h0]
    group
  have hsum1 : a + c⁻¹ = (w : F) * c⁻¹ := by
    rw [hw, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hc, mul_one, add_comm]
  have hsum2 : -((w : F)⁻¹ * c⁻¹) + c⁻¹ = (w : F)⁻¹ * a := by
    have e : c⁻¹ = (w : F)⁻¹ * ((w : F) * c⁻¹) := by
      rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    rw [← hsum1] at e
    linear_combination e
  have key := congrArg (psi hζ S) (gen_mul_gen_negIndex (CD := CD) i a c hc w hw)
  simp only [map_mul, map_inv] at key
  rw [key, hE]
  rw [show ∀ (A B T T' X : Cover hζ S × GL (Fin CD.toChevalleyData.n) F),
      A * B * (T * T' * T'⁻¹) * X = A * (B * T) * X from fun _ _ _ _ _ => by group, hF]
  rw [show ∀ (A T B X : Cover hζ S × GL (Fin CD.toChevalleyData.n) F),
      A * (T * B) * X = A * T * (B * X) from fun _ _ _ _ => by group]
  rw [← map_mul (psi hζ S) (gen (i : q.pinning.rootIndex) (-((w : F)⁻¹ * c⁻¹)))
    (gen (i : q.pinning.rootIndex) c⁻¹), ← gen_add, hsum2]

/-! ### The commutator relations -/

/-- The commutator relations (B) for the image `Ψ`. -/
theorem psi_comm_mem (α β : q.pinning.rootIndex) (hαβ : β ≠ negIndex q.pinning.rootDatum α)
    (s t : F) :
    ⁅psi hζ S (gen α s), psi hζ S (gen β t)⁆ ∈ Subgroup.closure
      {g | ∃ (r : q.pinning.rootIndex) (p q' : ℕ) (c : ℤ), 0 < p ∧ 0 < q' ∧
        q.pinning.rootDatum.root r = p • q.pinning.rootDatum.root α +
          q' • q.pinning.rootDatum.root β ∧
        psi hζ S (gen r ((c : F) * s ^ p * t ^ q')) = g} := by
  have hrel := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations
    (F := F) (chevalleySteinbergData CD .atLeastTwo)).2.2 α β hαβ s t
  rw [← map_commutatorElement, hrel]
  change psi hζ S (((chevalleySteinbergData CD .atLeastTwo).commutatorTerms α β hαβ).map
    (fun term => gen (CD := CD) term.root (term.parameter s t))).prod ∈ _
  rw [map_list_prod, List.map_map]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨term, hterm, rfl⟩ := List.mem_map.1 hg
  change term ∈ List.map chevalleySteinbergCommTerm
    (CD.rescaledCommutatorTerms α β (root_ne_neg_root_of_ne_negIndex hαβ)
      CD.toChevalleyData.steinbergSign) at hterm
  obtain ⟨qt, -, rfl⟩ := List.mem_map.1 hterm
  exact Subgroup.subset_closure ⟨qt.root, qt.i, qt.j, qt.coefficient, qt.i_pos, qt.j_pos,
    qt.root_eq, rfl⟩

/-! ### The hypotheses of the Iwahori factorization -/

/-- **The hypotheses of the Iwahori factorization** for `integralRootGroups`. -/
def iwahoriHyp : (integralRootGroups hζ S hn (CD := CD)).IwahoriHyp where
  ℓ := CD.toChevalleyData.ℓ
  isPos_iff := CD.toChevalleyData.isPos_iff_ℓ_pos
  O_mul s hs t ht := (𝒪[F]).mul_mem hs ht
  Pp_mul s hs t ht := by
    change valuation F (s * t) < 1
    rw [Valuation.map_mul]
    have hs1 : valuation F s ≤ 1 := (Valuation.mem_integer_iff _ _).mp hs
    calc valuation F s * valuation F t ≤ 1 * valuation F t :=
          mul_le_mul_of_nonneg_right hs1 zero_le
      _ = valuation F t := one_mul _
      _ < 1 := ht
  comm_mem α β hαβ s t := psi_comm_mem hζ S α β hαβ s t
  exchange i a c hac := exchange_simple hζ S hn i a c hac

/-- **`hfac`**: every element of `B` is `c · Ψ(x_s(t))` with `c ∈ B_s` and `t ∈ 𝒪`. -/
theorem exists_mul_x_of_mem_B (s : q.pinning.base.support)
    {g : Cover hζ S × GL (Fin CD.toChevalleyData.n) F}
    (hg : g ∈ (integralRootGroups hζ S hn (CD := CD)).B) :
    ∃ c ∈ (integralRootGroups hζ S hn (CD := CD)).Bs s,
      ∃ t ∈ (integralRootGroups hζ S hn (CD := CD)).O,
        g = c * (integralRootGroups hζ S hn (CD := CD)).x s t :=
  (iwahoriHyp hζ S hn).exists_mul_x_of_mem_B s hg

end IntegralKernel

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
