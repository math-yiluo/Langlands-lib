import Langlands.Endoscopy.Weighted.DiagramIsogeny
import Langlands.Endoscopy.Weighted.DiagramRootScaleProof
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The semisimple isogeny of a twisted centralizer diagram: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard
open scoped TensorProduct

universe u

namespace DiagramIsogeny

/-! ### The rational pairing of a based datum -/

section Pairing

variable (C : BasedDatum.{0,0,0})

theorem pairing_ratMap (x : C.X) (y : C.Y) :
    C.pairing (ratMap C.X x) (ratMap C.Y y) = (C.datum.toLinearMap x y : ℚ) := by
  change (1 : ℚ) • ((1 : ℚ) • algebraMap ℤ ℚ (C.datum.toLinearMap x y)) = _
  rw [one_smul, one_smul, algebraMap_int_eq, eq_intCast]

/-- The rational pairing is nondegenerate in the character variable. -/
theorem pairing_injective : Function.Injective C.pairing := by
  refine (injective_iff_map_eq_zero C.pairing).2 fun z hz => ?_
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ C.X 1) z
  have hs' : (s : ℤ) • z = ratMap C.X x := by
    rw [← Submonoid.smul_def]
    exact hs
  have hx : x = 0 := by
    apply (LinearMap.IsPerfPair.bijective_left C.datum.toLinearMap).injective
    refine LinearMap.ext fun y => ?_
    have h := congrArg (fun w => C.pairing w (ratMap C.Y y)) hs'
    simp only [map_zsmul, hz, smul_zero, LinearMap.zero_apply, pairing_ratMap] at h
    rw [map_zero, LinearMap.zero_apply]
    exact_mod_cast h.symm
  have h0 : ((s : ℤ) : ℚ) • z = 0 := by
    rw [Int.cast_smul_eq_zsmul, hs', hx, map_zero]
  have hs0 : ((s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero s)
  exact (smul_eq_zero.1 h0).resolve_left hs0

theorem finrank_XQ :
    Module.finrank ℚ C.XQ = Module.finrank ℚ (Module.Dual ℚ C.YQ) := by
  rw [Subspace.dual_finrank_eq]
  show Module.finrank ℚ (ℚ ⊗[ℤ] C.X) = Module.finrank ℚ (ℚ ⊗[ℤ] C.Y)
  rw [Module.finrank_baseChange, Module.finrank_baseChange]
  exact Module.finrank_of_isPerfPair C.datum.toLinearMap

/-- The rational pairing as an isomorphism onto the dual of the rational cocharacters. -/
def pairingEquiv : C.XQ ≃ₗ[ℚ] Module.Dual ℚ C.YQ :=
  LinearEquiv.ofBijective C.pairing ⟨pairing_injective C,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_XQ C)).1
      (pairing_injective C)⟩

theorem pairingEquiv_apply (x : C.XQ) : pairingEquiv C x = C.pairing x := rfl

end Pairing

theorem ratMap_nsmul (L : Type*) [AddCommGroup L] (k : ℕ) (v : L) :
    ratMap L (k • v) = (k : ℚ) • ratMap L v := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

/-! ### The comparison on cocharacters -/

section Cocharacters

variable {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)

/-- `π` is injective on the fixed lattice: apply the norm to `m (x - x') = y - s y`. -/
theorem π_injOn_fixed {x x' : D.Y} (hx : diagramTwist (D := D) T.θ x = x)
    (hx' : diagramTwist (D := D) T.θ x' = x') (h : T.π x = T.π x') : x = x' := by
  have hz : T.π (x - x') = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, hm, y, hy⟩ := (T.quotient.kernel _).1 hz
  have hfix : ∀ l : ℕ, (diagramTwist (D := D) T.θ ^ l) (x - x') = x - x' := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ, LinearEquiv.mul_apply, map_sub, hx, hx', ih]
  have hstep : ∀ l : ℕ, (diagramTwist (D := D) T.θ ^ l) (y - diagramTwist (D := D) T.θ y) =
      (diagramTwist (D := D) T.θ ^ l) y - (diagramTwist (D := D) T.θ ^ (l + 1)) y := by
    intro l
    rw [map_sub, pow_succ, LinearEquiv.mul_apply]
  have key : ∑ l ∈ Finset.range T.n, (diagramTwist (D := D) T.θ ^ l) (m • (x - x')) =
      ∑ l ∈ Finset.range T.n, (diagramTwist (D := D) T.θ ^ l)
        (y - diagramTwist (D := D) T.θ y) := by
    rw [hy]
  simp only [map_nsmul, hfix, Finset.sum_const, Finset.card_range, hstep] at key
  rw [Finset.sum_range_sub', pow_zero, T.quotient.period, sub_self, smul_smul] at key
  have hnm : ((T.n * m : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos T.quotient.positive hm).ne'
  rw [← natCast_zsmul] at key
  exact sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_left hnm)

/-- The integral comparison `π ∘ f ∘ e₂` is injective. -/
theorem second_injective : Function.Injective (T.π.comp (T.f.comp T.e₂)) := by
  intro y y' h
  exact T.inj₂ (T.inj_f (π_injOn_fixed T (T.fixed _) (T.fixed _) h))

/-- `ℚ` is flat over `ℤ`, being a localization. -/
theorem flat_rat : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- The rational first inclusion `e₁`. -/
def firstRat : A.YQ →ₗ[ℚ] ℚ ⊗[ℤ] D'.Y := T.e₁.toIntLinearMap.baseChange ℚ

/-- The rational comparison `π ∘ f ∘ e₂`. -/
def secondRat : B.YQ →ₗ[ℚ] ℚ ⊗[ℤ] D'.Y :=
  (T.π.comp (T.f.comp T.e₂)).toIntLinearMap.baseChange ℚ

theorem firstRat_ratMap (y : A.Y) : firstRat T (ratMap A.Y y) = ratMap D'.Y (T.e₁ y) := rfl

theorem secondRat_ratMap (y : B.Y) :
    secondRat T (ratMap B.Y y) = ratMap D'.Y (T.π (T.f (T.e₂ y))) := rfl

theorem firstRat_injective : Function.Injective (firstRat T) :=
  have := flat_rat
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) T.e₁.toIntLinearMap T.inj₁

theorem secondRat_injective : Function.Injective (secondRat T) :=
  have := flat_rat
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ)
    (T.π.comp (T.f.comp T.e₂)).toIntLinearMap (second_injective T)

variable {T} (P : DiagramRootTable T)

theorem multiplier_ne_zero (hR : DiagramRootScaleStatement) (i : A.I) :
    (P.multiplier i : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 (hR T P i).1.ne'

theorem secondRat_coroot (hR : DiagramRootScaleStatement) (i : A.I) :
    secondRat T (ratMap B.Y (B.datum.coroot (P.matchRoot i))) =
      (P.multiplier i : ℚ) • firstRat T (ratMap A.Y (A.datum.coroot i)) := by
  rw [secondRat_ratMap, (hR T P i).2.2.1, ratMap_nsmul, firstRat_ratMap]

theorem range_firstRat (P : DiagramRootTable T) (hR : DiagramRootScaleStatement)
    (hA : DiagramSemisimple A) (hB : DiagramSemisimple B) :
    LinearMap.range (firstRat T) = LinearMap.range (secondRat T) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← hA.2, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    refine ⟨(P.multiplier i : ℚ)⁻¹ • ratMap B.Y (B.datum.coroot (P.matchRoot i)), ?_⟩
    rw [map_smul, secondRat_coroot P hR, smul_smul, inv_mul_cancel₀ (multiplier_ne_zero P hR i),
      one_smul]
    rfl
  · rw [LinearMap.range_eq_map, ← hB.2, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := P.matchRoot.surjective j
    refine ⟨(P.multiplier i : ℚ) • ratMap A.Y (A.datum.coroot i), ?_⟩
    rw [map_smul]
    exact (secondRat_coroot P hR i).symm

end Cocharacters

/-! ### Lines and finite actions -/

/-- A linear equivalence carrying each vector of a family to a nonzero multiple of the
corresponding vector of a second family carries the lines of the first to those of the second. -/
theorem carriesLines_of {V W ι κ : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (e : V ≃ₗ[ℚ] W) (u : ι → V) (v : κ → W) (g : ι → κ) (c : ι → ℚ)
    (hc : ∀ i, c i ≠ 0) (he : ∀ i, e (u i) = c i • v (g i)) {S : Set ι} {S' : Set κ}
    (hS : g '' S = S') : CarriesLines e (u '' S) (v '' S') := by
  unfold CarriesLines
  rw [← hS, Set.image_image, Set.image_image, Set.image_image]
  refine Set.image_congr fun i _ => ?_
  simp only [he, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (hc i))]

theorem weight_root {C : BasedDatum.{0,0,0}} (a : C.datum.Aut) (i : C.I) :
    a.weightEquiv.baseChange ℤ ℚ _ _ (ratMap C.X (C.datum.root i)) =
      ratMap C.X (C.datum.root (a.indexEquiv i)) :=
  congrArg (ratMap C.X) (a.toHom.root_weightMap_apply C.datum C.datum i)

theorem coweight_coroot {C : BasedDatum.{0,0,0}} (a : C.datum.Aut) (i : C.I) :
    a.coweightEquiv.symm.baseChange ℤ ℚ _ _ (ratMap C.Y (C.datum.coroot i)) =
      ratMap C.Y (C.datum.coroot (a.indexEquiv i)) := by
  have h : a.coweightEquiv (C.datum.coroot (a.indexEquiv i)) = C.datum.coroot i := by
    rw [RootPairing.Equiv.coweightEquiv_apply,
      a.toHom.coroot_coweightMap_apply C.datum C.datum, Equiv.symm_apply_apply]
  change ratMap C.Y (a.coweightEquiv.symm (C.datum.coroot i)) = _
  rw [← h, LinearEquiv.symm_apply_apply]

/-! ### The isogeny -/

section Isogeny

variable {D D' E A B : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  (P : DiagramRootTable T) (hR : DiagramRootScaleStatement)
  (hA : DiagramSemisimple A) (hB : DiagramSemisimple B)

/-- The rational comparison on cocharacters, characterized by `secondRat ∘ push = firstRat`. -/
def push : A.YQ ≃ₗ[ℚ] B.YQ :=
  (LinearEquiv.ofInjective (firstRat T) (firstRat_injective T)).trans
    ((LinearEquiv.ofEq _ _ (range_firstRat P hR hA hB)).trans
      (LinearEquiv.ofInjective (secondRat T) (secondRat_injective T)).symm)

theorem secondRat_push (y : A.YQ) : secondRat T (push P hR hA hB y) = firstRat T y := by
  have h := LinearEquiv.ofInjective_apply (f := secondRat T) (h := secondRat_injective T)
    ((LinearEquiv.ofInjective (secondRat T) (secondRat_injective T)).symm
      (LinearEquiv.ofEq _ _ (range_firstRat P hR hA hB)
        (LinearEquiv.ofInjective (firstRat T) (firstRat_injective T) y)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply] at h
  exact h.symm

theorem push_coroot (i : A.I) :
    push P hR hA hB (ratMap A.Y (A.datum.coroot i)) =
      (P.multiplier i : ℚ)⁻¹ • ratMap B.Y (B.datum.coroot (P.matchRoot i)) := by
  apply secondRat_injective T
  rw [secondRat_push, map_smul, secondRat_coroot P hR, smul_smul,
    inv_mul_cancel₀ (multiplier_ne_zero P hR i), one_smul]

theorem project (y : B.Y) :
    T.e₁.toIntLinearMap.baseChange ℚ ((push P hR hA hB).symm (ratMap B.Y y)) =
      ratMap D'.Y (T.π (T.f (T.e₂ y))) := by
  have h := secondRat_push P hR hA hB ((push P hR hA hB).symm (ratMap B.Y y))
  rw [LinearEquiv.apply_symm_apply, secondRat_ratMap] at h
  exact h.symm

/-- The transpose of `push` for the rational perfect pairings. -/
def pull : B.XQ ≃ₗ[ℚ] A.XQ :=
  (pairingEquiv B).trans ((push P hR hA hB).dualMap.trans (pairingEquiv A).symm)

theorem pairing_pull (x : B.XQ) (y : A.YQ) :
    A.pairing (pull P hR hA hB x) y = B.pairing x (push P hR hA hB y) := by
  have h : pairingEquiv A (pull P hR hA hB x) = (push P hR hA hB).dualMap (pairingEquiv B x) :=
    (pairingEquiv A).apply_symm_apply _
  rw [pairingEquiv_apply] at h
  rw [h, LinearEquiv.dualMap_apply, pairingEquiv_apply]

theorem pull_root (i : A.I) :
    pull P hR hA hB (ratMap B.X (B.datum.root (P.matchRoot i))) =
      (P.multiplier i : ℚ)⁻¹ • ratMap A.X (A.datum.root i) := by
  apply pairing_injective A
  refine LinearMap.ext_on hA.2 ?_
  rintro _ ⟨j, -, rfl⟩
  have h := (hR T P i).2.2.2 j
  simp only [nsmul_eq_mul] at h
  have h' : (P.multiplier j : ℚ) * (A.datum.toLinearMap (A.datum.root i) (A.datum.coroot j) : ℚ) =
      (P.multiplier i : ℚ) * (B.datum.toLinearMap (B.datum.root (P.matchRoot i))
        (B.datum.coroot (P.matchRoot j)) : ℚ) := by
    exact_mod_cast h
  simp only [Function.comp_apply, pairing_pull, push_coroot, map_smul, LinearMap.smul_apply,
    pairing_ratMap, smul_eq_mul]
  have hi := multiplier_ne_zero P hR i
  have hj := multiplier_ne_zero P hR j
  field_simp
  linear_combination h'.symm

/-- The rational isogeny of the semisimple summands. -/
def isogeny : Isogeny A B where
  pull := pull P hR hA hB
  push := push P hR hA hB
  transpose := pairing_pull P hR hA hB
  roots := carriesLines_of _ (ratMap B.X ∘ B.datum.root) (ratMap A.X ∘ A.datum.root)
    P.matchRoot.symm (fun j => (P.multiplier (P.matchRoot.symm j) : ℚ)⁻¹)
    (fun j => inv_ne_zero (multiplier_ne_zero P hR _))
    (fun j => by
      have h := pull_root P hR hA hB (P.matchRoot.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h)
    (Set.image_univ_of_surjective P.matchRoot.symm.surjective)
  simpleRoots := carriesLines_of _ (ratMap B.X ∘ B.datum.root) (ratMap A.X ∘ A.datum.root)
    P.matchRoot.symm (fun j => (P.multiplier (P.matchRoot.symm j) : ℚ)⁻¹)
    (fun j => inv_ne_zero (multiplier_ne_zero P hR _))
    (fun j => by
      have h := pull_root P hR hA hB (P.matchRoot.symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h)
    (by rw [← P.based]; exact P.matchRoot.symm_image_image A.simple)
  coroots := carriesLines_of _ (ratMap A.Y ∘ A.datum.coroot) (ratMap B.Y ∘ B.datum.coroot)
    P.matchRoot (fun i => (P.multiplier i : ℚ)⁻¹)
    (fun i => inv_ne_zero (multiplier_ne_zero P hR i)) (push_coroot P hR hA hB)
    (Set.image_univ_of_surjective P.matchRoot.surjective)
  simpleCoroots := carriesLines_of _ (ratMap A.Y ∘ A.datum.coroot)
    (ratMap B.Y ∘ B.datum.coroot) P.matchRoot (fun i => (P.multiplier i : ℚ)⁻¹)
    (fun i => inv_ne_zero (multiplier_ne_zero P hR i)) (push_coroot P hR hA hB) P.based

theorem isDiagramIsogeny : IsDiagramIsogeny P (isogeny P hR hA hB) :=
  ⟨project P hR hA hB, push_coroot P hR hA hB, pull_root P hR hA hB⟩

theorem pull_comm {Γ : Type u} [Group Γ] {a : Γ →* A.datum.Aut} {b : Γ →* B.datum.Aut}
    (hab : DiagramBasedActions P a b) (g : Γ) (x : B.XQ) :
    (a g).weightEquiv.baseChange ℤ ℚ _ _ (pull P hR hA hB x) =
      pull P hR hA hB ((b g).weightEquiv.baseChange ℤ ℚ _ _ x) := by
  have key : ((a g).weightEquiv.baseChange ℤ ℚ _ _).toLinearMap ∘ₗ
      (pull P hR hA hB).toLinearMap =
      (pull P hR hA hB).toLinearMap ∘ₗ ((b g).weightEquiv.baseChange ℤ ℚ _ _).toLinearMap := by
    refine LinearMap.ext_on hB.1 ?_
    rintro _ ⟨j, -, rfl⟩
    obtain ⟨i, rfl⟩ := P.matchRoot.surjective j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Function.comp_apply]
    rw [pull_root, map_smul, weight_root, weight_root, ← hab.intertwine, pull_root, hab.scale]
  exact LinearMap.congr_fun key x

theorem push_comm {Γ : Type u} [Group Γ] {a : Γ →* A.datum.Aut} {b : Γ →* B.datum.Aut}
    (hab : DiagramBasedActions P a b) (g : Γ) (y : A.YQ) :
    (b g).coweightEquiv.symm.baseChange ℤ ℚ _ _ (push P hR hA hB y) =
      push P hR hA hB ((a g).coweightEquiv.symm.baseChange ℤ ℚ _ _ y) := by
  have key : ((b g).coweightEquiv.symm.baseChange ℤ ℚ _ _).toLinearMap ∘ₗ
      (push P hR hA hB).toLinearMap =
      (push P hR hA hB).toLinearMap ∘ₗ
        ((a g).coweightEquiv.symm.baseChange ℤ ℚ _ _).toLinearMap := by
    refine LinearMap.ext_on hA.2 ?_
    rintro _ ⟨i, -, rfl⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Function.comp_apply]
    rw [push_coroot, map_smul, coweight_coroot, coweight_coroot, push_coroot, hab.intertwine,
      hab.scale]
  exact LinearMap.congr_fun key y

end Isogeny

end DiagramIsogeny

open DiagramIsogeny in
/-- `DiagramIsogenyStatement` from the coroot image and Cartan comparison of
`DiagramRootScaleStatement`. -/
theorem diagramIsogeny_of_rootScale (hR : DiagramRootScaleStatement) :
    DiagramIsogenyStatement.{u} := by
  intro D D' E A B T P hA hB
  refine ⟨isogeny P hR hA hB, isDiagramIsogeny P hR hA hB, ?_⟩
  intro Γ _ _ a b hab
  exact ⟨⟨a, b, fun g => ⟨hab.first g, hab.second g, pull_comm P hR hA hB hab g,
    push_comm P hR hA hB hab g⟩⟩, rfl, rfl⟩

/-- Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3: the semisimple
isogeny attached to a twisted centralizer diagram, with its compatibility with the
diagram's based actions. -/
theorem diagramIsogeny : DiagramIsogenyStatement.{u} :=
  diagramIsogeny_of_rootScale diagramRootScale

end Langlands.Endoscopy.Weighted
