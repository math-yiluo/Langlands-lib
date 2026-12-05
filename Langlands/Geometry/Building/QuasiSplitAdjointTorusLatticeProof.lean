import Langlands.Geometry.Building.QuasiSplitAdjointTorusLatticeStatement
import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.GroupScheme.Rational.RootFiberTransitivity
import Langlands.GroupScheme.Rational.SimpleRootValueCharacter
import Langlands.GroupScheme.Rational.TorusSplitPart

/-! # Proof of the adjoint-torus lattice criterion for a quasi-split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuasiSplitAdjointTorusLattice

section Simple

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus

/-- The simple roots of `P`, as characters of the base change of the descended torus. -/
def simpleChar (t : P.pinning.base.support) : characterLattice T_K :=
  characterLattice.congr P.torusIso (P.pinning.rootDatum.root t)

theorem simpleChar_linearIndependent : LinearIndependent ℤ (simpleChar P) := by
  have h : LinearIndependent ℤ
      (fun t : P.pinning.base.support => P.pinning.rootDatum.root t) :=
    P.pinning.base.linearIndepOn_root
  exact h.map' (AddEquiv.toIntLinearEquiv (characterLattice.congr P.torusIso)).toLinearMap
    (LinearEquiv.ker _)

/-- Coefficients in the simple roots are unique. -/
theorem coeff_eq_of_sum_eq {x y : P.pinning.base.support → ℤ}
    (h : ∑ t, x t • simpleChar P t = ∑ t, y t • simpleChar P t) : x = y :=
  funext (Fintype.linearIndependent_iffₛ.mp (simpleChar_linearIndependent P) x y h)

theorem galoisRepresentation_simpleChar (σ : K ≃ₐ[k] K) (t : P.pinning.base.support) :
    characterLattice.galoisRepresentation k K P.torus σ (simpleChar P t) =
      simpleChar P (P.action σ t) :=
  (P.action_root σ t).symm

theorem galoisRepresentation_sum (σ : K ≃ₐ[k] K) (m : P.pinning.base.support → ℤ) :
    characterLattice.galoisRepresentation k K P.torus σ (∑ t, m t • simpleChar P t) =
      ∑ t, m ((P.action σ).symm t) • simpleChar P t := by
  rw [map_sum]
  simp only [map_zsmul, galoisRepresentation_simpleChar]
  rw [← Equiv.sum_comp (P.action σ) (fun t => m ((P.action σ).symm t) • simpleChar P t)]
  simp only [Equiv.symm_apply_apply]

/-- The Galois orbit sum of an integral combination of simple roots. -/
theorem galoisOrbitSum_sum [Fintype (K ≃ₐ[k] K)] (m : P.pinning.base.support → ℤ) :
    CharacterAveraging.galoisOrbitSum k K P.torus (∑ t, m t • simpleChar P t) =
      ∑ t, (∑ σ : K ≃ₐ[k] K, m ((P.action σ).symm t)) • simpleChar P t := by
  simp only [CharacterAveraging.galoisOrbitSum, CocharacterAveraging.orbitSum,
    galoisRepresentation_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_orbit_coeff [Fintype (K ≃ₐ[k] K)] (m : P.pinning.base.support → ℤ) :
    ∑ t, ∑ σ : K ≃ₐ[k] K, m ((P.action σ).symm t) =
      (Fintype.card (K ≃ₐ[k] K) : ℤ) * ∑ t, m t := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (P.action σ).symm m]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The Galois orbit sums of a simple root and of twice an integral combination of simple
roots differ. Their total coefficients are the Galois group order and an even multiple of
that order, respectively. -/
theorem galoisOrbitSum_simpleChar_ne [Fintype (K ≃ₐ[k] K)] (t : P.pinning.base.support)
    (y : P.pinning.base.support → ℤ) :
    CharacterAveraging.galoisOrbitSum k K P.torus (simpleChar P t) ≠
      CharacterAveraging.galoisOrbitSum k K P.torus (2 • ∑ u, y u • simpleChar P u) := by
  classical
  intro h
  have ht : simpleChar P t = ∑ u, (Pi.single t 1 : P.pinning.base.support → ℤ) u •
      simpleChar P u := by
    rw [Finset.sum_eq_single t (fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_smul])
      (fun h => absurd (Finset.mem_univ t) h), Pi.single_eq_same, one_smul]
  have h2 : 2 • ∑ u, y u • simpleChar P u = ∑ u, (2 * y u) • simpleChar P u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul, two_smul, two_smul]
  rw [ht, h2, galoisOrbitSum_sum, galoisOrbitSum_sum] at h
  have hc := coeff_eq_of_sum_eq P h
  have htot := congrArg (fun f : P.pinning.base.support → ℤ => ∑ u, f u) hc
  rw [sum_orbit_coeff P (Pi.single t 1), sum_orbit_coeff P (fun u => 2 * y u),
    Finset.sum_pi_single', ← Finset.mul_sum] at htot
  simp only [Finset.mem_univ, ↓reduceIte] at htot
  have hcard : (Fintype.card (K ≃ₐ[k] K) : ℤ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1 := mul_left_cancel₀ hcard htot
  omega

end Simple

section Orbits

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

/-- The Galois orbits of simple roots. -/
def orbitSetoid : Setoid P.pinning.base.support where
  r t t' := ∃ σ : K ≃ₐ[k] K, P.action σ t = t'
  iseqv := by
    refine ⟨fun t => ⟨1, by rw [map_one]; rfl⟩, ?_, ?_⟩
    · rintro t t' ⟨σ, rfl⟩
      exact ⟨σ⁻¹, by rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
    · rintro t t' t'' ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨τ * σ, by rw [map_mul, Equiv.Perm.mul_apply]⟩

/-- A chosen representative of the Galois orbit of a simple root. -/
def orbitRep (t : P.pinning.base.support) : P.pinning.base.support :=
  (Quotient.mk (orbitSetoid P) t).out

theorem exists_action_orbitRep (t : P.pinning.base.support) :
    ∃ σ : K ≃ₐ[k] K, P.action σ (orbitRep P t) = t :=
  Quotient.mk_out (s := orbitSetoid P) t

theorem orbitRep_action (σ : K ≃ₐ[k] K) (t : P.pinning.base.support) :
    orbitRep P (P.action σ t) = orbitRep P t := by
  unfold orbitRep
  congr 1
  exact Quotient.sound ⟨σ⁻¹, by rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩

end Orbits

section Restriction

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s

private instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

theorem simpleChar_mem_roots (t : P.pinning.base.support) :
    simpleChar P t ∈ roots (T := T_K) (G := G_K) j_K := by
  have hR := P.pinning.isRootDatum.torusTransport P.torusIso (CategoryTheory.Iso.refl _)
    (by rw [CategoryTheory.Iso.refl_hom, Category.comp_id, P.inclusion_eq])
  rw [← hR.2.1]
  exact ⟨(t : P.pinning.rootIndex), rfl⟩

/-- The restriction of a simple root of `P` to the maximal split torus `B.S`. -/
def simpleRestriction (t : P.pinning.base.support) : characterLattice B.S :=
  SimpleRootFiber.restrictCharacter k K s B.isMaximalSplitTorus.isSplitSubtorus.1
    (simpleChar P t)

theorem baseChange_simpleRestriction (t : P.pinning.base.support) :
    characterLattice.baseChange b B.S (simpleRestriction B P hj t) = s_K ≫ simpleChar P t :=
  SimpleRootFiber.restrictCharacter_baseChange k K s _ _

theorem simpleRestriction_action (σ : K ≃ₐ[k] K) (t : P.pinning.base.support) :
    simpleRestriction B P hj (P.action σ t) = simpleRestriction B P hj t := by
  unfold simpleRestriction
  rw [← galoisRepresentation_simpleChar, SimpleRootFiber.restrictCharacter_galois]

theorem eq_simpleRestriction_of_baseChange {t : P.pinning.base.support}
    {χ : characterLattice B.S}
    (h : s_K ≫ simpleChar P t = characterLattice.baseChange b B.S χ) :
    χ = simpleRestriction B P hj t := by
  apply (characterLattice.baseChangeEquiv b B.S B.isMaximalSplitTorus.isSplitSubtorus.1).injective
  change characterLattice.baseChange b B.S _ = characterLattice.baseChange b B.S _
  rw [baseChange_simpleRestriction, h]

theorem simpleRestriction_mem [LocallyOfFiniteType G.X.hom]
    [IsAffineHom P.torus.toGrp.X.hom] [LocallyOfFiniteType P.torus.toGrp.X.hom]
    (t : P.pinning.base.support) :
    simpleRestriction B P hj t ∈ relativeRoots B.i := by
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hR := P.pinning.isRootDatum.torusTransport P.torusIso (CategoryTheory.Iso.refl _)
    (by rw [CategoryTheory.Iso.refl_hom, Category.comp_id, P.inclusion_eq])
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hs]
    exact B.isMaximalSplitTorus
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by
    rw [hs]
    exact hj
  rw [← hs]
  exact SimpleRootFiber.restrictCharacter_root_mem k K s P.inclusion hR hf hcent
    P.isSplitTorus_baseChange (t : P.pinning.rootIndex)

/-- The restriction of a simple root is a nondivisible relative root. -/
theorem simpleRestriction_nondivisible [FiniteDimensional k K] [IsGalois k K]
    [LocallyOfFiniteType G.X.hom]
    [IsAffineHom P.torus.toGrp.X.hom] [LocallyOfFiniteType P.torus.toGrp.X.hom]
    (hjc : IsClosedSubgroup P.inclusion) (t : P.pinning.base.support)
    (c : characterLattice B.S) (hc : c ∈ relativeRoots B.i) :
    2 • c ≠ simpleRestriction B P hj t := by
  classical
  let : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  intro h2
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  rw [← hs] at hc
  obtain ⟨-, γ, hγ, hγc⟩ := (mem_roots_iff_exists_splittingField_restriction (K := K)
    B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange s P.inclusion c).mp hc
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (SplitPinning.mem_span_simpleRoots_of_torusIso P.pinning P.torusIso P.inclusion_eq γ hγ)
  have hγ' : γ = ∑ u, y u • simpleChar P u := hy.symm
  have hres : s_K ≫ simpleChar P t = s_K ≫ (2 • ∑ u, y u • simpleChar P u) := by
    rw [← baseChange_simpleRestriction B P hj t, ← h2, map_nsmul, ← hγc, hγ',
      Preadditive.comp_nsmul]
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hs]
    exact B.isMaximalSplitTorus
  have : IsAffine P.torus.toGrp.X.left := isAffine_of_isAffineHom P.torus.toGrp.X.hom
  have hlargest : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    (hf.of_comp hjc).isLargestSplitSubtorus
  have hTt : IsTorus P.torus.toGrp := ⟨K, inferInstance, inferInstance, P.isSplitTorus_baseChange⟩
  exact galoisOrbitSum_simpleChar_ne P t y
    (IsLargestSplitSubtorus.galoisOrbitSum_eq_of_restrict_eq k K s hlargest hTt hres)

/-- Evaluation of characters of `B.S` at a fixed real cocharacter. -/
def evalAt (w : V B.S) : characterLattice B.S →+ ℝ where
  toFun χ := eval B.S χ w
  map_zero' := eval_zero_char w
  map_add' χ ψ := eval_add_char χ ψ w

theorem evalAt_apply (w : V B.S) (χ : characterLattice B.S) :
    evalAt B w χ = eval B.S χ w := rfl

variable [FiniteDimensional k K] [IsGalois k K]
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)

/-- KP Lemma 6.4.10, inclusion `ω(T_ad(k)) ⊆ {v : a(v) ∈ e_a⁻¹ ℤ}`. -/
theorem isRootFieldLatticeTranslation_of_isAdjointTorusTranslation (w : V B.S)
    (h : B.IsAdjointTorusTranslation hH P hj w) :
    B.IsRootFieldLatticeTranslation hv hH P hj w := by
  classical
  obtain ⟨c, hcσ, hcval⟩ := h
  intro a _ _ β hβ
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (SplitPinning.mem_span_simpleRoots_of_torusIso P.pinning P.torusIso P.inclusion_eq β.val
      β.property)
  have hm' : ∑ t, m t • simpleChar P t = β.val := hm
  have ha_eq : a = ∑ t, m t • simpleRestriction B P hj t := by
    apply (characterLattice.baseChangeEquiv b B.S
      B.isMaximalSplitTorus.isSplitSubtorus.1).injective
    change characterLattice.baseChange b B.S _ = characterLattice.baseChange b B.S _
    rw [map_sum]
    simp only [map_zsmul, baseChange_simpleRestriction]
    rw [← hβ, ← hm', Preadditive.comp_sum]
    simp only [Preadditive.comp_zsmul]
  have hval (t : P.pinning.base.support) :
      eval B.S (simpleRestriction B P hj t) w = (henselianUnitsOrder v hH K (c t)).toAdd := by
    have h1 := hcval t (simpleRestriction B P hj t) (baseChange_simpleRestriction B P hj t).symm
    rw [henselianUnitsOrder_coe] at h1
    exact_mod_cast h1
  let x : Kˣ := ∏ t, c t ^ m t
  have hx : (x : K) ∈ rootOrbitField k K P.inclusion β := by
    rw [mem_rootOrbitField_iff]
    intro σ hσ
    have hmσ : (fun t => m ((P.action σ).symm t)) = m := by
      apply coeff_eq_of_sum_eq P
      rw [← galoisRepresentation_sum, hm']
      exact hσ
    simp only [x, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
    simp only [← hcσ]
    rw [← Equiv.prod_comp (P.action σ) (fun t => ((c t : Kˣ) : K) ^ m t)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 := congrFun hmσ (P.action σ t)
    simp only [Equiv.symm_apply_apply] at h1
    rw [h1]
  let x' : rootOrbitField k K P.inclusion β := ⟨x, hx⟩
  have hωx : henselianSeparableAddValuation v hH (rootOrbitField k K P.inclusion β) x' =
      ((eval B.S a w : ℝ) : WithTop ℝ) := by
    rw [← henselianSeparableAddValuation_algHom v hH K (rootOrbitField k K P.inclusion β).val x']
    change henselianSeparableAddValuation v hH K (x : K) = _
    rw [henselianUnitsOrder_coe, ha_eq, ← evalAt_apply, map_sum]
    congr 1
    simp only [x, map_prod, map_zpow, toAdd_prod, toAdd_zpow, map_zsmul, evalAt_apply, hval]
  have hmem : eval B.S a w ∈
      realValueSet (henselianSeparableAddValuation v hH (rootOrbitField k K P.inclusion β)) :=
    ⟨x', hωx⟩
  rw [(henselianValueStep_spec hv hH _).2] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, hn.symm⟩

/-- KP Lemma 6.4.10, inclusion `{v : a(v) ∈ e_a⁻¹ ℤ} ⊆ ω(T_ad(k))`. -/
theorem isAdjointTorusTranslation_of_isRootFieldLatticeTranslation
    [LocallyOfFiniteType G.X.hom]
    [IsAffineHom P.torus.toGrp.X.hom] [LocallyOfFiniteType P.torus.toGrp.X.hom]
    (hjc : IsClosedSubgroup P.inclusion) (w : V B.S)
    (h : B.IsRootFieldLatticeTranslation hv hH P hj w) :
    B.IsAdjointTorusTranslation hH P hj w := by
  classical
  have hy : ∀ t : P.pinning.base.support, ∃ y : K, y ≠ 0 ∧
      (∀ σ : K ≃ₐ[k] K, P.action σ t = t → σ y = y) ∧
      henselianSeparableAddValuation v hH K y =
        ((eval B.S (simpleRestriction B P hj t) w : ℝ) : WithTop ℝ) := by
    intro t
    let β : roots (T := T_K) (G := G_K) j_K := ⟨simpleChar P t, simpleChar_mem_roots P t⟩
    obtain ⟨n, hn⟩ := h (simpleRestriction B P hj t) (simpleRestriction_mem B P hj t)
      (fun c hc => simpleRestriction_nondivisible B P hj hjc t c hc) β
      (baseChange_simpleRestriction B P hj t).symm
    have hmem : eval B.S (simpleRestriction B P hj t) w ∈
        realValueSet (henselianSeparableAddValuation v hH (rootOrbitField k K P.inclusion β)) := by
      rw [(henselianValueStep_spec hv hH _).2, hn]
      exact ⟨n, rfl⟩
    obtain ⟨y', hy'⟩ := hmem
    refine ⟨(y' : K), ?_, ?_, ?_⟩
    · intro h0
      have hy0 : y' = 0 := Subtype.ext h0
      rw [hy0, AddValuation.map_zero] at hy'
      exact WithTop.top_ne_coe hy'
    · intro σ hσ
      have h2 := y'.2
      rw [mem_rootOrbitField_iff] at h2
      apply h2 σ
      change characterLattice.galoisRepresentation k K P.torus σ (simpleChar P t) =
        simpleChar P t
      rw [galoisRepresentation_simpleChar, hσ]
    · rw [← hy']
      exact henselianSeparableAddValuation_algHom v hH K
        (rootOrbitField k K P.inclusion β).val y'
  choose y hy0 hyfix hyval using hy
  let τ : P.pinning.base.support → (K ≃ₐ[k] K) := fun t => (exists_action_orbitRep P t).choose
  have hτ (t : P.pinning.base.support) : P.action (τ t) (orbitRep P t) = t :=
    (exists_action_orbitRep P t).choose_spec
  let c0 : P.pinning.base.support → K := fun t => τ t (y (orbitRep P t))
  have hc0 (t : P.pinning.base.support) : c0 t ≠ 0 := by
    simp only [c0, ne_eq, map_eq_zero_iff _ (τ t).injective]
    exact hy0 _
  refine ⟨fun t => Units.mk0 (c0 t) (hc0 t), ?_, ?_⟩
  · intro σ t
    simp only [Units.val_mk0, c0]
    rw [orbitRep_action]
    have hτ' : P.action (τ (P.action σ t)) (orbitRep P t) = P.action σ t := by
      have h1 := hτ (P.action σ t)
      rwa [orbitRep_action] at h1
    have hstab : P.action ((τ (P.action σ t))⁻¹ * σ * τ t) (orbitRep P t) = orbitRep P t := by
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ t,
        Equiv.Perm.inv_eq_iff_eq]
      exact hτ'.symm
    have hfix := hyfix (orbitRep P t) _ hstab
    have hg : σ * τ t = τ (P.action σ t) * ((τ (P.action σ t))⁻¹ * σ * τ t) := by group
    calc τ (P.action σ t) (y (orbitRep P t))
        = τ (P.action σ t) (((τ (P.action σ t))⁻¹ * σ * τ t) (y (orbitRep P t))) := by
          rw [hfix]
      _ = (τ (P.action σ t) * ((τ (P.action σ t))⁻¹ * σ * τ t)) (y (orbitRep P t)) := rfl
      _ = (σ * τ t) (y (orbitRep P t)) := by rw [← hg]
      _ = σ (τ t (y (orbitRep P t))) := rfl
  · intro t χ hχ
    rw [eq_simpleRestriction_of_baseChange B P hj hχ]
    simp only [Units.val_mk0, c0]
    rw [henselianSeparableAddValuation_invariant, hyval]
    have h1 := simpleRestriction_action B P hj (τ t) (orbitRep P t)
    rw [hτ t] at h1
    rw [h1]

end Restriction

/-- KP Lemma 6.4.10, second sentence. -/
theorem quasiSplitAdjointTorusLattice : QuasiSplitAdjointTorusLatticeStatement := by
  intro k K _ _ _ _ _ G _ v hv hH B P hj hjc w
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  exact ⟨isRootFieldLatticeTranslation_of_isAdjointTorusTranslation B P hj hv hH w,
    isAdjointTorusTranslation_of_isRootFieldLatticeTranslation B P hj hv hH hjc w⟩

end QuasiSplitAdjointTorusLattice

end Langlands.Geometry.Building
