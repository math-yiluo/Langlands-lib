import Langlands.LinearAlgebra.ReciprocalRangeBoundary
import Langlands.Representation.Archimedean.RealSmoothClosedRangeComparison
import Langlands.Representation.Archimedean.RealSmoothNilpotentComparison

/-! # Closed sums from a reciprocal smooth quotient -/

noncomputable section

open Set Topology
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors RealSmoothCompactFiniteMap

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {n : ℕ} {E F B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

local notation "I" => matrixModel ℝ n
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "O" => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] M
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "KF" R:max => smoothKFinite ℝ n R
local notation:max "κ" R:max => smoothKFiniteRepresentation ℝ n R

variable {R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)}
  {S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F)}
  {A : Langlands.GeneralLinear n ℝ →* (B →L[ℂ] B)}
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

private abbrev equivariant (T : D R →L[ℂ] D S) : Prop :=
  ∀ g x, T (representation I R g x) = representation I S g (T x)

omit [CompleteSpace F] in
private theorem quotient_endomorphism (Q : D R →L[ℂ] D S) (s : D R →L[ℂ] D R)
    (hQo : IsOpenMap Q) (hQs : Function.Surjective Q) (hQG : equivariant Q) (hsG : equivariant s)
    (hKer : ∀ x, Q x = 0 → Q (s x) = 0) :
    ∃ d : D S →L[ℂ] D S, equivariant d ∧ ∀ x, d (Q x) = Q (s x) := by
  let Qs := Q.toLinearMap.comp s.toLinearMap
  let e := Q.toLinearMap.quotKerEquivOfSurjective hQs
  have hKer' : Q.toLinearMap.ker ≤ Qs.ker := fun x hx => hKer x (LinearMap.mem_ker.mp hx)
  let d₀ := (Q.toLinearMap.ker.liftQ Qs hKer').comp e.symm.toLinearMap
  have hd (x : D R) : d₀ (Q x) = Q (s x) := by
    have he : e.symm (Q x) = Submodule.Quotient.mk x :=
      LinearMap.quotKerEquivOfSurjective_symm_apply _ hQs x
    change (Q.toLinearMap.ker.liftQ Qs hKer') (e.symm (Q x)) = _
    rw [he, Submodule.liftQ_apply]
    rfl
  have hEq : (d₀ : D S → D S) ∘ Q = (Q : D R → D S) ∘ s := funext hd
  let d : D S →L[ℂ] D S := ⟨d₀, (hQo.isQuotientMap Q.continuous hQs).continuous_iff.mpr
    (hEq.symm ▸ Q.continuous.comp s.continuous)⟩
  refine ⟨d, ?_, hd⟩
  intro g y
  obtain ⟨x, rfl⟩ := hQs y
  change d₀ (representation I S g (Q x)) = representation I S g (d₀ (Q x))
  rw [← hQG, hd, hsG, hQG, hd]

/-- An equivariant nilpotent endomorphism has closed smooth range if stable
subspaces of its compact-finite kernel have admissibility and smooth comparison. -/
def RealSmoothNilpotentClosedRangeStatement (d : D S →L[ℂ] D S) (hS : IsContinuousRepresentation S)
    (hDG : equivariant d) : Prop :=
  have := ‹CompleteSpace F›;
  let s := compactFiniteMap d (fun k x => hDG (Unitary.toUnits k) x)
  let ψ := RealSmoothGK.lieAction n S hS
  IsNilpotent d.toLinearMap →
    (∀ (W : Submodule ℂ (KF S)) (hW : IsGKSubmodule (κ S) ψ W), W ≤ s.ker →
      let σ : Representation ℂ O W := (⟨W, hW.1⟩ : Subrepresentation (κ S)).toRepresentation
      IsAdmissibleGKModule (K := ↥O) (V := ↥W) σ ∧
        RealSmoothComparison.{u, u, u} (n := n) (V := ↥W) σ (BGChase.restrictLie ψ W hW.2)) →
    IsClosed (Set.range d)

set_option maxHeartbeats 1100000 in
theorem realSmoothNilpotentClosedRange (d : D S →L[ℂ] D S) (hS : IsContinuousRepresentation S)
    (hDG : equivariant d) : RealSmoothNilpotentClosedRangeStatement d hS hDG := by
  intro hn hBase
  obtain ⟨j, hj⟩ := hn
  let s := compactFiniteMap d (fun k x => hDG (Unitary.toUnits k) x)
  let ψ := RealSmoothGK.lieAction n S hS
  have hsK := compactFiniteMap_compact d (fun k x => hDG (Unitary.toUnits k) x)
  have hsL := realSmoothCompactFiniteMap_lie hS hS d hDG
  have hpow (i : ℕ) (x : KF S) : ((s ^ i) x).val = (d.toLinearMap ^ i) x.val := by
    induction i with
    | zero => rfl
    | succ i hi =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change d (((s ^ i) x).val) = d ((d.toLinearMap ^ i) x.val)
      rw [hi]
  have hsN : IsNilpotent s := by
    refine ⟨j, LinearMap.ext fun x => Subtype.ext ?_⟩
    change ((s ^ j) x).val = 0
    rw [hpow, hj, LinearMap.zero_apply]
  have hSGK := RealSmoothGK.isRealGKModule n S hS
  have hComp := realSmoothNilpotentComparison hSGK s hsK hsL hsN hBase
  let topStable : IsGKSubmodule (κ S) ψ (⊤ : Submodule ℂ (KF S)) :=
    ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
  let sTop := (⟨⊤, topStable.1⟩ : Subrepresentation (κ S)).toRepresentation
  let e : (⊤ : Submodule ℂ (KF S)) ≃ₗ[ℂ] KF S := Submodule.topEquiv
  have ha : IsAdmissibleGKModule (κ S) := (hComp ⊤ topStable).1.of_injective
    (e.symm.toLinearMap.intertwiningMap_of_isIntertwiningMap (κ S) sTop (fun _ _ => rfl)) e.symm.injective
  have hker := isGKSubmodule_ker_of_intertwine hsK hsL
  have hRange : IsGKSubmodule (κ S) ψ s.range := by
    rw [← Submodule.map_top]
    exact isGKSubmodule_map_of_intertwine hsK hsL topStable
  apply realSmoothClosedRangeComparison hSGK ha hS hS (KF S).subtype (Submodule.range_subtype _)
    (RealSmoothGK.isSmoothGKIntertwiner n S hS) d hDG s.ker hker
  · intro v
    change d v = 0 ↔ s v = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · exact realSmoothComparison_quotKer_of_range s hsK hsL (hComp s.range hRange).2

private abbrev subquotientsCompare (U : Submodule ℂ V) : Prop :=
  ∀ (J : Type u) [AddCommGroup J] [Module ℂ J]
    (η : Representation ℂ O J) (θ : L →ₗ⁅ℂ⁆ Module.End ℂ J),
    IsRealGKModule n η θ → IsAdmissibleGKModule η → IsIrreducibleGKModule η θ →
    (∃ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W) (q : W →ₗ[ℂ] J),
      W ≤ U ∧ IsGKSubquotientMap η θ hW q) → RealSmoothComparison.{u, u, u} η θ

set_option maxHeartbeats 1800000 in
private theorem nilpotentClosedRange_of_boundary
    (hS : IsContinuousRepresentation S) (d : D S →L[ℂ] D S) (hd : equivariant d)
    (hn : IsNilpotent d.toLinearMap)
    (e : V ≃ₗ[ℂ] KF A) (he : IsSmoothGKIntertwiner ℝ n A ρ π ((KF A).subtype.comp e.toLinearMap))
    (hadm : IsAdmissibleGKModule ρ) (hlt : WellFoundedLT (GKStableSubspaces ρ π))
    (hgt : WellFoundedGT (GKStableSubspaces ρ π)) (U : Submodule ℂ V)
    (boundary : d.toLinearMap.ker →ₗ[ℂ] D A) (hBi : Function.Injective boundary)
    (hBK : ∀ (k : O) (z : d.toLinearMap.ker) (hz : representation I S (Unitary.toUnits k) z.val ∈ d.toLinearMap.ker),
      boundary ⟨_, hz⟩ = representation I A (Unitary.toUnits k) (boundary z))
    (hBL : ∀ X (z : d.toLinearMap.ker) (hz : operator I S X z.val ∈ d.toLinearMap.ker),
      boundary ⟨_, hz⟩ = operator I A X (boundary z))
    (hInto : ∀ z v, (e v : D A) = boundary z → v ∈ U)
    (hSmall : subquotientsCompare (ρ := ρ) (π := π) U) : IsClosed (Set.range d) := by
  let ψ := RealSmoothGK.lieAction n S hS
  have hSGK := RealSmoothGK.isRealGKModule n S hS
  apply realSmoothNilpotentClosedRange d hS hd hn
  intro Z hZ hZle
  let _ : AddCommGroup (↥Z) := Z.addCommGroup
  let _ : Module ℂ (↥Z) := Z.module
  let σ : Representation ℂ O Z := (⟨Z, hZ.1⟩ : Subrepresentation (κ S)).toRepresentation
  let τZ : L →ₗ⁅ℂ⁆ Module.End ℂ Z := BGChase.restrictLie ψ Z hZ.2
  let inclusion : σ.IntertwiningMap (κ S) :=
    Z.subtype.intertwiningMap_of_isIntertwiningMap σ (κ S) (fun _ _ => rfl)
  have hZGK : IsRealGKModule n σ τZ := hSGK.of_injective (ρ := σ) (π := τZ) inclusion
    (show Function.Injective inclusion from Subtype.val_injective) (by intro X z; rfl)
  let j₀ := (KF S).subtype.comp Z.subtype
  let j := j₀.codRestrict d.toLinearMap.ker (fun z =>
    congrArg Subtype.val (LinearMap.mem_ker.mp (hZle z.property)))
  have hji : Function.Injective j := by
    intro v w heq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : d.toLinearMap.ker => z.val) heq
  let b := boundary.comp j
  have hb : IsSmoothGKIntertwiner ℝ n A σ τZ b := by
    constructor
    · intro k z
      exact hBK k (j z) (j (σ k z)).property
    · intro X z
      have hX : (j (τZ (1 ⊗ₜ X) z)).val = operator I S X (j z).val :=
        RealSmoothGK.lieAction_one_tmul n S hS X z.val
      have hXm := hX ▸ (j (τZ (1 ⊗ₜ X) z)).property
      exact (congrArg boundary (Subtype.ext hX)).trans (hBL X (j z) hXm)
  let bK := b.intertwiningMap_of_isIntertwiningMap σ ((representation I A).comp Unitary.toUnits) hb.1
  let b₀ := b.codRestrict (KF A) (fun z => (hZGK.1 z).map bK)
  let f := e.symm.toLinearMap.comp b₀
  have hf (z : Z) : (e (f z) : D A) = b z := congrArg Subtype.val (e.apply_symm_apply (b₀ z))
  have hfi : Function.Injective f := by
    intro x y h
    apply hji
    apply hBi
    change b x = b y
    rw [← hf x, ← hf y, h]
  have hfK (k : O) (z : Z) : f (σ k z) = ρ k (f z) := by
    apply e.injective
    apply Subtype.ext
    change (e (f (σ k z)) : D A) = (e (ρ k (f z)) : D A)
    rw [hf, hb.1]
    exact (congrArg (representation I A (Unitary.toUnits k)) (hf z).symm).trans (he.1 k (f z)).symm
  have hfL : ∀ (X : L) (z : Z), f (τZ X z) = π X (f z) := by
    apply gkLie_map_of_one_tmul
    intro Y w
    apply e.injective
    apply Subtype.ext
    change (e (f (τZ (1 ⊗ₜ Y) w)) : D A) = (e (π (1 ⊗ₜ Y) (f w)) : D A)
    rw [hf, hb.2]
    exact (congrArg (operator I A Y) (hf w).symm).trans (he.2 Y (f w)).symm
  have hfr : f.range ≤ U := by
    rintro _ ⟨z, rfl⟩
    exact hInto (j z) (f z) (hf z)
  have ha : IsAdmissibleGKModule (K := ↥O) (V := ↥Z) σ := hadm.of_injective
    (f.intertwiningMap_of_isIntertwiningMap σ ρ hfK) hfi
  refine ⟨ha, realSmoothComparison_of_injective hZGK ha f hfi hfK hfL hlt hgt ?_⟩
  intro J _ _ η θ hJ haJ hiJ ⟨Y, hY, q, hYf, hq⟩
  exact hSmall J η θ hJ haJ hiJ ⟨Y, hY, q, hYf.trans hfr, hq⟩

/-- For a closed equivariant image and a compatible nilpotent shift, the sum
with the shift range is closed when the boundary takes values in an algebraic
submodule all of whose irreducible subquotients have smooth comparison. -/
def RealSmoothReciprocalQuotientStatement : Prop :=
  have := ‹CompleteSpace F›;
  IsContinuousRepresentation R → IsContinuousRepresentation S → IsContinuousRepresentation A →
  IsAdmissibleGKModule ρ → WellFoundedLT (GKStableSubspaces ρ π) → WellFoundedGT (GKStableSubspaces ρ π) →
  ∀ (e : V ≃ₗ[ℂ] KF A), IsSmoothGKIntertwiner ℝ n A ρ π ((KF A).subtype.comp e.toLinearMap) →
    ∀ (T : D R →L[ℂ] D S) (sR : D R →L[ℂ] D R) (sS : D S →L[ℂ] D S) (p : D R →L[ℂ] D A),
      equivariant T → equivariant sS → equivariant p →
      IsClosed (Set.range T) → IsNilpotent sS.toLinearMap → (∀ x, T (sR x) = sS (T x)) →
      p.toLinearMap.ker = sR.toLinearMap.range → T.toLinearMap.ker ≤ sR.toLinearMap.range →
      sS.toLinearMap.ker ≤ T.toLinearMap.range →
      ∀ (U : Submodule ℂ V),
        (∀ x y v, T x = sS y → (e v : D A) = p x → v ∈ U) →
        subquotientsCompare (ρ := ρ) (π := π) U →
        IsClosed (↑(T.toLinearMap.range ⊔ sS.toLinearMap.range) : Set (D S))

set_option maxHeartbeats 3400000 in
theorem realSmoothReciprocalQuotient :
    RealSmoothReciprocalQuotientStatement (R := R) (S := S) (A := A) (ρ := ρ) (π := π) := by
  intro hR hS hA hadm hlt hgt e he T sR sS p hTG hSG hpG hTc hn hcomm hpker hker₁ hker₂ U hInto hSmall
  let W := T.toLinearMap.range
  have hW (g : G) (v : D S) (hv : v ∈ W) : representation I S g v ∈ W := by
    obtain ⟨x, rfl⟩ := hv
    exact ⟨representation I R g x, hTG g x⟩
  obtain ⟨hC, Q, hQs, hQo, hQker, hQG, _⟩ := smoothInvariantQuotient S hS W hTc hW
  let C := banachQuotientRepresentation S (smoothNormClosure S W) (smoothNormClosure_invariant S W hW)
  obtain ⟨d, hDG, hd⟩ := quotient_endomorphism Q sS hQo hQs hQG hSG (by
    intro y hy
    have hym : y ∈ Q.toLinearMap.ker := hy
    obtain ⟨x, hx⟩ : y ∈ W := hQker ▸ hym
    change T x = y at hx
    rw [← hx, ← hcomm]
    exact LinearMap.mem_ker.mp (hQker.symm ▸ T.toLinearMap.mem_range_self (sR x)))
  obtain ⟨boundary, hBi, hB⟩ := Langlands.LinearAlgebra.reciprocalRangeBoundary
    T.toLinearMap p.toLinearMap Q.toLinearMap sR.toLinearMap sS.toLinearMap d.toLinearMap
    hQs hQker hpker hcomm (fun x => (hd x).symm) hker₁ hker₂
  let U₀ := d.toLinearMap.ker
  have lift (z : U₀) : ∃ x y, Q y = z.val ∧ T x = sS y := by
    obtain ⟨y, hy⟩ := hQs z.val
    have hz : Q (sS y) = 0 := by rw [← hd, hy]; exact z.property
    obtain ⟨x, hx⟩ : sS y ∈ W := hQker ▸ (show sS y ∈ Q.toLinearMap.ker from hz)
    exact ⟨x, y, hy, hx⟩
  have hBmap (a : Module.End ℂ (D R)) (b : Module.End ℂ (D S)) (c : Module.End ℂ (D C))
      (a₀ : Module.End ℂ (D A))
      (ha : ∀ x, T (a x) = b (T x)) (hb : ∀ y, sS (b y) = b (sS y))
      (hc : ∀ y, Q (b y) = c (Q y)) (ha₀ : ∀ x, p (a x) = a₀ (p x))
      (z : U₀) (hz : c z.val ∈ U₀) : boundary ⟨c z.val, hz⟩ = a₀ (boundary z) := by
    obtain ⟨x, y, hy, hxy⟩ := lift z
    have h₁ : T (a x) = sS (b y) := by rw [ha, hxy, hb]
    have h₂ : Q (b y) = c z.val := by rw [hc, hy]
    have m₀ : Q y ∈ U₀ := hy.symm ▸ z.property
    have m₁ : Q (b y) ∈ U₀ := h₂.symm ▸ hz
    have e₀ : (⟨Q y, m₀⟩ : U₀) = z := Subtype.ext hy
    have e₁ : (⟨Q (b y), m₁⟩ : U₀) = ⟨c z.val, hz⟩ := Subtype.ext h₂
    calc
      boundary ⟨c z.val, hz⟩ = boundary ⟨Q (b y), m₁⟩ := congrArg boundary e₁.symm
      _ = p (a x) := hB (a x) (b y) h₁ m₁
      _ = a₀ (p x) := ha₀ x
      _ = a₀ (boundary z) := congrArg a₀ ((hB x y hxy m₀).symm.trans (congrArg boundary e₀))
  have hn₀ : IsNilpotent d.toLinearMap := by
    obtain ⟨j, hj⟩ := hn
    have hp (i : ℕ) (x : D S) : (d.toLinearMap ^ i) (Q x) = Q ((sS.toLinearMap ^ i) x) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        exact hd _
    refine ⟨j, LinearMap.ext fun z => ?_⟩
    obtain ⟨x, rfl⟩ := hQs z
    rw [hp, hj, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  have hClosedD : IsClosed (Set.range d) := by
    apply nilpotentClosedRange_of_boundary hC d hDG hn₀ e he hadm hlt hgt U boundary hBi _ _ _ hSmall
    · intro k z hz
      let g := Unitary.toUnits k
      exact hBmap (representation I R g) (representation I S g) (representation I C g)
        (representation I A g) (hTG g) (hSG g) (hQG g) (hpG g) z hz
    · intro X z hz
      exact hBmap (operator I R X) (operator I S X) (operator I C X) (operator I A X)
        (smoothUnitsIntertwinerLie M E F R S hR hS T hTG X)
        (smoothUnitsIntertwinerLie M F F S S hS hS sS hSG X)
        (smoothUnitsIntertwinerLie M F _ S C hS hC Q hQG X)
        (smoothUnitsIntertwinerLie M E B R A hR hA p hpG X) z hz
    · intro z v hv
      obtain ⟨x, y, hy, hxy⟩ := lift z
      have hz : (⟨Q y, hy.symm ▸ z.property⟩ : U₀) = z := Subtype.ext hy
      exact hInto x y v hxy (hv.trans ((congrArg boundary hz.symm).trans (hB x y hxy _)))
  have hSum : (↑(W ⊔ sS.toLinearMap.range) : Set (D S)) = Q ⁻¹' Set.range d := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, z, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨Q x, ?_⟩
      have hw₀ : Q w = 0 := LinearMap.mem_ker.mp (hQker.symm ▸ hw)
      rw [map_add, hw₀, zero_add, hd]
      rfl
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := hQs z
      have hx : y - sS x ∈ Q.toLinearMap.ker := by
        change Q (y - sS x) = 0
        rw [map_sub, ← hd, hz, sub_self]
      exact Submodule.mem_sup.mpr ⟨y - sS x, hQker ▸ hx, sS x, ⟨x, rfl⟩, sub_add_cancel _ _⟩
  change IsClosed (↑(W ⊔ sS.toLinearMap.range) : Set (D S))
  rw [hSum]
  exact hClosedD.preimage Q.continuous

end Langlands.Archimedean
