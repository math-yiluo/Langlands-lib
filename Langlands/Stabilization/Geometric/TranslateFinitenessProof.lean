import Langlands.Stabilization.Geometric.TranslateFinitenessLocal
import Langlands.Stabilization.Geometric.TranslateFinitenessArith
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Stabilization.Geometric.RationalTorusFibreProof

/-! # Proof: finitely many central translates of the unipotent set meet a compact set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace TranslateFiniteness

section Helpers

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix commuting with a unipotent matrix has the same trace after multiplication by it. -/
theorem trace_mul_unipotent {L : Type*} [Field L] (A U : Matrix n n L) (hc : Commute A U)
    (hU : IsNilpotent (U - 1)) : (A * U).trace = A.trace := by
  have h : A * U = A + A * (U - 1) := by rw [mul_sub, mul_one, add_sub_cancel]
  have hn : IsNilpotent (A * (U - 1)) :=
    (hc.sub_right (Commute.one_right A)).isNilpotent_mul_left hU
  rw [h, Matrix.trace_add, (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero, add_zero]

variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]

/-- Matrices of a representation depend continuously on the rational points of a component. -/
theorem continuous_rationalMatrix_component (D : Component K)
    (ρ : MatrixRepresentation D.G n) :
    @Continuous D.points (Matrix n n K) D.pointTopology _
      (fun x => (ρ.rationalMatrix x : Matrix n n K)) := by
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  let := D.pointTopology
  exact continuous_pi fun a => continuous_pi fun b => ρ.continuous_rationalMatrix_entry a b

/-- The powers of the matrix of a bounded point lie in a compact set. -/
theorem exists_compact_pow (D : Component K) (ρ : MatrixRepresentation D.G n) {x : D.points}
    (hx : D.IsBoundedPoint x) :
    ∃ S : Set (Matrix n n K), IsCompact S ∧ ∀ k : ℕ, (ρ.rationalMatrix x : Matrix n n K) ^ k ∈ S := by
  let := D.pointTopology
  obtain ⟨s, hs, hxs⟩ := hx
  refine ⟨(fun y : D.points => (ρ.rationalMatrix y : Matrix n n K)) '' s,
    hs.image (continuous_rationalMatrix_component D ρ), fun k => ⟨x ^ k, ?_, ?_⟩⟩
  · simpa using hxs k
  · simp only [map_pow, Units.val_pow_eq_pow_val]

end Helpers

section Places

variable {F : Type u} [Field F] [NumberField F] {n : Type} [Fintype n] [DecidableEq n]

/-- At a finite place, a rational matrix whose image is the matrix of a bounded point has
integral trace. -/
theorem valuation_trace_le_one (v : FinitePlace F) {D : Component (AtPlace F (.inr v))}
    (ρ : MatrixRepresentation D.G n) {x : D.points} (hx : D.IsBoundedPoint x) (A : GL n F)
    (hA : ρ.rationalMatrix x =
      Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F (.inr v))) A) :
    v.valuation F (A : Matrix n n F).trace ≤ 1 := by
  obtain ⟨S, hS, hpow⟩ := exists_compact_pow D ρ hx
  rw [hA] at hpow
  let B : Matrix n n (AtPlace F (.inr v)) :=
    (Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F (.inr v))) A : GL n _)
  have h := valued_trace_le_one v (A := B) (S := S) hS hpow
  have h3 : Valued.v (algebraMap F (FiniteCompletion F v) (A : Matrix n n F).trace) ≤ 1 := by
    rw [AddMonoidHom.map_trace]
    exact h
  rwa [valued_algebraMap_completion] at h3

/-- At an infinite place, a rational matrix whose image is the matrix of a bounded point has
trace of absolute value at most its size. -/
theorem infinitePlace_trace_le_card (w : InfinitePlace F) {D : Component (AtPlace F (.inl w))}
    (ρ : MatrixRepresentation D.G n) {x : D.points} (hx : D.IsBoundedPoint x) (A : GL n F)
    (hA : ρ.rationalMatrix x =
      Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F (.inl w))) A) :
    w (A : Matrix n n F).trace ≤ Fintype.card n := by
  obtain ⟨S, hS, hpow⟩ := exists_compact_pow D ρ hx
  rw [hA] at hpow
  let B : Matrix n n (AtPlace F (.inl w)) :=
    (Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F (.inl w))) A : GL n _)
  have h := norm_trace_le_card_of_compact w (A := B) (S := S) hS hpow
  have h3 : ‖algebraMap F w.Completion (A : Matrix n n F).trace‖ ≤ Fintype.card n := by
    rw [AddMonoidHom.map_trace]
    exact h
  rwa [norm_algebraMap_completion] at h3

end Places

end TranslateFiniteness

open TranslateFiniteness

set_option maxHeartbeats 600000 in
/-- Finitely many central translates of the unipotent set modulo the central torus meet a
compact set. -/
theorem translateFiniteness (F : Type u) [Field F] [NumberField F]
    (G : GlobalKGroup F) (C : GlobalCentre G) (Z : GlobalCentralTorus G)
    (V : Finset (Place F)) (j : G.Indices V) (K : Set (G.ComponentPoints V j)) :
    TranslateFinitenessStatement F G C Z V j K := by
  classical
  obtain ⟨i, rfl⟩ := G.onto V j
  change TranslateFinitenessStatement F G C Z V (G.indices V i) K
  unfold TranslateFinitenessStatement
  let instV : ∀ v : V, TopologicalSpace ((G.localGroup v.val).component (G.indices V i v)).points :=
    fun v => ((G.localGroup v.val).component (G.indices V i v)).pointTopology
  intro hK
  -- A representation of the global component with kernel the central torus.
  obtain ⟨N, σ, hσZ, hσker⟩ := exists_rep_kernel (G.component i).reductive (Z.embed i)
    (Z.closed i) (Z.central i) Z.induced.isTorus.isRelativeTorus.isMultiplicativeType
  have hCmt : IsMultiplicativeType C.Z.toGrp :=
    centerMultiplicativeType F (G.component i).G C.Z.toGrp (C.embed i) (G.component i).reductive
      ⟨C.closed i, (C.represents i).2⟩
  let M : rationalPoints C.Z.toGrp →* GL (Fin N) F := σ.rationalMatrix.comp (C.onPoints i)
  let Γ := C.boundedOutside V
  -- Its localizations.
  let σv : ∀ v : Place F, MatrixRepresentation
      ((G.localGroup v).component ((G.localization v).index i)).G (Fin N) :=
    fun v => localRep ((G.localization v).component i) σ
  have hA : ∀ (v : Place F) (z : rationalPoints C.Z.toGrp),
      (σv v).rationalMatrix (C.atComponent v ((G.localization v).index i) z) =
        Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F v)) (M z) := fun v z => by
    rw [C.atComponent_index]
    exact localRep_onPoints _ σ _
  -- The same localizations at the places of `V`, on the tuple of components.
  let σw : ∀ w : V, MatrixRepresentation
      ((G.localGroup w.val).component (G.indices V i w)).G (Fin N) := fun w => σv w.val
  have hAw : ∀ (w : V) (z : rationalPoints C.Z.toGrp),
      (σw w).rationalMatrix (C.atIndices V (G.indices V i) z w) =
        Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F w.val)) (M z) :=
    fun w z => hA w.val z
  have hB : ∀ (w : V) (t : Z.Points V),
      (σw w).rationalMatrix (Z.embedAt V (G.indices V i) t w) = 1 :=
    fun w t => localRep_eq_one _ σ (Z.embed i) _ (Z.identify w.val) (Z.localizes w.val i) hσZ (t w)
  have hD : ∀ (w : V) (z : rationalPoints C.Z.toGrp)
      (y : ((G.localGroup w.val).component (G.indices V i w)).points),
      Commute ((σw w).rationalMatrix (C.atIndices V (G.indices V i) z w) :
        Matrix (Fin N) (Fin N) (AtPlace F w.val)) ((σw w).rationalMatrix y) :=
    fun w z y => (((C.localCentre w.val).commute_onPoints _ (C.rationalAt w.val z) y).map _).units_val
  have hcont : ∀ w : V, @Continuous (((G.localGroup w.val).component (G.indices V i w)).points)
      (Matrix (Fin N) (Fin N) (AtPlace F w.val)) (instV w) _
      (fun x => ((σw w).rationalMatrix x : Matrix (Fin N) (Fin N) (AtPlace F w.val))) :=
    fun w => continuous_rationalMatrix_component _ (σw w)
  -- The relevant central elements.
  let R : Set (rationalPoints C.Z.toGrp) := {z | z ∈ Γ ∧ ∃ (t : Z.Points V)
    (u : G.ComponentPoints V (G.indices V i)),
      (∀ v : V, ((G.localGroup v.val).component (G.indices V i v)).Unipotent (u v)) ∧
      Z.embedAt V (G.indices V i) t * C.atIndices V (G.indices V i) z * u ∈ K}
  have hcomm : ∀ z ∈ Γ, ∀ y ∈ Γ, Commute (M z : Matrix (Fin N) (Fin N) F) (M y) :=
    fun z _ y _ => ((C.commute_onPoints i z (C.onPoints i y)).map σ.rationalMatrix).units_val
  have hss : ∀ z ∈ Γ, Lie.IsGeometricallySemisimpleMatrix (M z : Matrix (Fin N) (Fin N) F) := by
    intro z _
    have h := isGeometricallySemisimple_rationalMatrix hCmt (σ.restrict (C.embed i)) z
    rwa [JordanComponents.rationalMatrix_restrict] at h
  have htr : ∀ y ∈ Γ, {x : F | ∃ z ∈ R, (M (y * z) : Matrix (Fin N) (Fin N) F).trace = x}.Finite := by
    intro y hy
    let ψ : ∀ w : V, G.ComponentPoints V (G.indices V i) → AtPlace F w.val := fun w x =>
      ((Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F w.val)) (M y) :
          Matrix (Fin N) (Fin N) (AtPlace F w.val)) *
        ((σw w).rationalMatrix (x w) : Matrix (Fin N) (Fin N) (AtPlace F w.val))).trace
    let E : ∀ v : Place F, Set (AtPlace F v) := fun v =>
      if hv : v ∈ V then ψ ⟨v, hv⟩ '' K else ∅
    have hψ : ∀ w : V, Continuous (ψ w) := by
      intro w
      have := AtPlace.isTopologicalRing F w.val
      exact (continuous_const.matrix_mul ((hcont w).comp (continuous_apply w))).matrix_trace
    have hmem : ∀ (w : V) (z : rationalPoints C.Z.toGrp), z ∈ R →
        algebraMap F (AtPlace F w.val) (M (y * z) : Matrix (Fin N) (Fin N) F).trace ∈ ψ w '' K := by
      rintro w z ⟨_, t, u, hu, hK'⟩
      refine ⟨_, hK', ?_⟩
      have hx : (σw w).rationalMatrix
          ((Z.embedAt V (G.indices V i) t * C.atIndices V (G.indices V i) z * u) w) =
          (σw w).rationalMatrix (C.atIndices V (G.indices V i) z w) *
            (σw w).rationalMatrix (u w) := by
        rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hB w t, one_mul]
      change ((Matrix.GeneralLinearGroup.map (algebraMap F (AtPlace F w.val)) (M y) :
          Matrix (Fin N) (Fin N) (AtPlace F w.val)) *
        ((σw w).rationalMatrix
          ((Z.embedAt V (G.indices V i) t * C.atIndices V (G.indices V i) z * u) w) :
            Matrix (Fin N) (Fin N) (AtPlace F w.val))).trace = _
      rw [hx, ← hAw w y, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← map_mul, ← Pi.mul_apply,
        ← map_mul, trace_mul_unipotent _ _ (hD w (y * z) (u w)) (hu w N (σw w)), hAw w (y * z),
        AddMonoidHom.map_trace]
      rfl
    refine (finite_of_compact_bounds V E ?_ (N : ℝ)).subset ?_
    · intro v hv
      simp only [E, hv, ↓reduceDIte]
      exact hK.image (hψ ⟨v, hv⟩)
    · rintro x ⟨z, hz, rfl⟩
      have hyz : y * z ∈ Γ := mul_mem hy hz.1
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun w hw => ?_⟩
      · simp only [E, hv, ↓reduceDIte]
        exact hmem ⟨v, hv⟩ z hz
      · exact valuation_trace_le_one v (σv (.inr v)) (hyz (.inr v) hv _) (M (y * z))
          (hA (.inr v) (y * z))
      · have h := infinitePlace_trace_le_card w (σv (.inl w)) (hyz (.inl w) hw _) (M (y * z))
          (hA (.inl w) (y * z))
        simpa using h
  have hfin := finite_image_of_finite_traces Γ M hcomm hss R (fun z hz => hz.1) htr
  -- Choose one representative for each matrix.
  have hrep : ∀ A ∈ (fun z => (M z : Matrix (Fin N) (Fin N) F)) '' R,
      ∃ z ∈ R, (M z : Matrix (Fin N) (Fin N) F) = A := fun A hA => hA
  choose! rep hrepR hrepM using hrep
  refine ⟨hfin.toFinset.image rep, ?_⟩
  intro z hzΓ hz
  have hzR : z ∈ R := ⟨hzΓ, hz⟩
  have hAz : (M z : Matrix (Fin N) (Fin N) F) ∈ (fun z => (M z : Matrix (Fin N) (Fin N) F)) '' R :=
    ⟨z, hzR, rfl⟩
  refine ⟨rep (M z), Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hAz), ?_⟩
  set w := rep (M z) with hw
  have hMw : M w = M z := Units.ext (hrepM _ hAz)
  -- `z w⁻¹` lies in the central torus.
  have hker : σ.rationalMatrix (C.onPoints i (z * w⁻¹)) = 1 := by
    change M (z * w⁻¹) = 1
    rw [map_mul, map_inv, hMw, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hσker _ hker
  refine ⟨Z.rationalAt V y, ?_⟩
  rw [GlobalCentralTorus.embedAt_rationalAt, C.atIndices_indices, C.atIndices_indices, hy, ← map_mul, ← map_mul,
    inv_mul_cancel_right]
end Langlands.Stabilization.Geometric
