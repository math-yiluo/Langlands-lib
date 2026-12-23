import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.Endoscopy.Classification.BlockStrings
import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Parameter.ParityUniqueness
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Endoscopy.Parameter.GlobalGL

/-! # Weil and special linear coordinates for the irreducible block catalogue -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered CoTempered.PacketCoordinates Matrix
open Langlands.Weil.FiniteIndexRestrictionSemisimplicity
open scoped Classical
universe u v w i g r o l

/-- Keep the parity convention on the whole tower, also at the empty unitary row. -/
def Index.blockSign {Q : Type*} : Index Q → ℂ
  | .oddSO _ => -1
  | .unitary _ n => (-1 : ℂ) ^ (n + 1)
  | _ => 1

theorem Index.unitary_blockSign {Q : Type*} (E : Q) (n : ℕ) (hn : n ≠ 0) :
    (Index.unitary E n).blockSign = (-1 : ℂ) ^ (n - 1) := by
  rw [blockSign, show n + 1 = n - 1 + 2 by omega, pow_add]
  norm_num

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

/-- An identification with the conjugate contragredient, allowing the degrees
of the two chosen models to be only propositionally equal. -/
def DualModels {U : Type*} [Group U] {m n : ℕ} (D : ConjugationData U)
    (P : U →* ComplexGL m) (Q : U →* ComplexGL n) : Prop :=
  ∃ (R : U →* ComplexGL m), (⟨n,Q⟩ : Σ k, U →* ComplexGL k) = ⟨m,R⟩ ∧
    ∃ A : ComplexGL m, ∀ z, A.val * (R z).val = (((P (D.c z))⁻¹).val)ᵀ * A.val

namespace DualModels
variable {U : Type*} [Group U] {m n : ℕ} {D : ConjugationData U}
    {P : U →* ComplexGL m} {Q : U →* ComplexGL n}

theorem dim (h : DualModels D P Q) : n = m :=
  congrArg Sigma.fst h.choose_spec.1

theorem trace_eq (h : DualModels D P Q) (z : U) :
    trace (Q z).val = trace (P (D.c z)⁻¹).val := by
  obtain ⟨R, e, A, hA⟩ := h
  obtain ⟨rfl, hR⟩ := Sigma.mk.inj e
  cases eq_of_heq hR
  rw [← trace_units_conj A, hA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

theorem self (h : DualModels D P P) : IsConjugateSelfDual D P := by
  obtain ⟨R, e, h⟩ := h
  exact (eq_of_heq (Sigma.mk.inj e).2).symm ▸ h

end DualModels

/-- An irreducible block is given in common coordinates as a bounded Weil
representation tensored with two symmetric powers, in Deligne and Arthur order.
The full catalogue is independent of the classical rank. -/
structure TensorCatalog (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) extends B.BlockModels ρ where
  common : ∀ G G' h h' w w', ground G w = ground G' w' ↔ weil G h w = weil G' h' w'
  T : Type w
  rank : T → ℕ+
  τ : ∀ t, V →* ComplexGL (rank t)
  continuous : ∀ t, Continuous (τ t)
  bounded : ∀ t, BoundedOnWeil (τ t)
  simple : ∀ t, (matrixObject (τ t)).IsIrreducible
  shape : B.C.Block ≃ T × ℕ+ × ℕ+
  ldim : ∀ b, B.C.lDim b = (rank (shape b).1 : ℕ) * ((shape b).2.1 : ℕ)
  adim : ∀ b, B.C.arthurDim b = ((shape b).2.2 : ℕ)
  tensor : ∀ b, ∃ e : (Fin (rank (shape b).1) × Fin (shape b).2.1) × Fin (shape b).2.2 ≃
      Fin (B.C.dim b), ∀ w d a j k,
    ((ρ b).val ((w,d),a)).val (e j) (e k) =
      (τ (shape b).1 w).val j.1.1 k.1.1 * GlobalGL.arthurEntry (shape b).2.1 d j.1.2 k.1.2 *
        GlobalGL.arthurEntry (shape b).2.2 a j.2 k.2
  irreducible : ∀ G h b, (matrixObject (B.block G h b).val).IsIrreducible
  dual : ∀ G h b, DualModels (familyConj G) (B.block G h b).val (B.block G h (B.C.dualConj b)).val
  good : ∀ (x : Key K) b, B.C.goodType (B.P x).group b ↔
    HasParity (familyConj x.G) (B.block x.G x.field_eq b).val x.G.blockSign

namespace TensorCatalog
variable (M : B.TensorCatalog ρ)

/-- The ordinary character of the algebraic irreducible of degree `n`. -/
def slTrace (n : ℕ+) (a : SL₂) : ℂ := ∑ j : Fin n, GlobalGL.arthurEntry n a j j

theorem tensor_trace (b : B.C.Block) (w : V) (d a : SL₂) :
    trace ((ρ b).val ((w,d),a)).val = trace (M.τ (M.shape b).1 w).val *
      slTrace (M.shape b).2.1 d * slTrace (M.shape b).2.2 a := by
  obtain ⟨e, he⟩ := M.tensor b
  rw [trace, ← e.sum_comp]
  simp only [diag_apply, he, Fintype.sum_prod_type, slTrace, trace, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

def exchange : Equiv.Perm B.C.Block :=
  M.shape.trans ((Equiv.prodCongr (Equiv.refl M.T) (Equiv.prodComm ℕ+ ℕ+)).trans M.shape.symm)

theorem shape_exchange (b : B.C.Block) :
    M.shape (M.exchange b) = ((M.shape b).1, (M.shape b).2.2, (M.shape b).2.1) := by
  simp [exchange]
  rfl

theorem exchange_twice : Function.Involutive M.exchange := by
  intro b
  apply M.shape.injective
  rw [M.shape_exchange, M.shape_exchange]

theorem exchange_dim (b : B.C.Block) : B.C.dim (M.exchange b) = B.C.dim b := by
  simp only [ECR.Catalog.dim, M.ldim, M.adim, M.shape_exchange]
  exact mul_right_comm _ _ _

theorem exchange_trace (G : Index (Quadratic W)) (h : G.extension = K)
    (b : B.C.Block) (w : G.Weil) (d a : SL₂) :
    trace ((B.block G h (M.exchange b)).val ((w,d),a)).val =
      trace ((B.block G h b).val ((w,a),d)).val := by
  obtain ⟨v, rfl⟩ := (M.weil G h).symm.surjective w
  rw [M.toBlockModels.trace, M.toBlockModels.trace, M.tensor_trace, M.tensor_trace,
    M.shape_exchange]
  exact mul_right_comm _ _ _

private theorem simple_ss {U : Type*} [Group U] {n : ℕ} (P : U →* ComplexGL n)
    (h : (matrixObject P).IsIrreducible) : (matrixObject P).IsSemisimple := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp h
  exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    inferInstance

private theorem parity_trace {U : Type*} [Group U] {m n : ℕ} (D : ConjugationData U)
    (P : U →* ComplexGL m) (Q : U →* ComplexGL n) (hp : (matrixObject P).IsSemisimple)
    (hq : (matrixObject Q).IsSemisimple) (ht : ∀ z, trace (P z).val = trace (Q z).val)
    (ε : ℂ) : HasParity D P ε ↔ HasParity D Q ε := by
  have hc : (matrixObject P).representation.character = (matrixObject Q).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (P z).val) = LinearMap.trace ℂ _ (toLin' (Q z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, ht]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hp hq hc
  exact ⟨HasParity.pull e.symm, HasParity.pull e⟩

private theorem swap_sign (G : Index (Quadratic W)) (n : ℕ)
    (P : ARep nonarchimedean G.Weil n) (ε : ℂ) (hp : HasParity (familyConj G) P.val ε) :
    HasParity (familyConj G) (swapRep P).val ε := by
  cases G <;> obtain ⟨hs, A, ⟨hn, hi⟩, ha⟩ := hp <;>
    refine ⟨hs, A, ⟨hn, ?_⟩, ha⟩ <;> rintro ⟨⟨w,d⟩,a⟩ x y <;> exact hi ((w,a),d) x y

theorem exchangesAt (x : Key K) : ExchangesAt B x M.exchange := by
  refine ⟨M.exchange_trace x.G x.field_eq, ?_⟩
  intro b hb
  rw [M.good] at hb ⊢
  let P := B.block x.G x.field_eq b
  have hr : Set.range (matrixObject (swapRep P).val).representation =
      Set.range (matrixObject P.val).representation := by
    ext v
    constructor <;> rintro ⟨⟨⟨w,d⟩,a⟩,rfl⟩ <;> exact ⟨((w,a),d),rfl⟩
  have hss := (isSemisimpleRepresentation_iff_of_range_eq _ _ hr).mpr
    (simple_ss _ (M.irreducible _ _ b))
  exact (parity_trace _ _ _ (simple_ss _ (M.irreducible _ _ (M.exchange b))) hss
    (fun z => M.exchange_trace _ _ b z.1.1 z.1.2 z.2) _).mpr (swap_sign _ _ _ _ hb)

theorem compatible : GroundCompatible M.toBlockModels :=
  fun _ _ => M.common _ _ _ _

theorem exists_interchange (A : PacketCoordinates B) (tw : B.CommonTwist ρ)
    (hp : ∀ z, B.Presents z) :
    ∃ F : B.BlockInterchange, F.op = M.exchange ∧ ∀ (y : Key K) (d : B.Swap y),
      SwapComponent M.exchange d → ∃ J : d.Blocks, J.Carries F :=
  M.toBlockModels.exists_interchange starCatalog swapLabels A M.compatible tw hp
    M.exchange M.exchangesAt

include M

theorem self_iff (A : PacketCoordinates B) (x : Key K) (b : B.C.Block) :
    B.C.dualConj b = b ↔ IsConjugateSelfDual (familyConj x.G) (B.block x.G x.field_eq b).val := by
  constructor
  · intro e
    have h := M.dual x.G x.field_eq b
    rw [e] at h
    exact h.self
  · intro h
    apply ((starCatalog A M.toBlockModels M.compatible).2 x).injective
    funext z
    exact ((M.dual x.G x.field_eq b).trace_eq z).trans
      (DualModels.trace_eq ⟨_, rfl, h⟩ z).symm

theorem good_fixed (A : PacketCoordinates B) (x : Key K) (b : B.C.Block)
    (h : B.C.goodType (B.P x).group b) : B.C.dualConj b = b := by
  obtain ⟨_, f, hf, _⟩ := (M.good x b).mp h
  exact (M.self_iff A x b).mpr ((conjugateDualityPairing _ _ _ _).mpr ⟨f,hf⟩)

private theorem in_chart (G : Index (Quadratic W)) (e : G.extension = K)
    (b : B.C.Block) (w : G.Weil) (d a : SL₂) :
    trace ((B.block G e b).val ((w,d),a)).val =
      trace ((ρ b).val ((M.weil G e w,d),a)).val := by
  simpa only [MulEquiv.symm_apply_apply] using M.toBlockModels.trace G e b (M.weil G e w) d a

theorem trace_ground (G H : Index (Quadratic W)) (e : G.extension = K) (f : H.extension = K)
    (b : B.C.Block) (w : G.Weil) (v : H.Weil) (hw : ground G w = ground H v) (d a : SL₂) :
    trace ((B.block G e b).val ((w,d),a)).val =
      trace ((B.block H f b).val ((v,d),a)).val := by
  rw [M.in_chart, M.in_chart H, (M.common G H e f w v).mp hw]

private theorem parity_rank (G H : Index (Quadratic W)) (e : G.extension = K) (f : H.extension = K)
    (hs : G.SameFamily H) (hd : G.degree % 2 = H.degree % 2) (b : B.C.Block) :
    HasParity (familyConj G) (B.block G e b).val G.blockSign ↔
      HasParity (familyConj H) (B.block H f b).val H.blockSign := by
  have he : G.blockSign = H.blockSign := by
    cases G <;> cases H <;> simp only [Index.SameFamily] at hs
    all_goals try rfl
    simp only [Index.degree] at hd
    simp only [Index.blockSign, pow_succ]
    rw [neg_one_pow_eq_pow_mod_two, hd, ← neg_one_pow_eq_pow_mod_two]
  rw [he]
  have ht := M.trace_ground G H e f b
  have hp := simple_ss _ (M.irreducible G e b)
  have hq := simple_ss _ (M.irreducible H f b)
  cases G <;> cases H <;> simp only [Index.SameFamily] at hs
  all_goals
    subst_vars
    exact parity_trace _ _ _ hp hq (fun z => ht z.1.1 z.1.1 rfl z.1.2 z.2) _

theorem catalogConditions (A : PacketCoordinates B) : CatalogConditions B := by
  constructor
  · intro G e
    rw [linearIndependent_iff']
    intro S c hc
    apply linearIndependent_iff'.mp ((starCatalog A M.toBlockModels M.compatible).2 A.base) S c
    funext ⟨⟨w,d⟩,a⟩
    have h := congrFun hc (((M.weil G e).symm (M.weil A.base.G A.base.field_eq w),d),a)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h ⊢
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    rw [M.in_chart, M.toBlockModels.trace]
  · intro G e k b z
    have ht := M.trace_ground (enlarge G k) G ((enlarge_field G k).trans e) e b
    cases G <;> exact ht z.1.1 z.1.1 rfl z.1.2 z.2
  · intro G e b hb
    have h := M.dual G e b
    rw [hb] at h
    exact h.self
  · intro x y hs hd b
    rw [M.good, M.good]
    exact M.parity_rank _ _ _ _ hs hd b

omit M
open Langlands.Weil.Local
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p}

private def rowOfPositive {n d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hn : n = d * m)
    (τ : localWeilGroup F →* ComplexGL d) (hc : Continuous τ)
    (hs : (matrixObject τ).IsIrreducible) (hb : BoundedOnWeil τ) : WeilRow F n := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ d =>
    cases m with
    | zero => exact False.elim (by omega)
    | succ m =>
      refine ⟨d, m, (Nat.mul_comm _ _).trans hn.symm, τ, ?_, hs, hb⟩
      let X := Fin (d+1) → ℂ
      let _ := moduleTopology ℂ (Module.End ℂ X)
      let _ := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ X)
      let _ : IsModuleTopology ℂ (Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :=
        inferInstanceAs (IsModuleTopology ℂ (Fin (d+1) → Fin (d+1) → ℂ))
      exact (IsModuleTopology.continuous_of_linearMap
        (Matrix.toLinAlgEquiv' (n := Fin (d+1)) (R := ℂ)).toLinearMap).comp
          (Units.continuous_val.comp hc)

/-- The Weil constituent and the Deligne length of the block, before adding
the Arthur string. -/
def weilRow {σ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}
    (C : B.TensorCatalog σ) (b : B.C.Block) : WeilRow F (B.C.lDim b) :=
  rowOfPositive (C.rank (C.shape b).1).pos (C.shape b).2.1.pos (C.ldim b)
    (C.τ _) (C.continuous _) (C.simple _) (C.bounded _)

end TensorCatalog
end PacketTable
end Langlands.Endoscopy.Classification
