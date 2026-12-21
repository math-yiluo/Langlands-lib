import Langlands.Endoscopy.CoTempered.StarShape
import Langlands.Endoscopy.Parameter.LClassOperations
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-! # From packet characters to the multiset of twists -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Matrix
open scoped Classical
universe u g r i o w t v k

namespace StarShape
variable {W : Type w} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {N : ℕ} {m : W → ℕ}

private theorem conjugate (A B : LRep nonarchimedean (weilSubgroup F E) N)
    (h : ∀ t, trace (A.val t).val = trace (B.val t).val) :
    ∃ g : ComplexGL N, ∀ t, g.val * (A.val t).val = (B.val t).val * g.val := by
  have hs := (completeReducibility F E N).1
  have hc : (matrixObject A.val).representation.character =
      (matrixObject B.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (toLin' (A.val t).val) = LinearMap.trace ℂ _ (toLin' (B.val t).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (hs A) (hs B) hc
  let L : LinearMap.GeneralLinearGroup ℂ (Fin N → ℂ) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let R : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ) := toLinAlgEquiv'
  refine ⟨Units.map R.symm.toMonoidHom L, fun t => ?_⟩
  change R.symm L.val * _ = _ * R.symm L.val
  apply R.injective
  rw [map_mul, map_mul, R.apply_symm_apply]
  exact e.isIntertwining' t

private def weights (φ : Multiset (W × ℕ)) : Multiset (W × ℤ) :=
  φ.bind fun z => (Finset.univ : Finset (Fin z.2)).val.map fun i : Fin z.2 =>
    (z.1, (z.2 : ℤ) - 1 - 2 * (i : ℕ))

private theorem weightStrings (φ : Multiset (W × ℕ)) :
    initialStrings φ = (weights φ).map (fun z => (z.1,z.2,1)) := by
  simp only [initialStrings, weights, Multiset.map_bind, Multiset.map_map, Function.comp_def]

private theorem weightSize (φ : Multiset (W × ℕ)) (m : W → ℕ) :
    ((weights φ).map fun z => m z.1).sum = (φ.map fun z => m z.1 * z.2).sum := by
  rw [weights, Multiset.map_bind, Multiset.sum_bind]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.sum_replicate,
    Finset.card_val, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_comm _ _

private theorem enumerate {α : Type*} (s : Multiset α) :
    ∃ (n : ℕ) (a : Fin n → α), s = Finset.univ.val.map a := by
  refine ⟨s.toList.length, s.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private theorem twistMatrix {h : ℕ} (A : LRep nonarchimedean (weilSubgroup F E) h)
    (ha : ∀ d : SL₂, A.val (1,d) = 1) (c : ℤ) (t : weilSubgroup F E × SL₂) :
    ((twistL ((artinNorm F E).halfCharacter ^ c) A).val t).val =
      ((artinNorm F E).half t.1 : ℂ) ^ c • (A.val (t.1,1)).val := by
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ t.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ht : A.val t = A.val (t.1,1) := by
    calc
      _ = A.val ((t.1,1) * (1,t.2)) := by simp
      _ = _ := by rw [map_mul, ha, mul_one]
  change (GeneralLinearGroup.scalar (Fin h) (ev ((artinNorm F E).halfCharacter ^ c)) *
    A.val t).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, ht, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem traceReindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) : trace (reindex e e A) = trace A :=
  e.symm.sum_comp (fun i => A i i)

private theorem lengthOne (t : SL₂) (i j : Fin ((1 : ℕ+) : ℕ)) :
    GlobalGL.arthurEntry 1 t i j = 1 := by
  change Fin 1 at i j
  fin_cases i
  fin_cases j
  simp [GlobalGL.arthurEntry]

private theorem blocks {n : ℕ} {h : Fin n → ℕ}
    (A : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i))
    (ha : ∀ i (d : SL₂), (A i).val (1,d) = 1) (c : Fin n → ℤ)
    (t : weilSubgroup F E × SL₂) (e : (Σ i, Fin (h i)) ≃ Fin N) :
    reindex e e (blockDiagonal' fun i =>
      ((twistL ((artinNorm F E).halfCharacter ^ c i) (A i)).val t).val) =
    let e' : (Σ i, Fin (h i) × Fin 1) ≃ Fin N :=
      (Equiv.sigmaCongrRight fun i => Equiv.prodUnique (Fin (h i)) (Fin 1)).trans e
    reindex e' e' (blockFamily F E A c (fun _ => 1) t) := by
  dsimp only
  ext x y
  let f : (Σ i, Fin (h i)) → (Σ i, Fin (h i) × Fin 1) :=
    fun z => ⟨z.1,z.2,default⟩
  change blockDiagonal' (fun i =>
    ((twistL ((artinNorm F E).halfCharacter ^ c i) (A i)).val t).val)
    (e.symm x) (e.symm y) = blockDiagonal' (fun i => blockEntry F E (A i) (c i) 1 t)
      (f (e.symm x)) (f (e.symm y))
  generalize e.symm x = X
  generalize e.symm y = Y
  obtain ⟨i,a⟩ := X
  obtain ⟨j,b⟩ := Y
  dsimp only [f]
  by_cases hij : i = j
  · subst j
    erw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, twistMatrix _ (ha i)]
    change ((artinNorm F E).half t.1 : ℂ) ^ c i * ((A i).val (t.1,1)).val a b =
      ((A i).val (t.1,1)).val a b * ((artinNorm F E).half t.1 : ℂ) ^ c i *
        GlobalGL.arthurEntry 1 t.2 default default
    rw [lengthOne, mul_one, mul_comm]
  · erw [blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal'_apply_ne _ _ _ hij]

private theorem shapeOfTrace (sumL : DirectSumLStatement.{u})
    (χ : LRep nonarchimedean (weilSubgroup F E) N)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (hρ : ∀ b (d : SL₂), (ρ b).val (1,d) = 1)
    (φ : Multiset (W × ℕ)) (hsize : (φ.map fun z => m z.1 * z.2).sum = N)
    (ht : ∀ t : weilSubgroup F E × SL₂, trace (χ.val t).val =
      ((weights φ).map fun z => ((artinNorm F E).half t.1 : ℂ) ^ z.2 *
        trace ((ρ z.1).val (t.1,1)).val).sum) :
    InitialFamilyShape F E χ ρ (initialStrings φ) := by
  obtain ⟨n,a,h⟩ := enumerate (weights φ)
  have sz := (weightSize φ m).trans hsize
  rw [h, Multiset.map_map] at sz
  let b : Fin n → W := fun i => (a i).1
  let c : Fin n → ℤ := fun i => (a i).2
  have card : Fintype.card (Σ i, Fin (m (b i))) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact sz
  let e := Fintype.equivOfCardEq card
  let Y := fun i => twistL ((artinNorm F E).halfCharacter ^ c i) (ρ (b i))
  obtain ⟨Φ,hΦ⟩ := sumL Y e
  have tr : ∀ t, trace (χ.val t).val = trace (Φ.val t).val := by
    intro t
    rw [ht, h, Multiset.map_map, hΦ, traceReindex, trace_blockDiagonal']
    change (∑ i, ((artinNorm F E).half t.1 : ℂ) ^ c i *
      trace ((ρ (b i)).val (t.1,1)).val) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Y
    rw [twistMatrix _ (hρ (b i)), trace_smul, smul_eq_mul]
  obtain ⟨g,hg⟩ := conjugate χ Φ tr
  refine ⟨n,b,c,fun _ => 1,(Equiv.sigmaCongrRight fun i =>
    Equiv.prodUnique (Fin (m (b i))) (Fin 1)).trans e, g, ?_, ?_⟩
  · rw [weightStrings, h, Multiset.map_map]
    rfl
  · intro t
    rw [hg, hΦ]
    exact congrArg (· * g.val) (blocks (fun i => ρ (b i)) (fun i => hρ (b i)) c t e)

private theorem blockTrace {h n : ℕ+} (A : WeilArthurBlock F E h n)
    (ha : ∀ d : SL₂, A.φ.val (1,d) = 1) (w : weilSubgroup F E) (d : SL₂) :
    trace (A.A.val ((w,d),(artinNorm F E).diagonal w)).val =
      ∑ i : Fin n, ((artinNorm F E).half w : ℂ) ^ ((n.val : ℤ) - 1 - 2 * (i : ℕ)) *
        trace (A.φ.val (w,1)).val := by
  have ht : A.φ.val (w,d) = A.φ.val (w,1) := by
    calc
      _ = A.φ.val ((w,1) * (1,d)) := by simp
      _ = _ := by rw [map_mul, ha, mul_one]
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hw (i : Fin n) : ((artinNorm F E).arthurWeight n i w : ℂ) =
      ((artinNorm F E).half w : ℂ) ^ ((n.val : ℤ) - 1 - 2 * (i : ℕ)) := by
    change (ev ((artinNorm F E).halfCharacter ^ ((n.val : ℤ) - 1 - 2 * (i : ℕ))) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  unfold Matrix.trace
  rw [← Equiv.sum_comp (@finProdFinEquiv h.val n.val), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (A.tensor (w,d) ((artinNorm F E).diagonal w) a a i i).trans ?_
  rw [arthurEntry_diagonal, ite_eq_left rfl, hw, ht, mul_comm]
  rfl

private theorem traceMatch {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    trace a.val = trace b.val := by
  calc
    _ = trace (g⁻¹ * (b * g)).val := by rw [← h, inv_mul_cancel_left]
    _ = trace ((b * g) * g⁻¹).val := Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_inv_cancel_right]

end StarShape

open StarShape

theorem starShape : StarShapeStatement.{u,g,r,i,o,w,t,v,k} := by
  intro sumL V _ _ K B x p W X T U pres ρ triv agrees
  apply shapeOfTrace sumL _ ρ triv X.φ₀ X.degree
  rintro ⟨v,d⟩
  obtain ⟨w, rfl⟩ := T.field₀.move.surjective v
  let a := (artinNorm X.D.factors.F X.D.factors.E).diagonal (T.field₀.move w)
  obtain ⟨ψ,hψ,tr⟩ := T.inducingParam
  obtain ⟨σ,hσ,tσ⟩ := pres.1
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have h : trace (ψ.val ((w,d),a)).val = trace (σ.val ((w,d),a)).val :=
    traceMatch (hg ((w,d),a))
  rw [tr, tσ] at h
  refine h.trans ?_
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, U.good, Multiset.map_zero, zero_add,
    add_zero, U.blocks, ofFamily, weights, Multiset.map_bind, Multiset.sum_bind,
    Multiset.map_map, Function.comp_def]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [U.identifies]
  simp only [agrees]
  exact blockTrace _ (U.trivialDeligne j) (T.field₀.move w) d

end Langlands.Endoscopy.CoTempered
