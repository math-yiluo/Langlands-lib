import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.CoTempered.StandardBlockSum
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.LClassOperations
import Langlands.Endoscopy.Parameter.WeilWeights
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

noncomputable section
namespace Langlands.Endoscopy.CoTempered.InitialOrdinary
open Parameter Parameter.LocalKind StandardParameter Matrix
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u w
variable {W : Type w} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {m : W → ℕ} {N : ℕ}

private def diagonalPlus {G : Type u} [Group G] [TopologicalSpace G]
    (A : GlobalGL.PlusRep nonarchimedean G N) : LRep nonarchimedean G N := by
  refine ⟨A.val.comp ((MonoidHom.id _).prod (MonoidHom.snd G SL₂)),
    A.property.1, A.property.2.1, ?_⟩
  intro i j
  obtain ⟨q, hq⟩ := A.property.2.2 i j
  refine ⟨MvPolynomial.rename Prod.snd q, fun d => ?_⟩
  rw [MvPolynomial.eval_rename]
  have he : entries d ∘ Prod.snd = jointEntries d d := by
    funext ⟨b,x⟩
    cases b <;> rfl
  rw [he]
  exact hq d d

private theorem simOfTrace {N' : ℕ} (A : LRep nonarchimedean (weilSubgroup F E) N)
    (B : LRep nonarchimedean (weilSubgroup F E) N') (h : ∀ t, character A t = character B t) :
    SimConj (fun t => (A.val t).val) (fun t => (B.val t).val) := by
  have he : N = N' := by
    have hh := h 1
    simp [character] at hh
    exact hh
  subst N'
  have hs := (completeReducibility F E N).1
  have hc : (matrixObject A.val).representation.character =
      (matrixObject B.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (toLin' (A.val t).val) = LinearMap.trace ℂ _ (toLin' (B.val t).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h t
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (hs A) (hs B) hc
  let L : LinearMap.GeneralLinearGroup ℂ (Fin N → ℂ) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  let R : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ) := toLinAlgEquiv'
  refine ⟨Equiv.refl _,Units.map R.symm.toMonoidHom L, fun t => ?_⟩
  change R.symm L.val * _ = (B.val t).val * R.symm L.val
  apply R.injective
  rw [map_mul, map_mul, R.apply_symm_apply]
  exact e.isIntertwining' t

variable (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))

private abbrev model (z : W × ℤ × ℕ) : Piece F E :=
  ⟨_, diagonalPlus (GlobalGL.blockRep z.2.2.toPNat'
    (twistL ((artinNorm F E).halfCharacter ^ z.2.1) (ρ z.1)))⟩

private abbrev idx (m : W → ℕ) (z : W × ℤ × ℕ) := Fin (m z.1) × Fin z.2.2.toPNat'.val

private def entry (z : W × ℤ × ℕ) (t : weilSubgroup F E × SL₂) :
    Matrix (idx m z) (idx m z) ℂ := blockEntry F E (ρ z.1) z.2.1 z.2.2.toPNat' t

private theorem twistEntries (A : LRep nonarchimedean (weilSubgroup F E) N)
    (ha : ∀ d : SL₂, A.val (1,d) = 1) (c : ℤ) (t : weilSubgroup F E × SL₂) :
    ((twistL ((artinNorm F E).halfCharacter ^ c) A).val t).val =
      ((artinNorm F E).half t.1 : ℂ) ^ c • (A.val (t.1,1)).val := by
  let ev : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ t.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ht : A.val t = A.val (t.1,1) := by
    rw [show t = (t.1,1) * (1,t.2) by simp, map_mul, ha, mul_one]
    simp
  change (GeneralLinearGroup.scalar (Fin N) (ev ((artinNorm F E).halfCharacter ^ c)) *
    A.val t).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, ht, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

variable (ht : ∀ b (d : SL₂), (ρ b).val (1,d) = 1)
include ht in
private theorem modelConj (z : W × ℤ × ℕ) : SimConj (pieceValue (model ρ z)) (entry ρ z) := by
  refine ⟨finProdFinEquiv,1,fun t => ?_⟩
  rw [Units.val_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  change (tensorGL (((twistL ((artinNorm F E).halfCharacter ^ z.2.1) (ρ z.1)).val t),
    GlobalGL.arthurHom z.2.2.toPNat' t.2)).val i j = _
  rw [tensorGL_apply,twistEntries _ (ht _),Matrix.smul_apply,smul_eq_mul,mul_comm
    (((artinNorm F E).half t.1 : ℂ) ^ z.2.1)]
  rfl

def term (z : W × ℤ × ℕ) (t : weilSubgroup F E × SL₂) : ℂ :=
  trace ((ρ z.1).val (t.1,1)).val * ((artinNorm F E).half t.1 : ℂ) ^ z.2.1 *
    trace (GlobalGL.arthurHom z.2.2.toPNat' t.2).val

include ht in
private theorem modelCharacter (z : W × ℤ × ℕ) (t : weilSubgroup F E × SL₂) :
    character (model ρ z).2 t = term ρ z t := by
  refine ((modelConj ρ ht z).trace_eq t).trans ?_
  unfold term trace
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  rfl

include ht in
theorem shapeOfTrace (hd : DirectSumLStatement.{u})
    (χ : LRep nonarchimedean (weilSubgroup F E) N) (Δ : Multiset (W × ℤ × ℕ))
    (hpos : ∀ z ∈ Δ, 0 < z.2.2)
    (h : ∀ t, character χ t = (Δ.map fun z => term ρ z t).sum) :
    InitialFamilyShape F E χ ρ Δ := by
  obtain ⟨n,Q,hQ⟩ := exists_realizes hd (Δ.map (model ρ))
  have hs : ∀ t, character χ t = character Q t := by
    intro t
    rw [h, hQ.character_eq, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => (modelCharacter ρ ht z t).symm)
  have hp := ((realizes_iff_presents _ _).mp hQ).congr (simOfTrace χ Q hs)
  have hp' : Presents (idx m) (entry ρ) (fun t => (χ.val t).val) (Δ.map id) :=
    Presents.map_of_mem (model ρ) id (fun z _ => modelConj ρ ht z) hp
  rw [Multiset.map_id] at hp'
  obtain ⟨r,v,hv,e,g,hg⟩ := hp'
  refine ⟨r,fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2.toPNat',e,g,?_,hg⟩
  rw [← hv]
  apply Multiset.map_congr rfl
  intro i hi
  have hz := hpos (v i) (hv ▸ Multiset.mem_map_of_mem v hi)
  simp only [PNat.toPNat'_coe hz]

end Langlands.Endoscopy.CoTempered.InitialOrdinary
