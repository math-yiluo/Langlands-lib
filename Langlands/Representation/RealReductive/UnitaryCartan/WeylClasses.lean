import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde
import Langlands.Shimura.Unitary.SignatureEllipticStandardFrame
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Weyl permutations of the unitary compact Cartan -/

noncomputable section

open Function Matrix Langlands.Shimura

namespace Langlands.RealReductive

/-- The factorwise Weyl group of the complex matrix algebra. -/
abbrev UnitaryWeylGroup (ι : Type*) (n : ℕ) := ι → Equiv.Perm (Fin n)

variable {ι : Type*} {n : ℕ}

/-- Precomposition of angle coordinates by the Weyl permutation in each factor. -/
def permuteUnitaryAngles (w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) : TorusAngles ι n :=
  fun a => θ (a.1, w a.1 a.2)

@[simp] theorem permuteUnitaryAngles_one (θ : TorusAngles ι n) :
    permuteUnitaryAngles 1 θ = θ := rfl

@[simp] theorem permuteUnitaryAngles_mul (w v : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) :
    permuteUnitaryAngles v (permuteUnitaryAngles w θ) = permuteUnitaryAngles (w * v) θ := rfl

/-- The Weyl permutations preserving the two signature blocks in every factor. -/
def signatureWeylSubgroup (p : ι → ℕ) : Subgroup (UnitaryWeylGroup ι n) where
  carrier := {w | ∀ i k, (w i k).val < p i ↔ k.val < p i}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {w v} hw hv := fun i k => (hw i (v i k)).trans (hv i k)
  inv_mem' {w} hw := fun i k => by
    change ((w i)⁻¹ k).val < p i ↔ k.val < p i
    simpa using (hw i ((w i)⁻¹ k)).symm

/-- The family of permutation matrices whose columns are read in Weyl order. -/
def unitaryPermutationUnit (w : UnitaryWeylGroup ι n) : (ProductMatrices ι n)ˣ :=
  MulEquiv.piUnits.symm fun i => signaturePermutationUnit (w i)

variable (p : ι → ℕ)

/-- Product unitarity is equivalent to unitarity in each factor. -/
theorem mem_productUnitaryGroup_iff (g : (ProductMatrices ι n)ˣ) :
    g ∈ productUnitaryGroup ι n p ↔
      ∀ i, MulEquiv.piUnits g i ∈ signatureUnitary n (p i) := by
  simp only [productUnitaryGroup, signatureUnitary, AlgebraInvolution.mem_unitary_iff]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- Multiplication by the permutation unit intertwines the two diagonal units. -/
theorem angleUnit_mul_unitaryPermutationUnit (w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) :
    angleUnit ι n θ * unitaryPermutationUnit w =
      unitaryPermutationUnit w * angleUnit ι n (permuteUnitaryAngles w θ) := by
  apply Units.ext
  funext i
  exact diagonal_mul_signaturePermutationUnit (w i) (fun k => circlePoint (θ (i, k)))

/-- Signature-preserving permutation matrices lie in the real unitary group. -/
theorem unitaryPermutationUnit_mem (w : UnitaryWeylGroup ι n)
    (hw : w ∈ signatureWeylSubgroup (n := n) p) :
    unitaryPermutationUnit w ∈ productUnitaryGroup ι n p := by
  rw [mem_productUnitaryGroup_iff]
  intro i
  change signaturePermutationUnit (w i) ∈ signatureUnitary n (p i)
  apply mem_signatureUnitary_of_conjTranspose_mul
  rw [signatureMatrix, signaturePermutationUnit_gram]
  congr 1
  funext k
  exact if_congr (hw i k) rfl rfl

/-- Weyl permutations preserve stable conjugacy. -/
theorem isStablyConjugate_permuteUnitaryAngles (w : UnitaryWeylGroup ι n) (θ : TorusAngles ι n) :
    IsStablyConjugate ι n p (torusPoint ι n p θ)
      (torusPoint ι n p (permuteUnitaryAngles w θ)) := by
  change IsConj (angleUnit ι n θ) (angleUnit ι n (permuteUnitaryAngles w θ))
  apply IsConj.symm
  exact isConj_iff.mpr ⟨unitaryPermutationUnit w,
    mul_inv_eq_iff_eq_mul.mpr (angleUnit_mul_unitaryPermutationUnit w θ).symm⟩

/-- Signature-preserving Weyl permutations preserve real conjugacy. -/
theorem isConj_permuteUnitaryAngles (w : UnitaryWeylGroup ι n)
    (hw : w ∈ signatureWeylSubgroup (n := n) p) (θ : TorusAngles ι n) :
    IsConj (torusPoint ι n p θ) (torusPoint ι n p (permuteUnitaryAngles w θ)) := by
  apply IsConj.symm
  refine isConj_iff.mpr ⟨⟨unitaryPermutationUnit w, unitaryPermutationUnit_mem p w hw⟩,
    mul_inv_eq_iff_eq_mul.mpr ?_⟩
  exact Subtype.ext (angleUnit_mul_unitaryPermutationUnit w θ).symm

/-- Two angle tuples give the same diagonal point exactly when their circle coordinates agree. -/
theorem torusPoint_eq_iff (θ ψ : TorusAngles ι n) :
    torusPoint ι n p θ = torusPoint ι n p ψ ↔
      ∀ i k, circlePoint (θ (i, k)) = circlePoint (ψ (i, k)) := by
  constructor
  · intro h i k
    simpa [unitaryMatrices, torusPoint, angleUnit, angleMatrices] using
      congrArg (fun δ => unitaryMatrices ι n p δ i k k) h
  · intro h
    apply Subtype.ext
    apply Units.ext
    funext i
    exact congrArg Matrix.diagonal (funext (h i))

/-- Stable conjugacy preserves the characteristic polynomial in each factor. -/
theorem IsStablyConjugate.charpoly_eq {γ δ : productUnitaryGroup ι n p}
    (h : IsStablyConjugate ι n p γ δ) (i : ι) :
    (unitaryMatrices ι n p γ i).charpoly = (unitaryMatrices ι n p δ i).charpoly := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let ev : (ProductMatrices ι n)ˣ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    { toFun := fun a => MulEquiv.piUnits a i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he := congrArg ev hg
  simp only [map_mul, map_inv] at he
  have hm := congrArg Units.val he
  change (ev g).val * (ev γ.val).val * (ev g)⁻¹.val = (ev δ.val).val at hm
  change (ev γ.val).val.charpoly = (ev δ.val).val.charpoly
  rw [← hm, Matrix.charpoly_mul_comm, ← mul_assoc, (ev g).inv_mul, one_mul]

/-- The roots of a diagonal characteristic polynomial are the diagonal entries, with multiplicity. -/
theorem roots_charpoly_unitaryDiagonal (d : Fin n → ℂ) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, ← Finset.prod_map_val]
  simpa only [Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

private theorem exists_permutation_of_charpoly_diagonal_eq (d e : Fin n → ℂ)
    (h : (diagonal d).charpoly = (diagonal e).charpoly) :
    ∃ w : Equiv.Perm (Fin n), ∀ k, d (w k) = e k := by
  classical
  have he := congrArg Polynomial.roots h
  simp only [roots_charpoly_unitaryDiagonal] at he
  have hcard (z : ℂ) : Fintype.card {k // e k = z} = Fintype.card {k // d k = z} := by
    have hz := congrArg (Multiset.count z) he.symm
    rw [Fintype.card_of_subtype (Finset.univ.filter fun k => e k = z) (by simp),
      Fintype.card_of_subtype (Finset.univ.filter fun k => d k = z) (by simp)]
    simpa only [Multiset.count_map, ← Finset.filter_val, Finset.card_def, eq_comm (a := z)] using hz
  let E (z : ℂ) : {k // e k = z} ≃ {k // d k = z} := Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

/-- Stable conjugacy of torus points is equality of their circle coordinates up to Weyl permutation. -/
theorem isStablyConjugate_torusPoint_iff (θ ψ : TorusAngles ι n) :
    IsStablyConjugate ι n p (torusPoint ι n p θ) (torusPoint ι n p ψ) ↔
      ∃ w : UnitaryWeylGroup ι n, torusPoint ι n p (permuteUnitaryAngles w θ) = torusPoint ι n p ψ := by
  classical
  constructor
  · intro h
    choose w hw using fun i => exists_permutation_of_charpoly_diagonal_eq
      (fun k => circlePoint (θ (i, k))) (fun k => circlePoint (ψ (i, k))) (h.charpoly_eq p i)
    exact ⟨w, (torusPoint_eq_iff p _ _).mpr hw⟩
  · rintro ⟨w, hw⟩
    exact hw ▸ isStablyConjugate_permuteUnitaryAngles p w θ

/-- On the compact Cartan, regularity is equivalent to nonvanishing of the Vandermonde. -/
theorem isRegularPoint_torusPoint_iff [Fintype ι] (θ : TorusAngles ι n) :
    IsRegularPoint ι n p (torusPoint ι n p θ) ↔ vandermonde ι n θ ≠ 0 := by
  classical
  rw [unitaryVandermonde_ne_zero_iff]
  refine forall_congr' fun i => ?_
  change (diagonal (fun k => circlePoint (θ (i, k)))).charpoly.roots.Nodup ↔ _
  rw [roots_charpoly_unitaryDiagonal, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  simp [Function.Injective, Finset.mem_univ]

section SignedCoordinates

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private def signValue (b : Bool) : ℂ := if b then 1 else -1

private def signedDiagonal (a : Fin n → Bool) : Mat := diagonal fun i => signValue (a i)

private theorem signedDiagonal_signature (r : ℕ) :
    signedDiagonal (fun k : Fin n => decide (k.val < r)) = signatureMatrix n r := by
  unfold signedDiagonal signatureMatrix signValue
  congr 1
  funext k
  by_cases hk : k.val < r <;> simp [hk]

private theorem signedDiagonal_mulVec_of_support (a : Fin n → Bool) {x : Fin n → ℂ}
    (b : Bool) (hx : ∀ i, a i ≠ b → x i = 0) : signedDiagonal a *ᵥ x = signValue b • x := by
  funext i
  rw [signedDiagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hi : a i = b
  · rw [hi]
  · rw [hx i hi, mul_zero, mul_zero]

private theorem signedFiber_card_le {α : Type*} [DecidableEq α] (U : Mat) (a b : Fin n → Bool)
    (d e : Fin n → α) (hgram : Uᴴ * signedDiagonal a * U = signedDiagonal b)
    (hU : ∀ i j, d i ≠ e j → U i j = 0) (t : Bool × α) :
    Fintype.card {j // (b j, e j) = t} ≤ Fintype.card {i // (a i, d i) = t} := by
  classical
  let S := {j // (b j, e j) = t}
  let T := {i // (a i, d i) = t}
  let B : (S → ℂ) →ₗ[ℂ] Fin n → ℂ :=
    { toFun := fun x j => if hj : (b j, e j) = t then x ⟨j, hj⟩ else 0
      map_add' := by
        intro x y
        funext j
        by_cases hj : (b j, e j) = t <;> simp [hj]
      map_smul' := by
        intro s x
        funext j
        by_cases hj : (b j, e j) = t <;> simp [hj] }
  let A : (S → ℂ) →ₗ[ℂ] T → ℂ :=
    (LinearMap.pi fun i : T => LinearMap.proj i.val).comp ((Matrix.toLin' U).comp B)
  have hB (x : S → ℂ) (j : Fin n) (hj : (b j, e j) ≠ t) : B x j = 0 := dite_eq_right hj
  have hA : Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hAx
    by_contra hx
    let X := B x
    let Y := U *ᵥ X
    have hX : X ≠ 0 := by
      intro hz
      apply hx
      funext j
      simpa [X, B, j.property] using congrFun hz j.val
    have hXs : signedDiagonal b *ᵥ X = signValue t.1 • X :=
      signedDiagonal_mulVec_of_support b _ fun j hj =>
        hB x j fun he => hj (congrArg Prod.fst he)
    have hYev (i : Fin n) (hi : d i ≠ t.2) : Y i = 0 := by
      change (∑ j, U i j * X j) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : (b j, e j) = t
      · rw [hU i j (fun he => hi (he.trans (congrArg Prod.snd hj))), zero_mul]
      · change U i j * B x j = 0
        rw [hB x j hj, mul_zero]
    have hYzero (i : Fin n) (hi : a i = t.1) : Y i = 0 := by
      by_cases hd : d i = t.2
      · exact congrFun hAx ⟨i, Prod.ext hi hd⟩
      · exact hYev i hd
    have hYs : signedDiagonal a *ᵥ Y = signValue (!t.1) • Y := by
      apply signedDiagonal_mulVec_of_support a
      intro i hi
      apply hYzero
      cases ht : t.1 <;> cases ha : a i <;> simp_all
    have hnorm := dotProduct_gram_mulVec U (signedDiagonal a) X X
    rw [hgram, hXs, show U *ᵥ X = Y from rfl, hYs, dotProduct_smul, dotProduct_smul] at hnorm
    have hXpos := re_star_dotProduct_self_pos hX
    have hYnonneg : 0 ≤ (star Y ⬝ᵥ Y).re := by
      rw [re_star_dotProduct_self]
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (Y i)
    have hre := congrArg Complex.re hnorm
    cases ht : t.1 <;> simp [ht, signValue, smul_eq_mul] at hre <;> linarith
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hA

private theorem inverse_gram (U : Matˣ) (a b : Fin n → Bool)
    (hgram : U.valᴴ * signedDiagonal a * U.val = signedDiagonal b) :
    U⁻¹.valᴴ * signedDiagonal b * U⁻¹.val = signedDiagonal a := by
  calc
    _ = (U.val * U⁻¹.val)ᴴ * signedDiagonal a * (U.val * U⁻¹.val) := by
      rw [← hgram, conjTranspose_mul]
      simp only [mul_assoc]
    _ = _ := by rw [U.mul_inv, conjTranspose_one, one_mul, mul_one]

private theorem exists_permutation_of_signed_gram {α : Type*} (U : Matˣ) (a b : Fin n → Bool)
    (d e : Fin n → α) (hgram : U.valᴴ * signedDiagonal a * U.val = signedDiagonal b)
    (hU : ∀ i j, d i ≠ e j → U.val i j = 0)
    (hV : ∀ i j, e i ≠ d j → U⁻¹.val i j = 0) :
    ∃ w : Equiv.Perm (Fin n), ∀ k, a (w k) = b k ∧ d (w k) = e k := by
  classical
  let E (t : Bool × α) : {k // (b k, e k) = t} ≃ {k // (a k, d k) = t} :=
    Fintype.equivOfCardEq (Nat.le_antisymm (signedFiber_card_le U.val a b d e hgram hU t)
      (signedFiber_card_le U⁻¹.val b a e d (inverse_gram U a b hgram) hV t))
  refine ⟨Equiv.ofFiberEquiv E, fun k => ?_⟩
  exact Prod.mk.inj (Equiv.ofFiberEquiv_map E k)

private theorem signatureUnitary_gram (r : ℕ) (U : Matˣ) (hU : U ∈ signatureUnitary n r) :
    U.valᴴ * signatureMatrix n r * U.val = signatureMatrix n r := by
  have h := ((signatureAdjoint n r).mem_unitary_iff U).mp hU
  rw [signatureAdjoint_eq] at h
  have h' := mul_eq_one_comm.mp h
  calc
    _ = signatureMatrix n r * ((signatureMatrix n r * U.valᴴ * signatureMatrix n r) * U.val) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, signatureMatrix_sq, one_mul]
    _ = _ := by rw [h', mul_one]

private theorem entry_eq_zero_of_diagonal_intertwining (U : Mat) (d e : Fin n → ℂ)
    (hU : diagonal d * U = U * diagonal e) (i j : Fin n) (h : d i ≠ e j) :
    U i j = 0 := by
  have hij := congrArg (fun M : Mat => M i j) hU
  simp only [diagonal_mul, mul_diagonal, mul_comm (U i j)] at hij
  have hz : (d i - e j) * U i j = 0 := by rw [sub_mul, hij, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

private theorem inverse_diagonal_intertwining (U : Matˣ) (d e : Fin n → ℂ)
    (hU : diagonal d * U.val = U.val * diagonal e) :
    diagonal e * U⁻¹.val = U⁻¹.val * diagonal d := by
  calc
    _ = U⁻¹.val * (U.val * diagonal e) * U⁻¹.val := by rw [← mul_assoc, U.inv_mul, one_mul]
    _ = _ := by
      rw [← hU, mul_assoc U⁻¹.val (diagonal d * U.val) U⁻¹.val,
        mul_assoc (diagonal d), U.mul_inv, mul_one]

private theorem exists_signature_permutation (r : ℕ) (U : Matˣ) (d e : Fin n → ℂ)
    (hgram : U.valᴴ * signatureMatrix n r * U.val = signatureMatrix n r)
    (hU : diagonal d * U.val = U.val * diagonal e) :
    ∃ w : Equiv.Perm (Fin n), ∀ k, ((w k).val < r ↔ k.val < r) ∧ d (w k) = e k := by
  let b (k : Fin n) := decide (k.val < r)
  have hg : U.valᴴ * signedDiagonal b * U.val = signedDiagonal b := by
    dsimp only [b]
    rw [signedDiagonal_signature]
    exact hgram
  obtain ⟨w, hw⟩ := exists_permutation_of_signed_gram U b b d e hg
    (entry_eq_zero_of_diagonal_intertwining _ _ _ hU)
    (entry_eq_zero_of_diagonal_intertwining _ _ _ (inverse_diagonal_intertwining U d e hU))
  exact ⟨w, fun k => ⟨by simpa [b] using (hw k).1, (hw k).2⟩⟩

/-- Reordering a signed orthonormal eigenbasis gives an eigenbasis of the given signature. -/
private theorem exists_signature_diagonalization (r : ℕ) (g : Matˣ)
    (hg : g ∈ signatureUnitary n r) (hreg : g.val.charpoly.roots.Nodup)
    (hell : ∀ z ∈ g.val.charpoly.roots, Complex.normSq z = 1) :
    ∃ (U : Matˣ) (d : Fin n → ℂ), U ∈ signatureUnitary n r ∧
      g.val * U.val = U.val * diagonal d ∧ ∀ k, Complex.normSq (d k) = 1 := by
  have hg1 := ((signatureAdjoint n r).mem_unitary_iff g).mp hg
  have hsep := (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic g.val).ne_zero
    (IsAlgClosed.splits g.val.charpoly)).mp hreg
  have hss : Module.End.IsSemisimple g.val.toLin' := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
    rw [← Matrix.charpoly_toLin']
    exact LinearMap.aeval_self_charpoly _
  obtain ⟨U, d, b, hU, hd, hgram⟩ :=
    exists_signature_orthonormal_eigenbasis r g.val 1 one_ne_zero (by simpa using hg1) hss hell
  let a (k : Fin n) := decide (k.val < r)
  have hUgram : U.valᴴ * signedDiagonal a * U.val = signedDiagonal b := by
    dsimp only [a]
    rw [signedDiagonal_signature]
    exact hgram
  obtain ⟨w, hw⟩ := exists_permutation_of_signed_gram U a b
    (fun _ => ()) (fun _ => ()) hUgram
    (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim)
  have hsign (k : Fin n) : b (w.symm k) = a k := by simpa using (hw (w.symm k)).1.symm
  let P := signaturePermutationUnit w.symm
  have hframe : (U * P).valᴴ * signatureMatrix n r * (U * P).val = signatureMatrix n r := by
    calc
      _ = P.valᴴ * (U.valᴴ * signatureMatrix n r * U.val) * P.val := by
        simp only [Units.val_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by
        rw [hgram, signaturePermutationUnit_gram, ← signedDiagonal_signature]
        congr 1
        funext k
        simp [Function.comp_apply, hsign, signValue, a]
  refine ⟨U * P, d ∘ w.symm, mem_signatureUnitary_of_conjTranspose_mul _ hframe,
    ?_, fun k => hd (w.symm k)⟩
  change g.val * (U.val * P.val) = (U.val * P.val) * diagonal (d ∘ w.symm)
  rw [← mul_assoc, hU, mul_assoc, diagonal_mul_signaturePermutationUnit, ← mul_assoc]

end SignedCoordinates

/-- Real conjugacy of torus points is equality of their circle coordinates up to a
signature-preserving Weyl permutation. -/
theorem isConj_torusPoint_iff (θ ψ : TorusAngles ι n) :
    IsConj (torusPoint ι n p θ) (torusPoint ι n p ψ) ↔
      ∃ w ∈ signatureWeylSubgroup (n := n) p,
        torusPoint ι n p (permuteUnitaryAngles w θ) = torusPoint ι n p ψ := by
  classical
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
    have hintertwine := mul_inv_eq_iff_eq_mul.mp hg
    have hf (i : ι) := exists_signature_permutation (p i) (MulEquiv.piUnits g.val i)
      (fun k => circlePoint (θ (i, k))) (fun k => circlePoint (ψ (i, k)))
      (signatureUnitary_gram _ _ ((mem_productUnitaryGroup_iff p g.val).mp g.property i))
      (congrArg (fun δ => unitaryMatrices ι n p δ i) hintertwine.symm)
    choose w hw using hf
    exact ⟨w, fun i k => (hw i k).1, (torusPoint_eq_iff p _ _).mpr fun i k => (hw i k).2⟩
  · rintro ⟨w, hw, he⟩
    exact he ▸ isConj_permuteUnitaryAngles p w hw θ

/-- Every regular elliptic unitary element is real-conjugate to a diagonal point. -/
theorem exists_isConj_torusPoint {γ : productUnitaryGroup ι n p}
    (hreg : IsRegularPoint ι n p γ) (hell : IsEllipticPoint ι n p γ) :
    ∃ θ : TorusAngles ι n, IsConj γ (torusPoint ι n p θ) := by
  classical
  have hf (i : ι) := exists_signature_diagonalization (p i) (MulEquiv.piUnits γ.val i)
    ((mem_productUnitaryGroup_iff p γ.val).mp γ.property i) (hreg i)
    (fun z hz => by rw [Complex.normSq_eq_norm_sq, hell i z hz, one_pow])
  choose U d hU hd hnorm using hf
  let θ : TorusAngles ι n := fun a => Complex.arg (d a.1 a.2)
  have hcircle (i : ι) (k : Fin n) : circlePoint (θ (i, k)) = d i k := by
    have hsq := hnorm i k
    rw [Complex.normSq_eq_norm_sq] at hsq
    have hn : ‖d i k‖ = 1 := by nlinarith [norm_nonneg (d i k)]
    simpa [circlePoint, θ, hn] using Complex.norm_mul_exp_arg_mul_I (d i k)
  let g : productUnitaryGroup ι n p :=
    ⟨MulEquiv.piUnits.symm U, (mem_productUnitaryGroup_iff p _).mpr (by simpa using hU)⟩
  refine ⟨θ, IsConj.symm (isConj_iff.mpr ⟨g, mul_inv_eq_iff_eq_mul.mpr ?_⟩)⟩
  apply Subtype.ext
  apply Units.ext
  funext i
  change (U i).val * diagonal (fun k => circlePoint (θ (i, k))) =
    unitaryMatrices ι n p γ i * (U i).val
  simp_rw [hcircle]
  exact (hd i).symm

/-- Every regular unitary point stably conjugate to a diagonal point is real-conjugate to
one of its Weyl permutations. -/
theorem exists_isConj_permuteUnitaryAngles {γ : productUnitaryGroup ι n p} {θ : TorusAngles ι n}
    (hreg : IsRegularPoint ι n p γ) (hst : IsStablyConjugate ι n p (torusPoint ι n p θ) γ) :
    ∃ w : UnitaryWeylGroup ι n, IsConj (torusPoint ι n p (permuteUnitaryAngles w θ)) γ := by
  have hell : IsEllipticPoint ι n p γ := by
    intro i z hz
    rw [← hst.charpoly_eq p i] at hz
    change z ∈ (diagonal (fun k : Fin n => circlePoint (θ (i, k)))).charpoly.roots at hz
    rw [roots_charpoly_unitaryDiagonal] at hz
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨ψ, hψ⟩ := exists_isConj_torusPoint p hreg hell
  have hreal : IsStablyConjugate ι n p γ (torusPoint ι n p ψ) :=
    (productUnitaryGroup ι n p).subtype.map_isConj hψ
  obtain ⟨w, hw⟩ := (isStablyConjugate_torusPoint_iff p θ ψ).mp (hst.trans hreal)
  exact ⟨w, hw.symm ▸ hψ.symm⟩

end Langlands.RealReductive
