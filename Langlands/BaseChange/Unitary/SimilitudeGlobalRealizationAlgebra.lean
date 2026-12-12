import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationFields
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Shimura.Unitary.DivisionFromBrauerOrder
import Langlands.Shimura.Unitary.RealMatrixChart
import Langlands.Shimura.Unitary.UnitaryLocalProfileRealization

/-!
# The definite division algebra for the global realization

The prescribed split Brauer residues give division above one finite place. Complete splitting
in the cyclic field at that place allows an embedding after scalar extension into the same
local division algebra. Degree one is realized by the quadratic center itself.
-/

noncomputable section

open _root_.Algebra
open NumberField hiding FinitePlace
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura Langlands.Shimura.FiniteUnitary Langlands.TraceFormula
open Langlands.ClassFieldTheory.Local
open scoped BigOperators FiniteExtension TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k M : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  {B : Type} [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n : ℕ} (hn : 0 < n) (vD vP : FinitePlace k)

/-- The algebra and involution conditions attached to the division and parity places. -/
structure DefiniteUnitaryDivisionProfile where
  involution : SecondKindInvolution k M B
  central : Algebra.IsCentral M B
  simple : IsSimpleRing B
  finite : FiniteDimensional M B
  degree : Module.finrank M B = n ^ 2
  division : ∀ x : B, x ≠ 0 → IsUnit x
  definite : ∀ τ : k →+* ℝ, HasSignature involution τ n n
  quasiSplitAway : ∀ v : FinitePlace k, v ≠ vD → v ≠ vP → IsQuasiSplitAt involution n v
  divisionAtPlace : IsDivisionAbove (K := M) (A := B) vD
  divisionResidues : HasSplitBrauerResidue k M B hn vD 1
  parityResidue : ∀ h : 2 ∣ n, ∃ a : ZMod n, (a = 0 ∨ a = 1) ∧
    ZMod.castHom h (ZMod 2) a = 1 + ((Module.finrank ℚ k * (n / 2) : ℕ) : ZMod 2) ∧
    HasSplitBrauerResidue k M B hn vP a

/-- The fixed dimension over the totally real field gives the required finite basis. -/
def DefiniteUnitaryDivisionProfile.basis (D : DefiniteUnitaryDivisionProfile (M := M)
    (B := B) hn vD vP) : Module.Basis (Fin (2 * n ^ 2)) k B := by
  let : FiniteDimensional M B := D.finite
  let : FiniteDimensional k B := Module.Finite.trans M B
  have hdim : Module.finrank k B = 2 * n ^ 2 := by
    rw [← Module.finrank_mul_finrank k M B, IsQuadraticExtension.finrank_eq_two, D.degree]
  exact (Module.finBasis k B).reindex (finCongr hdim)

private def parityResidue : ZMod n :=
  if ((Module.finrank ℚ k * (n / 2) : ℕ) : ZMod 2) = 0 then 1 else 0

omit [IsTotallyReal k] in
private theorem parityResidue_eq_zero_or_one :
    parityResidue (k := k) (n := n) = 0 ∨ parityResidue (k := k) (n := n) = 1 := by
  unfold parityResidue
  split <;> simp

omit [IsTotallyReal k] in
private theorem cast_parityResidue (h : 2 ∣ n) :
    ZMod.castHom h (ZMod 2) (parityResidue (k := k) (n := n)) =
      1 + ((Module.finrank ℚ k * (n / 2) : ℕ) : ZMod 2) := by
  unfold parityResidue
  generalize ((Module.finrank ℚ k * (n / 2) : ℕ) : ZMod 2) = x
  fin_cases x <;> simp <;> decide

private def rankOneInvolution : SecondKindInvolution k M M where
  involution := centerInvolution k M
  onCenter _ := rfl

private theorem rankOne_definite (τ : k →+* ℝ) :
    HasSignature (rankOneInvolution (k := k) (M := M)) τ 1 1 := by
  let : Algebra k ℝ := τ.toAlgebra
  let e := Brauer.matrixOneEquiv (K := ℝ) ℂ
  refine ⟨le_rfl, (realCenterEquiv τ).trans e.symm, fun x => e.injective ?_⟩
  change realCenterEquiv τ ((centerInvolution k M).baseChange ℝ x) =
    e (signatureAdjoint 1 1 (e.symm (realCenterEquiv τ x)))
  rw [realCenterEquiv_conjugation, signatureAdjoint_self_apply]
  rfl

private theorem rankOne_quasiSplit (v : FinitePlace k) :
    IsQuasiSplitAt (rankOneInvolution (k := k) (M := M)) 1 v := by
  classical
  let e := Brauer.matrixOneEquiv (K := FiniteCompletion k v) (LocalCenter k M v)
  have hcenter (z : LocalCenter k M v) : localCenterMap k M M v z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul s m => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hgram : maxWittGram (LocalCenter k M v) 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  refine ⟨e.symm, fun z => e.injective ?_, fun x => e.injective ?_⟩
  · rw [e.apply_symm_apply, hcenter]
    change z = (Matrix.scalar (Fin 1) z) 0 0
    simp
  · change localConjugation k M v x =
      e (maxWittAdjoint (localConjugation k M v) 1 (e.symm x))
    rw [maxWittAdjoint_formula, hgram, one_mul, mul_one]
    rfl

omit [IsTotallyComplex M] in
private theorem rankOne_divisionAt (q : FinitePlace M) : IsDivisionAt M M q := by
  let e := Algebra.TensorProduct.rid M (FiniteCompletion M q) (FiniteCompletion M q)
  intro x hx
  have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  simpa only [AlgEquiv.symm_apply_apply] using (isUnit_iff_ne_zero.mpr hx').map e.symm

private theorem rankOne_residue (hs : IsSplitPlace k M vD) :
    HasSplitBrauerResidue k M M (show 0 < 1 by decide) vD 1 := by
  classical
  refine ⟨hs, placeAbove M vD, fun q => ?_⟩
  refine ⟨Brauer.groundField (FiniteCompletion M q.val),
    ⟨Algebra.TensorProduct.rid M (FiniteCompletion M q.val) (FiniteCompletion M q.val)⟩, ?_⟩
  rw [Brauer.classOf_groundField, map_zero]
  rw [show (if q = placeAbove M vD then (1 : ZMod 1) else -1) = 0 from Subsingleton.elim _ _,
    map_zero]
  rfl

/-- The definite profile exists, with the ground CM field supplying the degree-one case. -/
theorem exists_definiteUnitaryDivisionProfile (hDP : vD ≠ vP)
    (hsD : IsSplitPlace k M vD) (hsP : IsSplitPlace k M vP) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (_ : Algebra M B) (_ : IsScalarTower k M B),
      Nonempty (DefiniteUnitaryDivisionProfile (M := M) (B := B) hn vD vP) := by
  classical
  by_cases hn₁ : n = 1
  · subst n
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨rankOneInvolution, inferInstance, inferInstance, inferInstance, by simp,
        fun x hx => isUnit_iff_ne_zero.mpr hx, rankOne_definite, fun v _ _ => rankOne_quasiSplit v,
        fun q _ => rankOne_divisionAt q, rankOne_residue vD hsD, fun h => by omega⟩⟩
  have hn' : 1 < n := by omega
  let S : Finset (FinitePlace k) := {vD, vP}
  let d : S := ⟨vD, by simp [S]⟩
  let p : S := ⟨vP, by simp [S]⟩
  let a (v : S) : ZMod n := if v.val = vD then 1 else parityResidue (k := k)
  let q₀ (v : S) : FinitePlacesAbove M v.val := placeAbove M v.val
  have hs (v : S) : IsSplitPlace k M v.val := by
    have hv : v.val ∈ ({vD, vP} : Finset _) := v.property
    rcases Finset.mem_insert.mp hv with hd | hp
    · exact hd ▸ hsD
    · exact Finset.mem_singleton.mp hp ▸ hsP
  have hc : CompatibleUnitaryLocalProfile k a (fun _ => n) := by
    intro h
    have hcard : Fintype.card (k →+* ℝ) = Module.finrank ℚ k :=
      (Fintype.card_congr (TotallyReal.realComplexEmbeddings k)).trans (Embeddings.card k ℂ)
    have hsum : (∑ v : S, ZMod.castHom h (ZMod 2) (a v)) =
        1 + ZMod.castHom h (ZMod 2) (parityResidue (k := k) (n := n)) := by
      let f (v : FinitePlace k) : ZMod 2 :=
        ZMod.castHom h (ZMod 2) (if v = vD then 1 else parityResidue (k := k))
      calc
        _ = ∑ v ∈ S, f v := Finset.sum_coe_sort S f
        _ = _ := by simp [S, f, hDP, hDP.symm, ZMod.cast_one h]
    rw [hsum, hcard, cast_parityResidue (k := k)]
    simp only [Nat.sub_self, Nat.cast_zero, Finset.sum_const_zero, add_zero]
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
  obtain ⟨B, rB, akB, amB, tB, D, hreal, hfinite, hbrauer⟩ :=
    unitaryLocalProfileRealization k M n hn' S hs q₀ a (fun _ => n) (fun _ => le_rfl) hc
  have hD (q : FinitePlacesAbove M vD) :
      HasCompletedBrauerInvariant M B q.val
        (denominatorEquiv n hn (if q = q₀ d then 1 else -1)) := by
    simpa [a, d] using hbrauer d q
  have hP (q : FinitePlacesAbove M vP) :
      HasCompletedBrauerInvariant M B q.val
        (denominatorEquiv n hn (if q = q₀ p then parityResidue (k := k)
          else -parityResidue (k := k))) := by
    simpa [a, p, hDP.symm] using hbrauer p q
  have hdiv : IsDivisionAbove (K := M) (A := B) vD := by
    intro q hq
    obtain ⟨A, ⟨e⟩, he⟩ := hD ⟨q, hq⟩
    apply isDivisionAt_of_brauer_order D q A e
    rw [← (finiteBrauerInvariant M q).addOrderOf_eq (Brauer.classOf A), he]
    change addOrderOf ((denominatorSubgroup n).subtype
      (denominatorEquiv n hn (if (⟨q, hq⟩ : FinitePlacesAbove M vD) = q₀ d then 1 else -1))) = n
    rw [addOrderOf_injective (denominatorSubgroup n).subtype Subtype.val_injective,
      (denominatorEquiv n hn).addOrderOf_eq]
    split <;> simp [ZMod.addOrderOf_one]
  refine ⟨B, rB, akB, amB, tB,
    ⟨D.toSecondKindInvolution, D.central, D.simple, D.finite, D.dimension,
      isDivision_of_isDivisionAbove D vD hdiv, hreal, ?_, hdiv, ⟨hsD, q₀ d, hD⟩, ?_⟩⟩
  · exact fun v hd hp => hfinite v (by simp [S, hd, hp])
  · intro h
    exact ⟨parityResidue (k := k), parityResidue_eq_zero_or_one, cast_parityResidue h,
      hsP, q₀ p, hP⟩

section ScalarExtension

variable {L : Type} [Field L] [Algebra k L] {l : ℕ} {g : L ≃ₐ[k] L}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Reassociate the two scalar extensions, keeping their natural `L`-algebra structures. -/
def unitaryScalarExtensionEquiv : (L ⊗[k] M) ⊗[M] B ≃ₐ[L] L ⊗[k] B := by
  refine (AlgEquiv.ofLinearEquiv (IsPushout.cancelBaseChange k L M (L ⊗[k] M) B).symm ?_ ?_).symm
  · simp [Algebra.TensorProduct.one_def]
  · apply LinearMap.map_mul_of_map_mul_tmul
    simp

omit [NumberField k] [NumberField M] [IsTotallyReal k] [IsTotallyComplex M]
    [IsQuadraticExtension k M] in
@[simp] theorem unitaryScalarExtensionEquiv_symm_tmul (x : L) (y : B) :
    (unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)).symm (x ⊗ₜ[k] y) =
      (x ⊗ₜ[k] (1 : M)) ⊗ₜ[M] y :=
  IsPushout.cancelBaseChange_symm_tmul k L M (L ⊗[k] M) B x y

/-- The extended center acts through reassociation of the two scalar extensions. -/
abbrev unitaryExtendedCenterAlgebra : Algebra (L ⊗[k] M) (L ⊗[k] B) :=
  let e := unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)
  let i := e.toRingHom.comp (algebraMap (L ⊗[k] M) ((L ⊗[k] M) ⊗[M] B))
  i.toAlgebra' fun c x => e.symm.injective (by
    change e.symm (e (algebraMap _ _ c) * x) = e.symm (x * e (algebraMap _ _ c))
    rw [map_mul, map_mul, AlgEquiv.symm_apply_apply, Algebra.commutes])

attribute [local instance] unitaryExtendedCenterAlgebra

omit [NumberField k] [NumberField M] [IsTotallyReal k] [IsTotallyComplex M]
    [IsQuadraticExtension k M] in
@[simp] theorem unitaryExtendedCenterAlgebra_tmul (x : L) (y : M) :
    algebraMap (L ⊗[k] M) (L ⊗[k] B) (x ⊗ₜ[k] y) = x ⊗ₜ[k] algebraMap M B y := by
  let e := unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)
  apply e.symm.injective
  change e.symm (e ((x ⊗ₜ[k] y) ⊗ₜ[M] (1 : B))) = e.symm (x ⊗ₜ[k] algebraMap M B y)
  rw [AlgEquiv.symm_apply_apply, unitaryScalarExtensionEquiv_symm_tmul]
  have h : y • (x ⊗ₜ[k] (1 : M)) = x ⊗ₜ[k] y := by
    change ((1 : L) ⊗ₜ[k] y) * (x ⊗ₜ[k] (1 : M)) = _
    simp
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', h]

omit [NumberField k] [NumberField M] [IsTotallyReal k] [IsTotallyComplex M]
    [IsQuadraticExtension k M] in
/-- The extended center action is compatible with the original action of the new base. -/
theorem unitaryExtendedCenterTower : IsScalarTower L (L ⊗[k] M) (L ⊗[k] B) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change x ⊗ₜ[k] (1 : B) = algebraMap (L ⊗[k] M) (L ⊗[k] B) (x ⊗ₜ[k] (1 : M))
    rw [unitaryExtendedCenterAlgebra_tmul, map_one]

/-- The scalar-extension comparison is linear over the extended center. -/
def unitaryExtendedCenterEquiv : (L ⊗[k] M) ⊗[M] B ≃ₐ[L ⊗[k] M] L ⊗[k] B :=
  AlgEquiv.ofRingEquiv (f :=
    (unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)).toRingEquiv)
    (fun _ => rfl)

omit [IsTotallyReal k] [IsTotallyComplex M] [IsQuadraticExtension k M] in
/-- Division persists when the scalar extension splits at a place of full local index. -/
theorem divisionAfterExtension_of_split (hcm : IsField (L ⊗[k] M)) (hl : 0 < l)
    (hsplit : IsCyclicShiftSplit k L (FiniteCompletion k vD) g l)
    (hdiv : IsDivisionAbove (K := M) (A := B) vD) [FiniteDimensional k B] :
    ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x := by
  obtain ⟨q, hq⟩ := exists_place_above (L := M) vD
  let : q.asIdeal.LiesOver vD.asIdeal := hq
  obtain ⟨e, _⟩ := hsplit
  let i : Fin l := ⟨0, hl⟩
  let f : L →ₐ[k] FiniteCompletion M q :=
    ((Algebra.ofId (FiniteCompletion k vD) (FiniteCompletion M q)).comp
      ((Pi.evalAlgHom (FiniteCompletion k vD) _ i).comp e.toAlgHom)).restrictScalars k |>.comp
      Algebra.TensorProduct.includeRight
  let f₀ := Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom k M (FiniteCompletion M q))
    (fun _ _ => Commute.all _ _)
  let fM : (L ⊗[k] M) →ₐ[M] FiniteCompletion M q :=
    { f₀.toRingHom with
      commutes' := fun m => by
        change f₀ ((1 : L) ⊗ₜ[k] m) = algebraMap M (FiniteCompletion M q) m
        simp [f₀] }
  let : Field (L ⊗[k] M) := hcm.toField
  have hfM : Function.Injective fM := fM.toRingHom.injective
  let fB : (L ⊗[k] M) ⊗[M] B →ₐ[M] CompletedAlgebra M B q :=
    Algebra.TensorProduct.map fM (AlgHom.id M B)
  have hfB : Function.Injective fB :=
    Module.Flat.rTensor_preserves_injective_linearMap fM.toLinearMap hfM
  let j : (L ⊗[k] B) →+* CompletedAlgebra M B q :=
    fB.toRingHom.comp (unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)).symm
  have hj : Function.Injective j :=
    hfB.comp (unitaryScalarExtensionEquiv (k := k) (M := M) (L := L) (B := B)).symm.injective
  intro x hx
  have hu : IsUnit (j x) := hdiv q hq _ (fun h => hx (hj (h.trans j.map_zero.symm)))
  have hi : Function.Injective (LinearMap.mulLeft L x) := by
    intro y z hyz
    apply hj
    apply hu.mul_right_injective
    change x * y = x * z at hyz
    simpa only [← map_mul] using congrArg j hyz
  exact IsUnit.isUnit_iff_mulLeft_bijective.mpr
    ⟨hi, LinearMap.surjective_of_injective (f := LinearMap.mulLeft L x) hi⟩

end ScalarExtension

end Langlands.BaseChange.Unitary
