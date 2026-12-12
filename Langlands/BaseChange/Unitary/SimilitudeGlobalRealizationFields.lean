import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalProof
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCenter
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationUnramified

/-!
# Fields and places for unitary similitude realization
-/

noncomputable section

open NumberField (IsTotallyReal IsTotallyComplex)
open Algebra Langlands.BaseChange Langlands.ClassFieldTheory.Local Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.TraceFormula
open scoped NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

local instance (k : Type) [Field k] [NumberField k] (v : FinitePlace k) :
    CharZero (FiniteCompletion k v) :=
  Algebra.charZero_of_charZero k _

section Centers

variable {k M : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  (v : FinitePlace k)

private theorem nonsquare_of_squareClass {K : Type} [Field K] {a : K}
    (ha : ∀ x : K, x ^ 2 ≠ a) (b : Kˣ) : ∀ x : K, x ^ 2 ≠ (b : K) ^ 2 * a := by
  intro x hx
  apply ha (x / b)
  rw [div_pow, hx, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ b.ne_zero)]

local notation "K" => FiniteCompletion k v

private theorem cmAtPrescribed_of_squareClass {F Q : Type} [Field F] [Field Q] [Algebra F Q]
    [IsQuadraticExtension F Q] (c : AlgebraInvolution F Q) (hc : ∃ z, c z ≠ z)
    (α : F ≃+* K) {a : k} {r : M} (hr : r ^ 2 = algebraMap k M a)
    {a₀ : F} (ha₀ : ∀ x : F, x ^ 2 ≠ a₀) {z : Q} (hz : z ^ 2 = algebraMap F Q a₀)
    (b : Kˣ) (hb : algebraMap k K a = (b : K) ^ 2 * α a₀) :
    ∃ β : Q ≃+* LocalCenter k M v,
      (∀ x : F, β (algebraMap F Q x) = algebraMap K _ (α x)) ∧
      ∀ x : Q, β (c x) = localConjugation k M v (β x) := by
  let : Algebra K Q := ((algebraMap F Q).comp α.symm.toRingHom).toAlgebra
  have hscalar (x : K) : algebraMap K Q x = algebraMap F Q (α.symm x) := rfl
  have hcomm (x : F) : algebraMap K Q (α x) = algebraMap F Q x := by
    rw [hscalar, α.symm_apply_apply]
  have hdim := Algebra.finrank_eq_of_equiv_equiv α (RingEquiv.refl Q)
    (RingHom.ext hcomm)
  let : IsQuadraticExtension K Q := ⟨hdim.symm.trans (IsQuadraticExtension.finrank_eq_two F Q)⟩
  have ha₀' (x : K) : x ^ 2 ≠ α a₀ := fun h =>
    ha₀ (α.symm x) (α.injective (by rw [map_pow, α.apply_symm_apply, h]))
  have ha : ∀ x : K, x ^ 2 ≠ algebraMap k K a := hb ▸ nonsquare_of_squareClass ha₀' b
  let q := algebraMap K Q (b : K) * z
  have hq : q ^ 2 = algebraMap K Q (algebraMap k K a) := by
    rw [hb, map_mul, map_pow, hcomm a₀, mul_pow, hz]
  let e := localCenterEquiv_of_nonsquare v hr ha q hq
  let d : AlgebraInvolution K Q :=
    { linear :=
        { toFun := c
          map_add' := c.apply_add
          map_smul' := fun x y => by
            change c (x • y) = x • c y
            rw [Algebra.smul_def, Algebra.smul_def, hscalar, c.apply_mul, c.apply_algebraMap,
              mul_comm] }
      map_one := c.apply_one
      map_mul := c.apply_mul
      involutive := c.involutive }
  refine ⟨e.symm.toRingEquiv, fun x => ?_, fun x => ?_⟩
  · rw [← hcomm x]
    exact e.symm.commutes (α x)
  · apply e.injective
    change e (e.symm (c x)) = e (localConjugation k M v (e.symm x))
    have h := localCenterEquiv_conjugation v e d hc (e.symm x)
    change e (localConjugation k M v (e.symm x)) = c (e (e.symm x)) at h
    simpa only [AlgEquiv.apply_symm_apply] using h.symm

omit [IsTotallyReal k] [IsTotallyComplex M] in
private theorem cmAtStabilizer_of_squareClass {a : k} {r : M}
    (hr : r ^ 2 = algebraMap k M a)
    {a₁ : K} (ha₁ : ∀ x : K, x ^ 2 ≠ a₁)
    {z : finiteUnramifiedFieldOfDegree K 2 (by decide)}
    (hz : z ^ 2 = algebraMap K _ a₁)
    (b : Kˣ) (hb : algebraMap k K a = (b : K) ^ 2 * a₁) :
    IsUnramifiedFieldAt k M v 2 := by
  let U := finiteUnramifiedFieldOfDegree K 2 (by decide)
  let : IsQuadraticExtension K U := ⟨finiteUnramifiedFieldOfDegree_finrank K 2 (by decide)⟩
  have ha : ∀ x : K, x ^ 2 ≠ algebraMap k K a := hb ▸ nonsquare_of_squareClass ha₁ b
  let q : U := algebraMap K U (b : K) * z
  have hq : q ^ 2 = algebraMap K U (algebraMap k K a) := by
    rw [hb, map_mul, map_pow, mul_pow, hz]
  exact isUnramifiedFieldAt_of_unramifiedFieldChart v 2 (Nat.zero_lt_succ 1)
    (localCenterEquiv_of_nonsquare v hr ha q hq)

end Centers

section CyclicPrescription

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private structure LocalCyclicChoice (l : ℕ) (v : FinitePlace k) where
  coords : FiniteCompletionUnramifiedEtaleCoordinates k v
  generator : coords.L ≃ₐ[FiniteCompletion k v] coords.L
  cyclic : IsCyclicAlgebra generator l

private def splitCyclicChoice (l : ℕ) (hl : 0 < l) (v : FinitePlace k) :
    LocalCyclicChoice l v :=
  ⟨splitCompletionCoordinates k v l hl, splitCyclicShift (FiniteCompletion k v) l, by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    exact isCyclicAlgebra_splitCyclicShift (FiniteCompletion k v) j⟩

private def unramifiedCyclicChoice (l : ℕ) (hl : 0 < l) (v : FinitePlace k) :
    LocalCyclicChoice l v :=
  ⟨unramifiedCyclicFieldCoordinates (FiniteCompletion k v) l hl,
    unramifiedCyclicFieldAut (FiniteCompletion k v) l hl,
    isCyclicAlgebra_unramifiedCyclicFieldAut (FiniteCompletion k v) l hl⟩

open Classical in
private theorem exists_cyclic_globalizationAt (hC : TotallyRealCyclicEtaleGlobalizationStatement)
    (v₀ v₁ vD vP : FinitePlace k) (v₁_ne : v₁ ≠ v₀)
    (vD_ne : vD ≠ v₀ ∧ vD ≠ v₁) (vP_ne : vP ≠ v₀ ∧ vP ≠ v₁ ∧ vP ≠ vD)
    (l : ℕ) (hl : 0 < l) (choice₀ : LocalCyclicChoice l v₀)
    (hfree : HasFreeGrunwaldWangPlace k {v₀, v₁, vD, vP} l) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : FiniteDimensional k L) (g : L ≃ₐ[k] L),
      IsCyclicAlgebra g l ∧
      (∀ w : InfinitePlace k, IsCyclicShiftSplit k L w.Completion g l) ∧
      IsUnramifiedFieldAt k L v₁ l ∧
      IsCyclicShiftSplit k L (FiniteCompletion k vD) g l ∧
      IsCyclicShiftSplit k L (FiniteCompletion k vP) g l ∧
      ∃ e : choice₀.coords.L ≃ₐ[FiniteCompletion k v₀] (FiniteCompletion k v₀ ⊗[k] L),
        ∀ x, e (choice₀.generator x) =
          Algebra.TensorProduct.congr
            (AlgEquiv.refl : FiniteCompletion k v₀ ≃ₐ[k] FiniteCompletion k v₀) g (e x) := by
  classical
  let S : Finset (FinitePlace k) := {v₀, v₁, vD, vP}
  let choice (v : FinitePlace k) : LocalCyclicChoice l v :=
    if h : v = v₀ then h.symm ▸ choice₀
    else if v = v₁ then unramifiedCyclicChoice l hl v
    else splitCyclicChoice l hl v
  obtain ⟨L, fL, nL, aL, dL, g, hg, hinf, hlocal⟩ :=
    hC k S l hl (fun v => (choice v.val).coords) (fun v => (choice v.val).generator)
      (fun v => (choice v.val).cyclic) hfree
  have hchoice₀ : choice v₀ = choice₀ := by simp [choice]
  have hchoice₁ : choice v₁ = unramifiedCyclicChoice l hl v₁ := by simp [choice, v₁_ne]
  have hchoiceD : choice vD = splitCyclicChoice l hl vD := by simp [choice, vD_ne.1, vD_ne.2]
  have hchoiceP : choice vP = splitCyclicChoice l hl vP := by simp [choice, vP_ne.1, vP_ne.2.1]
  have hsplit (v : FinitePlace k) (hv : v ∈ S) (heq : choice v = splitCyclicChoice l hl v) :
      IsCyclicShiftSplit k L (FiniteCompletion k v) g l := by
    have h := (hlocal ⟨v, hv⟩).1
    change (∃ e : (choice v).coords.L ≃ₐ[FiniteCompletion k v] (FiniteCompletion k v ⊗[k] L),
      ∀ x, e ((choice v).generator x) = _) at h
    rw [heq] at h
    obtain ⟨e, he⟩ := h
    refine ⟨e.symm, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx := congrArg (fun y => e.symm y) (he x)
    rw [e.symm_apply_apply] at hx
    calc
      _ = (splitCyclicChoice l hl v).generator x := hx.symm
      _ = _ := by
        change (fun i => x (finRotate l i)) = fun i => e.symm (e x) (finRotate l i)
        rw [e.symm_apply_apply]
  have h₀ := (hlocal ⟨v₀, by simp [S]⟩).1
  change (∃ e : (choice v₀).coords.L ≃ₐ[FiniteCompletion k v₀] (FiniteCompletion k v₀ ⊗[k] L),
    ∀ x, e ((choice v₀).generator x) = _) at h₀
  rw [hchoice₀] at h₀
  have h₁ := (hlocal ⟨v₁, by simp [S]⟩).2
  change IsField (choice v₁).coords.L → IsUnramifiedFieldAt k L v₁ l at h₁
  rw [hchoice₁] at h₁
  exact ⟨L, fL, nL, aL, dL, g, hg, hinf,
    h₁ (unramifiedCyclicFieldCoordinates_isField (FiniteCompletion k v₁) l hl),
    hsplit vD (by simp [S]) hchoiceD, hsplit vP (by simp [S]) hchoiceP, h₀⟩

end CyclicPrescription

/-- A CM quadratic field is linearly disjoint from a totally real extension of its base. -/
theorem isField_tensor_cm_totallyReal (k M L : Type) [Field k]
    [Field M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] : IsField (L ⊗[k] M) := by
  rcases Langlands.CentralSimple.nonempty_algHom_or_isField_tensor
    (IsQuadraticExtension.finrank_eq_two k M) L with h | h
  · obtain ⟨f⟩ := h
    let τ := (Classical.choice (inferInstance : Nonempty (InfinitePlace L))).embedding
    exact False.elim (IsTotallyComplex.complexEmbedding_not_isReal (τ.comp f.toRingHom)
      ((IsTotallyReal.complexEmbedding_isReal τ).comp f.toRingHom))
  · exact (Algebra.TensorProduct.comm k L M).toRingEquiv.toMulEquiv.isField h

section Realization

variable {F Q E : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [Field Q] [Algebra F Q] [CommRing E] [Algebra F E]
  (c : AlgebraInvolution F Q) (σ : E ≃ₐ[F] E)

/-- Number-field and finite-place data realizing the two local algebras. -/
structure SimilitudeGlobalRealizationFields (k M L : Type)
    [Field k] [NumberField k] [Field M] [NumberField M] [IsTotallyReal k] [IsTotallyComplex M]
    [Algebra k M] [IsQuadraticExtension k M] [Field L] [NumberField L] [Algebra k L] (l : ℕ) where
  v₀ : FinitePlace k
  v₁ : FinitePlace k
  vD : FinitePlace k
  vP : FinitePlace k
  stabilizer_ne : v₁ ≠ v₀
  division_ne : vD ≠ v₀ ∧ vD ≠ v₁
  parity_ne : vP ≠ v₀ ∧ vP ≠ v₁ ∧ vP ≠ vD
  α : F ≃+* FiniteCompletion k v₀
  continuous_α : Continuous α
  continuous_α_symm : Continuous α.symm
  β : Q ≃+* LocalCenter k M v₀
  β_scalars : ∀ x : F, β (algebraMap F Q x) = algebraMap _ _ (α x)
  β_conjugation : ∀ x : Q, β (c x) = localConjugation k M v₀ (β x)
  generator : L ≃ₐ[k] L
  cyclic : IsCyclicAlgebra generator l
  realSplit : ∀ w : NumberField.InfinitePlace k, IsCyclicShiftSplit k L w.Completion generator l
  cmAtStabilizer : IsUnramifiedFieldAt k M v₁ 2
  extensionAtStabilizer : IsUnramifiedFieldAt k L v₁ l
  splitCenterAtDivision : IsSplitPlace k M vD
  splitCenterAtParity : IsSplitPlace k M vP
  splitAtDivision : IsCyclicShiftSplit k L (FiniteCompletion k vD) generator l
  splitAtParity : IsCyclicShiftSplit k L (FiniteCompletion k vP) generator l
  e : E ≃+* (FiniteCompletion k v₀ ⊗[k] L)
  e_scalars : ∀ x : F, e (algebraMap F E x) = algebraMap _ _ (α x)
  e_generator : ∀ x : E, e (σ x) = Algebra.TensorProduct.congr
    (AlgEquiv.refl : FiniteCompletion k v₀ ≃ₐ[k] FiniteCompletion k v₀) generator (e x)

/-- The local algebras are realized simultaneously, with separate division and parity places. -/
theorem exists_similitudeGlobalRealizationFields
    (hC : TotallyRealCyclicEtaleGlobalizationStatement) (l : ℕ)
    (hc : ∃ z, c z ≠ z) [IsQuadraticExtension F Q] (hσ : IsCyclicAlgebra σ l)
    (P : UnramifiedEtaleCoordinates.{0, 0} F) (eP : E ≃ₐ[F] P.L) :
    ∃ (k M L : Type) (_ : Field k) (_ : NumberField k) (_ : IsTotallyReal k)
      (_ : Field M) (_ : NumberField M) (_ : IsTotallyComplex M) (_ : Algebra k M)
      (_ : IsQuadraticExtension k M) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : FiniteDimensional k L), Nonempty (SimilitudeGlobalRealizationFields c σ k M L l) := by
  classical
  have hl : 0 < l := by
    let : Module.Finite F E := hσ.1
    let : Nontrivial P.L := ⟨⟨0, 1, fun h =>
      zero_ne_one (congrFun h (Classical.choice (inferInstance : Nonempty P.I)))⟩⟩
    let : Nontrivial E := eP.toEquiv.nontrivial
    rw [← hσ.2.1]
    exact Module.finrank_pos
  obtain ⟨k', fk', nk', rk', v, α', hα', hα'_inv⟩ := exists_totallyReal_completion F
  obtain ⟨k, fk, nk, rk, ak, w, w', hww', htop⟩ := exists_totallyReal_two_places_above v
  obtain ⟨f, hf, hf'⟩ := htop w
  obtain ⟨f', hf₁, hf₁'⟩ := htop w'
  let v₀ := w.val
  let vw := w'.val
  let α := α'.trans f
  have hα : Continuous α := hf.comp hα'
  have hα_inv : Continuous α.symm := hα'_inv.comp hf'
  have hw : vw ≠ v₀ := fun h => hww' (Subtype.ext h.symm)
  obtain ⟨v₁, hv₁, h₁₂⟩ := exists_nondyadic_notMem ({v₀, vw} : Finset (FinitePlace k))
  obtain ⟨vD, hvD, hD₂⟩ := exists_nondyadic_notMem ({v₀, vw, v₁} : Finset (FinitePlace k))
  obtain ⟨vP, hvP, hP₂⟩ := exists_nondyadic_notMem ({v₀, vw, v₁, vD} : Finset (FinitePlace k))
  have v₁_ne : v₁ ≠ v₀ ∧ v₁ ≠ vw := by simpa using hv₁
  have vD_ne : vD ≠ v₀ ∧ vD ≠ vw ∧ vD ≠ v₁ := by simpa using hvD
  have vP_ne : vP ≠ v₀ ∧ vP ≠ vw ∧ vP ≠ v₁ ∧ vP ≠ vD := by simpa using hvP
  let S : Finset (FinitePlace k) := {v₀, v₁, vD, vP}
  have hS (q : FinitePlace k) (hq : q ∈ S) (hq₂ : (2 : 𝓞 k) ∈ q.asIdeal) : q = v₀ := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rfl
    · exact (h₁₂ hq₂).elim
    · exact (hD₂ hq₂).elim
    · exact (hP₂ hq₂).elim
  have hfree := hasFreeGrunwaldWangPlace_of_completionEquiv S v₀ vw
    (by simpa [S] using And.intro hw (And.intro v₁_ne.2.symm
      (And.intro vD_ne.2.1.symm vP_ne.2.1.symm))) (f.symm.trans f')
    (hf₁.comp hf') (hf.comp hf₁') hS l
  let coords := unramifiedCoordinatesOfBaseEquiv P α hα hα_inv
  let e₀ : E ≃+* coords.L := eP.toRingEquiv
  have he₀ (x : F) : e₀ (algebraMap F E x) = algebraMap _ coords.L (α x) :=
    (eP.commutes x).trans (unramifiedCoordinatesOfBaseEquiv_commutes P α hα hα_inv x)
  let choice₀ : LocalCyclicChoice l v₀ :=
    ⟨coords, semilinearCyclicAut α e₀ he₀ σ, isCyclicAlgebra_semilinear α e₀ he₀ hσ⟩
  obtain ⟨L, fL, nL, aL, dL, g, hg, hinf, hv₁L, hDL, hPL, eL, heL⟩ :=
    exists_cyclic_globalizationAt hC v₀ v₁ vD vP v₁_ne.1 ⟨vD_ne.1, vD_ne.2.2⟩
      ⟨vP_ne.1, vP_ne.2.2.1, vP_ne.2.2.2⟩ l hl choice₀ hfree
  obtain ⟨a₀, z₀, hz₀, ha₀⟩ := exists_nonsquare_quadratic_generator (K := F) (Q := Q)
  let U := finiteUnramifiedFieldOfDegree (FiniteCompletion k v₁) 2 (by decide)
  let : IsQuadraticExtension (FiniteCompletion k v₁) U :=
    ⟨finiteUnramifiedFieldOfDegree_finrank (FiniteCompletion k v₁) 2 (by decide)⟩
  obtain ⟨a₁, z₁, hz₁, ha₁⟩ := exists_nonsquare_quadratic_generator
    (K := FiniteCompletion k v₁) (Q := U)
  let squares (q : FinitePlace k) : (FiniteCompletion k q)ˣ :=
    if h : q = v₀ then h.symm ▸ Units.map α.toMonoidHom a₀
    else if h : q = v₁ then h.symm ▸ a₁ else 1
  obtain ⟨a, M, fM, nM, aM, hquad, hcomplex, ⟨r, hr⟩, hclasses⟩ :=
    exists_cm_quadratic_squareClasses S squares
  have hs₀ : squares v₀ = Units.map α.toMonoidHom a₀ := by simp [squares]
  have hs₁ : squares v₁ = a₁ := by simp [squares, v₁_ne.1]
  have hsD : squares vD = 1 := by simp [squares, vD_ne.1, vD_ne.2.2]
  have hsP : squares vP = 1 := by simp [squares, vP_ne.1, vP_ne.2.2.1]
  obtain ⟨b₀, hb₀⟩ := hclasses v₀ (by simp [S])
  obtain ⟨b₁, hb₁⟩ := hclasses v₁ (by simp [S])
  obtain ⟨bD, hbD⟩ := hclasses vD (by simp [S])
  obtain ⟨bP, hbP⟩ := hclasses vP (by simp [S])
  rw [hs₀, Units.coe_map] at hb₀
  rw [hs₁] at hb₁
  rw [hsD, Units.val_one, mul_one] at hbD
  rw [hsP, Units.val_one, mul_one] at hbP
  have ha : ∀ x : k, x ^ 2 ≠ a := by
    intro x h
    have hh := congrArg (algebraMap k (FiniteCompletion k v₁)) h
    rw [map_pow, hb₁] at hh
    exact nonsquare_of_squareClass ha₁ b₁ _ hh
  obtain ⟨β, hβ, hβc⟩ := cmAtPrescribed_of_squareClass v₀ c hc α hr ha₀ hz₀ b₀ hb₀
  refine ⟨k, M, L, fk, nk, rk, fM, nM, hcomplex, aM, hquad, fL, nL, aL, dL,
    ⟨v₀, v₁, vD, vP, v₁_ne.1, ⟨vD_ne.1, vD_ne.2.2⟩, ⟨vP_ne.1, vP_ne.2.2.1, vP_ne.2.2.2⟩,
      α, hα, hα_inv, β, hβ, hβc, g, hg, hinf, cmAtStabilizer_of_squareClass v₁ hr ha₁ hz₁ b₁ hb₁,
      hv₁L, isSplitPlace_of_square vD hr ha bD hbD.symm bD.ne_zero,
      isSplitPlace_of_square vP hr ha bP hbP.symm bP.ne_zero, hDL, hPL,
      e₀.trans eL.toRingEquiv, fun x => ?_, fun x => ?_⟩⟩
  · change eL (e₀ (algebraMap F E x)) = _
    rw [he₀, eL.commutes]
  · change eL (e₀ (σ x)) =
      Algebra.TensorProduct.congr
        (AlgEquiv.refl : FiniteCompletion k v₀ ≃ₐ[k] FiniteCompletion k v₀) g (eL (e₀ x))
    simpa only [choice₀, semilinearCyclicAut_apply, e₀.symm_apply_apply] using heL (e₀ x)

end Realization

end Langlands.BaseChange.Unitary
