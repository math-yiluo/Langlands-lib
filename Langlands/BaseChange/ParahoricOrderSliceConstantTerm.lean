import Langlands.BaseChange.ParahoricOrderSliceRadicalTerm
import Langlands.BaseChange.RotationCosetLeviBlocks

/-! # The constant term of a parahoric order slice in a Levi distribution -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory
  ParabolicConstantTerm ParabolicCosetIndex ParahoricCosetConstantTerm RotationCosetConstantTerm
  RotationCosetLeviBlocks ValuativeRel
open Classical

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (B C : BlockShape (m + 1))
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

local notation "K" => standardMaximalCompact F (m + 1)
local notation "J" => J0 F (blkOf C)

/-- The order-slice test on the Levi after removing the parahoric index
and the mass of the conjugate radical lattice. -/
def parahoricOrderSliceLeviTest (w : Equiv.Perm (Fin (m + 1))) (a : Fˣ) :
    SchwartzBruhat (B.Levi F) :=
  (((J).relIndex K : ℂ) *
    ((standardRadicalHaar F B).real (parahoricRadicalIntersection B C w) : ℂ))⁻¹ •
      radicalConstantTerm F B (conj F (permutation (m + 1) F w)⁻¹ (parahoricOrderSliceTest C a))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)] in
private theorem kint_le_compact : Kint F m ≤ K := by
  intro g hg
  rw [mem_Kint_iff] at hg
  rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
  exact ⟨fun i j => (Valuation.mem_integer_iff _ _).mpr (hg.1 i j),
    fun i j => (Valuation.mem_integer_iff _ _).mpr (hg.2 i j)⟩

omit [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)] in
private theorem permutation_inv_mem_compact (w : Equiv.Perm (Fin (m + 1))) :
    (permutation (m + 1) F w)⁻¹ ∈ K := by
  rw [← lift_permutation_inv w]
  exact kint_le_compact (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w)⁻¹).2

variable {π : 𝒪[F]} (hπ : Irreducible π)

include hπ in
private theorem card_mul_parahoricRadicalMass (w : Equiv.Perm (Fin (m + 1))) :
    ({q : K ⧸ (J).subgroupOf K | ∃ p ∈ B.parabolic F, ∃ j ∈ J,
      ((Quotient.out q : K) : GeneralLinear (m + 1) F) = p * (permutation (m + 1) F w)⁻¹ * j}.ncard : ℂ) *
        ((standardRadicalHaar F B).real (parahoricRadicalIntersection B C w) : ℂ) =
      ((General.conjugate J (permutation (m + 1) F w)⁻¹).relIndex (K ⊓ B.leviSubgroup F) : ℂ) := by
  have hJ : IsOpen (J : Set (GeneralLinear (m + 1) F)) := SubfieldOrbitalDescent.isOpen_J0 hπ C
  have hJK : J ≤ K := (J0_le_Kint (blkOf C)).trans kint_le_compact
  have hcl : BlockDiagonalCoset.BlockDiagonalClosed B
      (General.conjugate J (permutation (m + 1) F w)⁻¹ : Set (GeneralLinear (m + 1) F)) := by
    have hset : (General.conjugate J (permutation (m + 1) F w)⁻¹ : Set (GeneralLinear (m + 1) F)) =
        DiagonalChainCoset.chainCoset hπ C.length (DiagonalChainCoset.compositionJumps C ∘ w) 0 := by
      ext x
      exact mem_conjugate_permutation_iff hπ C w x
    rw [hset]
    exact DiagonalChainCoset.blockDiagonalClosed_chainCoset hπ _ _ _ B
  have h := ncard_mul_standardRadicalHaar_real F B J hJ hJK (permutation_inv_mem_compact w) hcl
  simp only [parahoricRadicalIntersection, inv_inv] at h ⊢
  exact_mod_cast h

include hπ in
/-- The pointwise value of the Levi test on the pulled-back order slice. -/
theorem parahoricOrderSliceLeviTest_apply (w : Equiv.Perm (Fin (m + 1))) (a : Fˣ) (ℓ : B.Levi F) :
    parahoricOrderSliceLeviTest B C w a ℓ =
      if permutation (m + 1) F w * B.leviEmbedding F ℓ * (permutation (m + 1) F w)⁻¹ ∈
          parahoricOrderSlice C a then parahoricOrderSliceLeviWeight B ℓ else 0 := by
  have hJ : IsOpen (J : Set (GeneralLinear (m + 1) F)) := SubfieldOrbitalDescent.isOpen_J0 hπ C
  let := finite_quotient F J hJ
  have hI : ((J).relIndex K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hV : ((standardRadicalHaar F B).real (parahoricRadicalIntersection B C w) : ℂ) ≠ 0 := by
    intro hzero
    have h := card_mul_parahoricRadicalMass B C hπ w
    rw [hzero, mul_zero] at h
    exact (Nat.cast_ne_zero.mpr (relIndex_conjugate_permutation_ne_zero B C w)) h.symm
  let c : ℂ := ((J).relIndex K : ℂ) *
    ((standardRadicalHaar F B).real (parahoricRadicalIntersection B C w) : ℂ)
  change c⁻¹ * radicalConstantTerm F B
    (conj F (permutation (m + 1) F w)⁻¹ (parahoricOrderSliceTest C a)) ℓ = _
  rw [parahoricOrderSliceRadicalTerm B hπ C w a ℓ]
  split_ifs
  · change c⁻¹ * (c * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hI hV), one_mul]
  · exact mul_zero _

variable [MeasurableSpace (standardMaximalCompact F (m + 1))]
  [BorelSpace (standardMaximalCompact F (m + 1))]

/-- IV.4 for an invariant Levi distribution, with each Levi index expanded
into the product of the indices of its restricted coordinate chains. -/
def ParahoricOrderSliceConstantTermStatement : Prop :=
  ∀ {π : 𝒪[F]} (_hπ : Irreducible π) (a : Fˣ) (D : Distribution (B.Levi F)),
    (∀ l : B.Levi F, B.leviEmbedding F l ∈ K →
      ∀ ψ, D (TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
    D (normalizedParabolicConstantTerm F B (parahoricOrderSliceTest C a)) =
      ∑ w : MinimalRepresentatives B C,
        (∏ i : Fin B.length,
          ((chainSubgroup _hπ C.length
            (fun b => DiagonalChainCoset.compositionJumps C (w.val (B.index i b)))).relIndex
              (standardMaximalCompact F (B.size i)) : ℂ)) *
          D (parahoricOrderSliceLeviTest B C w.val a)

theorem distribution_constantTerm_parahoricOrderSlice :
    ParahoricOrderSliceConstantTermStatement (F := F) B C := by
  intro π hπ a D hD
  let φ := parahoricOrderSliceTest C a
  let r (w : MinimalRepresentatives B C) := (permutation (m + 1) F w.val)⁻¹
  have hJ : IsOpen (J : Set (GeneralLinear (m + 1) F)) := SubfieldOrbitalDescent.isOpen_J0 hπ C
  have hJK : J ≤ K := (J0_le_Kint (blkOf C)).trans kint_le_compact
  have hφ (j : GeneralLinear (m + 1) F) (hj : j ∈ J) (x : GeneralLinear (m + 1) F) :
      φ (j⁻¹ * x * j) = φ x := by
    have hbi := parahoricOrderSliceTest_mem_biInvariant C a
    exact (hbi.2 ⟨j, hj⟩ (j⁻¹ * x)).trans (hbi.1 ⟨j⁻¹, (J).inv_mem hj⟩ x)
  let Q := K ⧸ (J).subgroupOf K
  let : Finite Q := finite_quotient F J hJ
  let : Fintype Q := Fintype.ofFinite Q
  let rep (q : Q) : GeneralLinear (m + 1) F := (Quotient.out q : K).val
  let dcos (g : GeneralLinear (m + 1) F) := DoubleCoset.mk (B.parabolic F) J g
  have hbij : Function.Bijective (dcos ∘ r) := by
    simpa only [Function.comp_def, dcos, r, lift_permutation_inv] using
      parabolicParahoricRepresentative_bijective F m B C
  have hcover (q : Q) : ∃ w, dcos (r w) = dcos (rep q) := hbij.2 _
  choose idx hidx using hcover
  have hr (q : Q) : ∃ l : B.Levi F, ∃ v : B.unipotentRadical F, ∃ j ∈ J,
      B.leviEmbedding F l ∈ K ∧ v.val.val ∈ K ∧
      rep q = B.leviEmbedding F l * v.val.val * r (idx q) * j := by
    obtain ⟨p, hp, j, hj, he⟩ := DoubleCoset.eq.mp (hidx q)
    have hpK : p ∈ K := by
      rw [show p = rep q * j⁻¹ * (r (idx q))⁻¹ by rw [he]; group]
      exact (K).mul_mem ((K).mul_mem (Quotient.out q : K).2 ((K).inv_mem (hJK hj)))
        ((K).inv_mem (permutation_inv_mem_compact (idx q).val))
    let g : B.parabolic F := ⟨p, hp⟩
    let l := B.leviProjection F g
    let v : B.unipotentRadical F := ⟨_, leviInParabolic_inv_mul_mem B g⟩
    have hlK : B.leviEmbedding F l ∈ K :=
      leviPart_mem_of_closed B (blockDiagonalClosed_standardMaximalCompact F B) g hpK
    have hv : v.val.val = (B.leviEmbedding F l)⁻¹ * p := rfl
    refine ⟨l, v, j, hj, hlK, ?_, ?_⟩
    · rw [hv]
      exact (K).mul_mem ((K).inv_mem hlK) hpK
    · rw [hv, mul_inv_cancel_left]
      exact he
  change D (normalizedParabolicConstantTerm F B φ) = _
  rw [distribution_normalizedParabolicConstantTerm_eq_sum F B J hJ φ hφ D hD (r ∘ idx) hr]
  let c : ℂ := ((J).relIndex K : ℂ)
  let mass (w : MinimalRepresentatives B C) : ℂ :=
    (standardRadicalHaar F B).real (parahoricRadicalIntersection B C w.val)
  let ψ (w : MinimalRepresentatives B C) := parahoricOrderSliceLeviTest B C w.val a
  have hterm (w : MinimalRepresentatives B C) :
      radicalConstantTerm F B (conj F (r w) φ) = (c * mass w) • ψ w := by
    apply schwartzBruhat_ext
    intro ℓ
    change radicalConstantTerm F B (conj F (permutation (m + 1) F w.val)⁻¹
      (parahoricOrderSliceTest C a)) ℓ = (c * mass w) * parahoricOrderSliceLeviTest B C w.val a ℓ
    rw [parahoricOrderSliceRadicalTerm B hπ C w.val a ℓ,
      parahoricOrderSliceLeviTest_apply B C hπ w.val a ℓ]
    split_ifs
    · rfl
    · exact (mul_zero _).symm
  let volumeJ : ℂ := (standardCompactHaar F (m + 1)).real ((J).subgroupOf K : Set K)
  have hμ : volumeJ * c = 1 := by
    dsimp only [volumeJ, c, Subgroup.relIndex]
    exact_mod_cast standardCompactHaar_real_mul_index F J hJ
  have hfib (w : MinimalRepresentatives B C) :
      {q : Q | ∃ p ∈ B.parabolic F, ∃ j ∈ J, rep q = p * r w * j} =
        ↑(Finset.univ.filter fun q => idx q = w) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← DoubleCoset.eq]
    change (dcos (r w) = dcos (rep q)) ↔ idx q = w
    rw [← hidx q]
    exact ⟨fun he => (hbij.1 he).symm, fun he => by rw [he]⟩
  have hcount (w : MinimalRepresentatives B C) :
      ((Finset.univ.filter fun q => idx q = w).card : ℂ) * mass w =
        (∏ i : Fin B.length,
          ((chainSubgroup hπ C.length
            (fun b => DiagonalChainCoset.compositionJumps C (w.val (B.index i b)))).relIndex
              (standardMaximalCompact F (B.size i)) : ℂ)) := by
    rw [← Set.ncard_coe_finset, ← hfib w]
    have h := card_mul_parahoricRadicalMass B C hπ w.val
    rw [relIndex_conjugate_permutation_eq_prod hπ B C w.val, Nat.cast_prod] at h
    exact h
  simp only [Function.comp_apply, hterm, map_smul, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ idx]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => volumeJ * (c * mass w * D (ψ w)))
    (fun q hq => by rw [(Finset.mem_filter.mp hq).2]), Finset.sum_const, nsmul_eq_mul, ← hcount w]
  calc _ = (volumeJ * c) *
      (((Finset.univ.filter fun q => idx q = w).card : ℂ) * mass w) * D (ψ w) := by ring
    _ = _ := by rw [hμ, one_mul]

end Langlands.BaseChange
