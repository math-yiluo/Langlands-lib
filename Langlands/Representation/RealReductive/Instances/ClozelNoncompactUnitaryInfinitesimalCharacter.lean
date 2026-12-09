import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryWeylCount
import Langlands.Representation.Archimedean.RightVermaCharacter

/-! # The infinitesimal character of a regular parameter of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.VermaShifted

open VermaGL InfinitesimalCharacter ComplexGenericLarge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The reordered form of `character_action`: a vector killed by the matrix units
`E_{π p, π q}` with `q < p`, on which `E_{π p, π p}` acts by `lam p`, has the lower Verma
character of `lam`. -/
theorem character_action_perm (π : Equiv.Perm (Fin n)) (lam : Fin n → ℂ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (A : glU n →ₐ[ℂ] Module.End ℂ V) (v : V)
    (hl : ∀ p q : Fin n, q < p → A (unitU n (π p) (π q)) v = 0)
    (hd : ∀ p : Fin n, A (unitU n (π p) (π p)) v = lam p • v) (z : center n) :
    A z v = character n lam z • v := by
  let A' := A.comp (envMap (conjLieB (permUnit n π)))
  have hA' (p q : Fin n) : A' (unitU n p q) = A (unitU n (π p) (π q)) := by
    change A (envMap (conjLieB (permUnit n π)) (UniversalEnvelopingAlgebra.ι ℂ _)) = _
    rw [envMap_ι, conjLieB_permUnit_single]
  have h := character_action n lam A' v (fun p q hpq => by rw [hA']; exact hl p q hpq)
    (fun p => by rw [hA']; exact hd p) z
  change A (envMap (conjLieB (permUnit n π)) z) v = _ at h
  rwa [envMap_conjLieB_permUnit] at h

end Langlands.Archimedean.VermaShifted

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Algebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

/-! ## Root spaces and half sums on the compact part -/

/-- The half sum of the restrictions of a finite set of forms along a surjective linear map is
the restriction of the half sum. -/
theorem rho_image_comp {𝔟 𝔟' : Type*} [AddCommGroup 𝔟] [Module ℝ 𝔟] [AddCommGroup 𝔟']
    [Module ℝ 𝔟'] (f : 𝔟' →ₗ[ℝ] 𝔟) (hf : Function.Surjective f) {P : Set (𝔟 →ₗ[ℝ] ℂ)}
    (hP : P.Finite) :
    RealReductiveGroup.rho ((· ∘ₗ f) '' P) = RealReductiveGroup.rho P ∘ₗ f := by
  have hinj : Set.InjOn (fun β : 𝔟 →ₗ[ℝ] ℂ => β ∘ₗ f) P := fun β _ β' _ h =>
    LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := hf x
      exact LinearMap.congr_fun h y
  let g : (𝔟 →ₗ[ℝ] ℂ) →+ (𝔟' →ₗ[ℝ] ℂ) :=
    { toFun := fun β => β ∘ₗ f
      map_zero' := LinearMap.zero_comp f
      map_add' := fun β β' => LinearMap.ext fun _ => rfl }
  unfold RealReductiveGroup.rho
  rw [finsum_mem_image hinj, LinearMap.smul_comp]
  congr 1
  exact (AddMonoidHom.map_finsum_mem (fun β => β) g hP).symm

namespace RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A root vector of `α` on `𝔥` is a root vector of the restriction of `α` to `𝔥 ⊓ 𝔨`. -/
theorem mem_rootSpace_compactPart {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {α : 𝔥 →ₗ[ℝ] ℂ}
    {Y : R.complexLieAlgebra} (hY : Y ∈ R.rootSpace 𝔥 α) :
    Y ∈ R.rootSpace (𝔥 ⊓ R.realKAlgebra) (α ∘ₗ R.compactPartInclusion 𝔥) := by
  rw [mem_rootSpace] at hY ⊢
  exact fun X => hY (R.compactPartInclusion 𝔥 X)

/-- For `𝔥 ⊆ 𝔨` the inclusion `𝔥 ⊓ 𝔨 → 𝔥` is surjective. -/
theorem compactPartInclusion_surjective {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : 𝔥 ≤ R.realKAlgebra) : Function.Surjective (R.compactPartInclusion 𝔥) :=
  fun Y => ⟨⟨Y, Y.2, h Y.2⟩, rfl⟩

/-- For `𝔥 ⊆ 𝔨`, the half sum of the restrictions to `𝔥 ⊓ 𝔨` of a finite set of forms on `𝔥`
is the restriction of the half sum. -/
theorem rho_image_compactPartInclusion {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : 𝔥 ≤ R.realKAlgebra) {P : Set (𝔥 →ₗ[ℝ] ℂ)} (hP : P.Finite) :
    rho ((· ∘ₗ R.compactPartInclusion 𝔥) '' P) = rho P ∘ₗ R.compactPartInclusion 𝔥 :=
  rho_image_comp (R.compactPartInclusion 𝔥) (R.compactPartInclusion_surjective h) hP

end RealReductiveGroup

variable {n : ℕ}

/-! ## `M_n(ℂ)` as the complexified Lie algebra -/

/-- `M_n(ℂ) ≅ Unit → M_n(ℂ)`, as complex Lie algebras. -/
def unitMatrixLieEquiv : Matrix (Fin n) (Fin n) ℂ ≃ₗ⁅ℂ⁆ 𝕄 n where
  toFun X := fun _ => X
  invFun f := f ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

/-- **`M_n(ℂ) ≅ ℂ ⊗_ℝ 𝔲(n - 1, 1)`**, the inverse of `clozelComplexLieEquiv` read on
`M_n(ℂ)`. -/
def clozelMatrixLieEquiv :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ⁅ℂ⁆ (clozelNoncompactZero n).complexLieAlgebra :=
  unitMatrixLieEquiv.trans (clozelComplexLieEquiv n).symm

theorem clozelComplexLieEquiv_clozelMatrixLieEquiv (X : Matrix (Fin n) (Fin n) ℂ) :
    clozelComplexLieEquiv n (clozelMatrixLieEquiv X) = fun _ => X :=
  (clozelComplexLieEquiv n).apply_symm_apply _

/-- **The centres of the enveloping algebras**: `Z(𝔤𝔩_n(ℂ)) ≅ Z(𝔤_ℂ)` for
`𝔤 = 𝔲(n - 1, 1)`, induced by `clozelMatrixLieEquiv`. -/
def clozelCenterEquiv :
    VermaGL.center n ≃ₐ[ℂ] (clozelNoncompactZero n).envelopingCenter :=
  LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping clozelMatrixLieEquiv)

theorem coe_clozelCenterEquiv (z : VermaGL.center n) :
    ((clozelCenterEquiv z : (clozelNoncompactZero n).envelopingCenter) :
        UniversalEnvelopingAlgebra ℂ (clozelNoncompactZero n).complexLieAlgebra) =
      LieEnvelopingEquiv.map clozelMatrixLieEquiv.toLieHom (z : VermaGL.glU n) :=
  rfl

/-- The matrix unit `E_pq` is a root vector of `X ↦ X_pp - X_qq`. -/
theorem clozelMatrixLieEquiv_single_mem_rootSpace (p q : Fin n) :
    clozelMatrixLieEquiv (Matrix.single p q 1) ∈
      (clozelNoncompactZero n).rootSpace (clozelCartan n) (rootForm p q) := by
  rw [mem_rootSpace_clozelCartan]
  intro X a b
  rw [clozelComplexLieEquiv_clozelMatrixLieEquiv]
  dsimp only
  rw [Matrix.single_apply]
  by_cases h : p = a ∧ q = b
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp [h]

/-- `-i diag(i e_j) = E_jj`. -/
theorem neg_I_smul_clozelDiag_single (j : Fin n) (u : Unit) (a b : Fin n) :
    ((-Complex.I) • clozelDiag (Pi.single j 1 : Fin n → ℝ)) u a b =
      Matrix.single j j (1 : ℂ) a b := by
  rw [Pi.smul_apply, Matrix.smul_apply, clozelDiag_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hj : j = a
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · simp [hab, show ¬ (j = a ∧ j = b) from fun h => hab (h.1.symm.trans h.2)]

/-- The matrix unit `E_jj` is `-i ⊗ diag(i e_j)`. -/
theorem clozelMatrixLieEquiv_single_self (j : Fin n) :
    clozelMatrixLieEquiv (Matrix.single j j 1) =
      (-Complex.I) ⊗ₜ[ℝ] ((clozelCartanElem (Pi.single j 1) : clozelCartan n) :
        (clozelNoncompactZero n).lieAlgebra) := by
  have h : (fun _ => Matrix.single j j 1 : 𝕄 n) = clozelComplexLieEquiv n
      ((-Complex.I) ⊗ₜ[ℝ] ((clozelCartanElem (Pi.single j 1) : clozelCartan n) :
        (clozelNoncompactZero n).lieAlgebra)) := by
    rw [clozelComplexLieEquiv_tmul, coe_clozelCartanElem]
    funext u a b
    exact (neg_I_smul_clozelDiag_single j u a b).symm
  change (clozelComplexLieEquiv n).symm (fun _ => Matrix.single j j 1) = _
  rw [h, LieEquiv.symm_apply_apply]

/-- The enveloping map of `clozelMatrixLieEquiv` followed by the lift of a representation `ρ` of
`𝔤_ℂ` is the lift of `ρ` composed with `clozelMatrixLieEquiv`. -/
theorem lift_comp_map_clozelMatrixLieEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) :
    (UniversalEnvelopingAlgebra.lift ℂ ρ).comp
        (LieEnvelopingEquiv.map clozelMatrixLieEquiv.toLieHom) =
      UniversalEnvelopingAlgebra.lift ℂ (ρ.comp clozelMatrixLieEquiv.toLieHom) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun X => ?_
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieEnvelopingEquiv.map_generator]

/-- **The diagonal action.** If `X ∈ 𝔱 ⊓ 𝔨` acts on `w` by `(cartanForm ν - ρ)(X)` with
`ρ = cartanForm (rhoCoeff ν)`, then `E_jj` acts on `w` by `ν_j - rhoCoeff ν j`. -/
theorem clozelMatrixLieEquiv_single_self_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : (clozelNoncompactZero n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (w : W)
    (ν : Fin n → ℂ)
    (hdiag : ∀ X : (clozelCartan n ⊓ (clozelNoncompactZero n).realKAlgebra :
        LieSubalgebra ℝ (clozelNoncompactZero n).lieAlgebra),
      ρ ((1 : ℂ) ⊗ₜ[ℝ] (X : (clozelNoncompactZero n).lieAlgebra)) w =
        ((cartanForm ν ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) X -
          (cartanForm (rhoCoeff ν) ∘ₗ
            (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) X) • w)
    (j : Fin n) :
    ρ (clozelMatrixLieEquiv (Matrix.single j j 1)) w = (ν j - rhoCoeff ν j) • w := by
  let X : (clozelCartan n ⊓ (clozelNoncompactZero n).realKAlgebra :
      LieSubalgebra ℝ (clozelNoncompactZero n).lieAlgebra) :=
    ⟨(clozelCartanElem (Pi.single j 1) : clozelCartan n),
      (clozelCartanElem (Pi.single j 1)).2,
      clozelCartan_le_realKAlgebra (clozelCartanElem (Pi.single j 1)).2⟩
  have hX : (clozelNoncompactZero n).compactPartInclusion (clozelCartan n) X =
      clozelCartanElem (Pi.single j 1) := rfl
  have h1 : (-Complex.I) ⊗ₜ[ℝ] ((clozelCartanElem (Pi.single j 1) : clozelCartan n) :
      (clozelNoncompactZero n).lieAlgebra) =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (X : (clozelNoncompactZero n).lieAlgebra)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs (μ : Fin n → ℂ) : cartanForm μ (clozelCartanElem (Pi.single j 1)) = Complex.I * μ j := by
    rw [cartanForm_clozelCartanElem, Finset.sum_eq_single j
      (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [clozelMatrixLieEquiv_single_self, h1, map_smul, LinearMap.smul_apply, hdiag X,
    LinearMap.comp_apply, LinearMap.comp_apply, hX, hs, hs,
    smul_smul]
  congr 1
  rw [← mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-! ## The infinitesimal character -/

/-- **The infinitesimal character of `cartanForm ν`.** Let `ν` be ordered by `τ` so that the real
parts of `ν ∘ τ` increase strictly. If `χ` is the infinitesimal character of the parameter
`cartanForm ν` for the positive system of the roots pairing positively with it
(`IsInfinitesimalCharacterOfParameter`), then on `Z(𝔤𝔩_n(ℂ)) ≅ Z(𝔤_ℂ)` it is the lower Verma
character of `(ν - ρ) ∘ τ`, with `ρ = rhoCoeff ν`. -/
theorem infinitesimalCharacter_cartanForm {ν : Fin n → ℂ} {τ : Equiv.Perm (Fin n)}
    (hτ : StrictMono fun p => (ν (τ p)).re)
    {χ : (clozelNoncompactZero n).envelopingCenter → ℂ}
    (h : (clozelNoncompactZero n).IsInfinitesimalCharacterOfParameter (clozelCartan n)
      ((· ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) ''
        (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm ν))
      (cartanForm ν ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) 0 χ)
    (z : VermaGL.center n) :
    χ (clozelCenterEquiv z) =
      VermaShifted.character n (fun p => ν (τ p) - rhoCoeff ν (τ p)) z := by
  obtain ⟨-, -, W, _, _, ρ, w, hw, hroot, hdiag, -, hcent⟩ := h
  let A : VermaGL.glU n →ₐ[ℂ] Module.End ℂ W :=
    UniversalEnvelopingAlgebra.lift ℂ (ρ.comp clozelMatrixLieEquiv.toLieHom)
  have hA (p q : Fin n) :
      A (VermaGL.unitU n p q) = ρ (clozelMatrixLieEquiv (Matrix.single p q 1)) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _
  have hfin : ((clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n)
      (cartanForm ν)).Finite := by
    rw [positiveRootsOfForm_cartanForm]
    exact (Set.toFinite _).image _
  rw [(clozelNoncompactZero n).rho_image_compactPartInclusion clozelCartan_le_realKAlgebra hfin,
    rho_positiveRootsOfForm_cartanForm] at hdiag
  have hdiag' : ∀ X : (clozelCartan n ⊓ (clozelNoncompactZero n).realKAlgebra :
        LieSubalgebra ℝ (clozelNoncompactZero n).lieAlgebra),
      ρ ((1 : ℂ) ⊗ₜ[ℝ] (X : (clozelNoncompactZero n).lieAlgebra)) w =
        ((cartanForm ν ∘ₗ (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) X -
          (cartanForm (rhoCoeff ν) ∘ₗ
            (clozelNoncompactZero n).compactPartInclusion (clozelCartan n)) X) • w :=
    fun X => hdiag X
  have key := VermaShifted.character_action_perm τ (fun p => ν (τ p) - rhoCoeff ν (τ p)) A w
    (fun p q hqp => by
      rw [hA]
      refine hroot _ ⟨rootForm (τ p) (τ q), ?_, rfl⟩ _
        ((clozelNoncompactZero n).mem_rootSpace_compactPart
          (clozelMatrixLieEquiv_single_mem_rootSpace _ _))
      rw [positiveRootsOfForm_cartanForm]
      exact ⟨(τ p, τ q), hτ hqp, rfl⟩)
    (fun p => by
      rw [hA]
      exact clozelMatrixLieEquiv_single_self_apply ρ w ν hdiag' (τ p))
    z
  have hAz : A (z : VermaGL.glU n) =
      UniversalEnvelopingAlgebra.lift ℂ ρ
        ((clozelCenterEquiv z : (clozelNoncompactZero n).envelopingCenter) :
          UniversalEnvelopingAlgebra ℂ (clozelNoncompactZero n).complexLieAlgebra) :=
    (DFunLike.congr_fun (lift_comp_map_clozelMatrixLieEquiv ρ) (z : VermaGL.glU n)).symm
  rw [hAz, hcent] at key
  exact smul_left_injective ℂ hw key

/-! ## The parameter of a highest weight -/

/-- **The Harish-Chandra parameter `wt + ρ` of a highest weight** `wt`:
`j ↦ wt_j + (n - 1)/2 - j`. -/
def weightParameter (wt : Fin n → ℤ) (j : Fin n) : ℂ :=
  (wt j : ℂ) + ((n : ℂ) - 1) / 2 - (j : ℕ)

theorem weightParameter_re (wt : Fin n → ℤ) (j : Fin n) :
    (weightParameter wt j).re = (wt j : ℝ) + ((n : ℝ) - 1) / 2 - (j : ℕ) := by
  simp [weightParameter]

/-- For antitone `wt` the real parts of `wt + ρ` decrease strictly. -/
theorem weightParameter_re_strictAnti {wt : Fin n → ℤ} (hwt : Antitone wt) :
    StrictAnti fun j => (weightParameter wt j).re := by
  intro i j hij
  simp only [weightParameter_re]
  have h1 : (wt j : ℝ) ≤ wt i := by exact_mod_cast hwt hij.le
  have h2 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
  linarith

/-- `(wt + ρ) - ρ = wt`. -/
theorem weightParameter_sub_rhoCoeff {wt : Fin n → ℤ} (hwt : Antitone wt) (j : Fin n) :
    weightParameter wt j - rhoCoeff (weightParameter wt) j = wt j := by
  rw [rhoCoeff_of_strictAnti (weightParameter_re_strictAnti hwt), weightParameter]
  ring

/-- For `μ` with strictly increasing real parts, `rhoCoeff μ j = j - (n - 1)/2`. -/
theorem rhoCoeff_of_strictMono {μ : Fin n → ℂ} (h : StrictMono fun j => (μ j).re) (j : Fin n) :
    rhoCoeff μ j = (j : ℕ) - ((n : ℂ) - 1) / 2 := by
  have h1 : (∑ k, if (μ k).re < (μ j).re then (1 : ℂ) else 0) = ((j : ℕ) : ℂ) := by
    rw [Finset.sum_boole, ← Fin.card_Iio]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact StrictMono.lt_iff_lt h
  have h2 : (∑ k, if (μ j).re < (μ k).re then (1 : ℂ) else 0) = ((n - 1 - j : ℕ) : ℂ) := by
    rw [Finset.sum_boole, ← Fin.card_Ioi]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact StrictMono.lt_iff_lt h
  rw [rhoCoeff, h1, h2, Nat.cast_sub (by omega), Nat.cast_sub (by have := j.isLt; omega)]
  push_cast
  ring

/-- A reordering `τ` of `ν` with strictly increasing real parts exists when the real parts are
distinct. -/
theorem exists_strictMono_re {ν : Fin n → ℂ} (hν : Function.Injective fun j => (ν j).re) :
    ∃ τ : Equiv.Perm (Fin n), StrictMono fun p => (ν (τ p)).re :=
  ⟨Tuple.sort fun j => (ν j).re,
    (Tuple.monotone_sort fun j => (ν j).re).strictMono_of_injective
      (hν.comp (Tuple.sort fun j => (ν j).re).injective)⟩

/-- A permutation reversing a strictly decreasing function into a strictly increasing one is the
reversal `j ↦ n - 1 - j`. -/
theorem perm_eq_rev_of_strictAnti {f : Fin n → ℝ} (hf : StrictAnti f) {σ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (f ∘ σ)) (p : Fin n) : σ p = p.rev := by
  have hmono : StrictMono fun p => (σ p).rev := fun a b hab =>
    Fin.rev_lt_rev.mpr ((StrictAnti.lt_iff_gt hf).mp (hσ hab))
  have hrange : Set.range (fun p => (σ p).rev) = Set.range (id : Fin n → Fin n) := by
    rw [Set.range_id, Set.range_eq_univ]
    intro q
    exact ⟨σ.symm q.rev, by simp⟩
  have := congrFun ((hmono.range_inj_of_wellFoundedLT strictMono_id).mp hrange) p
  rw [← Fin.rev_rev (σ p)]
  exact congrArg Fin.rev this

/-- **The lower Verma character of a sorted parameter.** Let `wt` be antitone and let `τ` order
`ν` with strictly increasing real parts. The lower Verma character of `(ν - ρ) ∘ τ` is the lower
Verma character of the reversed weight `wt ∘ rev` if and only if `ν` is a reordering of the
parameter `wt + ρ`. -/
theorem character_eq_weight_iff {wt : Fin n → ℤ} (hwt : Antitone wt) {ν : Fin n → ℂ}
    {τ : Equiv.Perm (Fin n)} (hτ : StrictMono fun p => (ν (τ p)).re) :
    VermaShifted.character n (fun p => ν (τ p) - rhoCoeff ν (τ p)) =
        VermaShifted.character n (fun p => (wt p.rev : ℂ)) ↔
      ∃ π : Equiv.Perm (Fin n), ν = weightParameter wt ∘ π := by
  have hρ (p : Fin n) : rhoCoeff ν (τ p) = (p : ℕ) - ((n : ℂ) - 1) / 2 := by
    rw [← rhoCoeff_comp]
    exact rhoCoeff_of_strictMono hτ p
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := (VermaShifted.character_eq_iff _ _).mp h
    refine ⟨τ.symm.trans (σ.trans Fin.revPerm), funext fun j => ?_⟩
    obtain ⟨p, rfl⟩ := τ.surjective j
    have h1 := hσ p
    simp only [hρ] at h1
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Fin.revPerm_apply, weightParameter, Fin.val_rev]
    rw [Nat.cast_sub (by have := (σ p).isLt; omega)]
    push_cast
    linear_combination h1
  · rintro ⟨π, rfl⟩
    have hrev := perm_eq_rev_of_strictAnti (weightParameter_re_strictAnti hwt)
      (σ := τ.trans π) hτ
    congr 1
    funext p
    have hp : π (τ p) = p.rev := hrev p
    simp only [Function.comp_apply]
    rw [rhoCoeff_comp, hp, weightParameter_sub_rhoCoeff hwt]

end Langlands.RealReductive
