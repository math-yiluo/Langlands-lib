import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzActionFamily
import Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof
import Langlands.Representation.Smooth.Contragredient.CompactDualityProof
import Langlands.Representation.Unitary.ConjugateSpace
import Langlands.Representation.Twist.Definitions

/-! # Symmetries of the character `θ_π(f) = trace π(f)` on `C(G)`

For admissible representations with tempered coefficients, the character
`θ_π(f) = trace π(f)` of Waldspurger III.7 satisfies:

* `θ_{π'}(f) = θ_π(f)` for equivalent `π ≅ π'`;
* `θ_π(ρ(g) λ(g) f) = θ_π(f)` for a bi-invariant measure;
* `θ_{π'}(f) = θ_π(f χ)` for `π' ≅ χ ⊗ π`, where `χ` is a character with open kernel;
* `θ_{π'}(f) = conj θ_π(f̄)` for `π'` equivalent to the conjugate representation of `π`;
* `θ_{π'}(f) = θ_π(ˇf)` for `π'` equivalent to the smooth contragredient of `π`, for an
  inversion invariant measure.

The conjugate case rests on the identity `trace T̄ = conj (trace T)`, where `T̄` is a
finite-rank endomorphism `T` regarded on the conjugate space. The last section shows that a
measure satisfying the square-integrability condition of `L2Weights` for continuous weights is
finite on compact sets. On a second countable locally compact group, such a left invariant
measure is invariant under inversion if it is also right invariant. It is right invariant
when the modular character is trivial.
-/

noncomputable section

universe u v w

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal

namespace Langlands

namespace FiniteRankEnd

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The trace of a finite-rank endomorphism, computed from a basis `b` of a
finite-dimensional subspace containing its image and functionals `φ i` on `V` whose
restrictions form the dual basis. -/
theorem trace_eq_sum_of_basis (T : finiteRankEnd V) (S : Submodule ℂ V)
    [FiniteDimensional ℂ S] (h : T.val.range ≤ S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ S) (φ : ι → Module.Dual ℂ V)
    (hφ : ∀ i j, φ i (b j) = if j = i then 1 else 0) :
    trace T = ∑ i, φ i (T.val (b i)) := by
  rw [trace_eq_subspace T S h, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (φ i).comp S.subtype = b.coord i := b.ext fun j => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, hφ, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply, ← hc]
  rfl

/-- A finite-rank endomorphism factors through some `Fin n → ℂ`. -/
theorem exists_factorization (T : finiteRankEnd V) :
    ∃ (n : ℕ) (f : V →ₗ[ℂ] (Fin n → ℂ)) (g : (Fin n → ℂ) →ₗ[ℂ] V), T.val = g.comp f := by
  let b := Module.finBasis ℂ T.val.range
  refine ⟨_, b.equivFun.toLinearMap.comp T.val.rangeRestrict,
    T.val.range.subtype.comp b.equivFun.symm.toLinearMap, ?_⟩
  ext v
  simp

section Conj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugating a linear map of `n → ℂ` coordinatewise on both sides conjugates its trace. -/
theorem trace_eq_conj_of_coord (M M' : (n → ℂ) →ₗ[ℂ] (n → ℂ))
    (hM : ∀ x i, M' x i = conj (M (fun j => conj (x j)) i)) :
    LinearMap.trace ℂ _ M' = conj (LinearMap.trace ℂ _ M) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
    hM]
  have hs : (fun j => conj ((Pi.single i 1 : n → ℂ) j)) = Pi.single i 1 := by
    funext j
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [hs]

/-- A linear map `V → (n → ℂ)`, conjugated coordinatewise, as a linear map on the
conjugate space. -/
def conjSpaceToCoord (f : V →ₗ[ℂ] (n → ℂ)) : ConjSpace V →ₗ[ℂ] (n → ℂ) where
  toFun v i := conj (f ((ConjSpace.equiv V).symm v) i)
  map_add' v w := by
    funext i
    change conj (f ((ConjSpace.equiv V).symm v + (ConjSpace.equiv V).symm w) i) = _
    rw [map_add, Pi.add_apply, map_add]
    rfl
  map_smul' c v := by
    funext i
    change conj (f (conj c • (ConjSpace.equiv V).symm v) i) =
      c * conj (f ((ConjSpace.equiv V).symm v) i)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj]

/-- A linear map `(n → ℂ) → V`, precomposed with coordinatewise conjugation, as a linear map
into the conjugate space. -/
def coordToConjSpace (g : (n → ℂ) →ₗ[ℂ] V) : (n → ℂ) →ₗ[ℂ] ConjSpace V where
  toFun x := ConjSpace.equiv V (g fun i => conj (x i))
  map_add' x y := by
    have hx : (fun i => conj ((x + y) i)) = (fun i => conj (x i)) + fun i => conj (y i) := by
      funext i
      simp
    change ConjSpace.equiv V (g fun i => conj ((x + y) i)) = _
    rw [hx, map_add, map_add]
  map_smul' c x := by
    have hx : (fun i => conj ((c • x) i)) = conj c • fun i => conj (x i) := by
      funext i
      simp
    change ConjSpace.equiv V (g fun i => conj ((c • x) i)) = _
    rw [hx, map_smul, map_smulₛₗ, Complex.conj_conj]
    rfl

/-- The same additive endomorphism, regarded on the conjugate space. -/
def conjSpaceEnd (T : Module.End ℂ V) : Module.End ℂ (ConjSpace V) :=
  (ConjSpace.equiv V).toLinearMap.comp (T.comp (ConjSpace.equiv V).symm.toLinearMap)

theorem conjSpaceEnd_apply (T : Module.End ℂ V) (v : ConjSpace V) :
    conjSpaceEnd T v = ConjSpace.equiv V (T ((ConjSpace.equiv V).symm v)) :=
  rfl

omit [Fintype n] [DecidableEq n] in
theorem conjSpaceEnd_eq_comp {T : Module.End ℂ V} {f : V →ₗ[ℂ] (n → ℂ)}
    {g : (n → ℂ) →ₗ[ℂ] V} (hT : T = g.comp f) :
    conjSpaceEnd T = (coordToConjSpace g).comp (conjSpaceToCoord f) := by
  ext v
  change ConjSpace.equiv V (T ((ConjSpace.equiv V).symm v)) =
    ConjSpace.equiv V (g fun i => conj (conj (f ((ConjSpace.equiv V).symm v) i)))
  rw [hT]
  simp only [Complex.conj_conj]
  rfl

end Conj

/-- A finite-rank endomorphism regarded on the conjugate space. -/
def conjSpace (T : finiteRankEnd V) : finiteRankEnd (ConjSpace V) :=
  ⟨conjSpaceEnd T.val, by
    obtain ⟨n, f, g, hT⟩ := exists_factorization T
    rw [conjSpaceEnd_eq_comp hT]
    exact (ofFactorization (conjSpaceToCoord f) (coordToConjSpace g)).property⟩

@[simp] theorem conjSpace_val (T : finiteRankEnd V) : (conjSpace T).val = conjSpaceEnd T.val :=
  rfl

/-- The trace of a finite-rank endomorphism regarded on the conjugate space is the complex
conjugate of its trace. -/
theorem trace_conjSpace (T : finiteRankEnd V) : trace (conjSpace T) = conj (trace T) := by
  obtain ⟨n, f, g, hT⟩ := exists_factorization T
  rw [trace_eq_of_factorization T f g hT,
    trace_eq_of_factorization (conjSpace T) (conjSpaceToCoord f) (coordToConjSpace g)
      (conjSpaceEnd_eq_comp hT)]
  exact trace_eq_conj_of_coord _ _ fun x i => rfl

end FiniteRankEnd

namespace HarishChandraSchwartz

section Transport

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [Nonempty (CompactOpenSubgroup G)] {μ : Measure G} [μ.IsMulLeftInvariant] {Ξ σ : G → ℝ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

omit [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [Nonempty (CompactOpenSubgroup G)] in
/-- Tempered coefficients are transported along an equivalence. -/
theorem hasTemperedCoefficients_of_equiv (e : ρ.Equiv ρ')
    (hT : HasTemperedCoefficients Ξ σ ρ) : HasTemperedCoefficients Ξ σ ρ' := by
  intro w ℓ
  have h := hT (e.symm w) (contragredientMap e.toIntertwiningMap ℓ)
  have hfun : (fun g => (contragredientMap e.toIntertwiningMap ℓ).val (ρ g (e.symm w))) =
      fun g => ℓ.val (ρ' g w) := by
    funext g
    change ℓ.val (e.toIntertwiningMap (ρ g (e.symm w))) = _
    rw [Representation.IntertwiningMap.isIntertwining ρ ρ' e.toIntertwiningMap g]
    simp
  rwa [hfun] at h

omit [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  [Nonempty (CompactOpenSubgroup G)] in
/-- A smooth functional, pulled back along a linear map intertwining the actions of an open
subgroup, is smooth. -/
theorem comp_mem_smoothDual (H : OpenSubgroup G) (T : V →ₗ[ℂ] W)
    (hT : ∀ k ∈ H, ∀ v, T (ρ k v) = ρ' k (T v)) (ℓ : SmoothDual ρ') :
    ℓ.val ∘ₗ T ∈ smoothVectors ρ.dual := by
  obtain ⟨K, hK⟩ := ℓ.2
  refine ⟨K ⊓ H, fun k => ?_⟩
  have hk : (k : G) ∈ K ∧ (k : G) ∈ H := OpenSubgroup.mem_inf.mp k.2
  apply LinearMap.ext
  intro v
  change ℓ.val (T (ρ (k : G)⁻¹ v)) = ℓ.val (T v)
  rw [hT _ (H.inv_mem hk.2)]
  exact LinearMap.congr_fun ((Representation.mem_invariants _ _).mp hK ⟨k, hk.1⟩) (T v)

/-- If `e ∘ S = π'(f) ∘ e` for a linear equivalence `e` and a finite-rank `S`, then
`θ_{π'}(f) = trace S`. -/
theorem schwartzCharacter_eq_trace (hw : L2Weights μ Ξ σ) (hρ' : IsAdmissible ρ')
    (hT' : HasTemperedCoefficients Ξ σ ρ') {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
    (e : V₀ ≃ₗ[ℂ] W) (S : finiteRankEnd V₀) (f : Space Ξ σ)
    (h : ∀ v, e (S.val v) = schwartzAction hw hρ' hT' f (e v)) :
    schwartzCharacter hw hρ' hT' f = FiniteRankEnd.trace S := by
  rw [schwartzCharacter_apply, ← FiniteRankEnd.trace_conjugate e S]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  rw [FiniteRankEnd.conjugate_apply, h, LinearEquiv.apply_symm_apply,
    finiteRankSchwartzAction_val]

/-- Equivalent admissible representations with tempered coefficients have the same character
on `C(G)`. -/
theorem schwartzCharacter_eq_of_equiv (hw : L2Weights μ Ξ σ) (e : ρ.Equiv ρ')
    (hρ : IsAdmissible ρ) (hT : HasTemperedCoefficients Ξ σ ρ)
    (hρ' : IsAdmissible ρ') (hT' : HasTemperedCoefficients Ξ σ ρ') (f : Space Ξ σ) :
    schwartzCharacter hw hρ' hT' f = schwartzCharacter hw hρ hT f :=
  schwartzCharacter_eq_trace hw hρ' hT' e.toLinearEquiv (finiteRankSchwartzAction hw hρ hT f) f
    fun v => schwartzAction_intertwining hw hρ hρ' hT hT' e.toIntertwiningMap f v

/-- For a right invariant measure, `θ_π(ρ(g) λ(g) f) = θ_π(f)`: the character is invariant
under conjugation of the test function. -/
theorem schwartzCharacter_translate_conj [μ.IsMulRightInvariant] (hw : L2Weights μ Ξ σ)
    (ht : TranslationWeights Ξ σ) (hρ : IsAdmissible ρ) (hT : HasTemperedCoefficients Ξ σ ρ)
    (g : G) (f : Space Ξ σ) :
    schwartzCharacter hw hρ hT (Space.translate ht g g f) = schwartzCharacter hw hρ hT f := by
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (LinearMap.ext fun v => ρ.self_inv_apply g v) (LinearMap.ext fun v => ρ.inv_self_apply g v)
  refine schwartzCharacter_eq_trace hw hρ hT e (finiteRankSchwartzAction hw hρ hT f) _
    fun v => ?_
  change ρ g (schwartzAction hw hρ hT f v) =
    schwartzAction hw hρ hT (Space.translate ht g g f) (ρ g v)
  rw [schwartzAction_translate_conj hw ht hρ hT g f, Module.End.mul_apply,
    Module.End.mul_apply, ρ.inv_self_apply]

/-- `θ_{π'}(f) = θ_π(f χ)` for `π'` equivalent to the twist `χ ⊗ π` by a character `χ` with
open kernel. -/
theorem schwartzCharacter_twist (hw : L2Weights μ Ξ σ) (χ : G →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set G)) (e : (twist χ ρ).Equiv ρ')
    (hρ : IsAdmissible ρ) (hT : HasTemperedCoefficients Ξ σ ρ)
    (hρ' : IsAdmissible ρ') (hT' : HasTemperedCoefficients Ξ σ ρ') {f f' : Space Ξ σ}
    (hf : ∀ x, f' x = f x * (χ x : ℂ)) :
    schwartzCharacter hw hρ' hT' f = schwartzCharacter hw hρ hT f' := by
  have hi : ∀ x v, e.toLinearEquiv ((χ x : ℂ) • ρ x v) = ρ' x (e.toLinearEquiv v) :=
    fun x v => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x v
  have he : ∀ x v, e.toLinearEquiv (ρ x v) = (χ x : ℂ)⁻¹ • ρ' x (e.toLinearEquiv v) :=
    fun x v => by
      rw [← hi, map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  refine schwartzCharacter_eq_trace hw hρ' hT' e.toLinearEquiv
    (finiteRankSchwartzAction hw hρ hT f') f fun v => ext_smoothDual hρ'.1 fun ℓ => ?_
  let H : OpenSubgroup G := ⟨χ.ker, hχ⟩
  have hH : ∀ k ∈ H, ∀ v, e.toLinearEquiv.toLinearMap (ρ k v) =
      ρ' k (e.toLinearEquiv.toLinearMap v) := fun k hk v => by
    change e.toLinearEquiv (ρ k v) = ρ' k (e.toLinearEquiv v)
    have hk' : χ k = 1 := hk
    rw [he, hk', Units.val_one, inv_one, one_smul]
  let ℓ' : SmoothDual ρ := ⟨ℓ.val ∘ₗ e.toLinearEquiv.toLinearMap,
    comp_mem_smoothDual H _ hH ℓ⟩
  change ℓ'.val (schwartzAction hw hρ hT f' v) = _
  rw [schwartzAction_eval, schwartzAction_eval]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f' x * ℓ.val (e.toLinearEquiv (ρ x v)) = f x * ℓ.val (ρ' x (e.toLinearEquiv v))
  rw [hf, he, map_smul, smul_eq_mul, mul_assoc, ← mul_assoc (χ x : ℂ),
    mul_inv_cancel₀ (Units.ne_zero _), one_mul]

/-- `θ_{π'}(f) = conj θ_π(f̄)` for `π'` equivalent to the conjugate representation of `π`. -/
theorem schwartzCharacter_conj (hw : L2Weights μ Ξ σ) (e : (ConjSpace.rep ρ).Equiv ρ')
    (hρ : IsAdmissible ρ) (hT : HasTemperedCoefficients Ξ σ ρ)
    (hρ' : IsAdmissible ρ') (hT' : HasTemperedCoefficients Ξ σ ρ') {f f' : Space Ξ σ}
    (hf : ∀ x, f' x = conj (f x)) :
    schwartzCharacter hw hρ' hT' f = conj (schwartzCharacter hw hρ hT f') := by
  rw [schwartzCharacter_apply hw hρ hT, ← FiniteRankEnd.trace_conjSpace]
  refine schwartzCharacter_eq_trace hw hρ' hT' e.toLinearEquiv
    (FiniteRankEnd.conjSpace (finiteRankSchwartzAction hw hρ hT f')) f
    fun v => ext_smoothDual hρ'.1 fun ℓ => ?_
  have hi : ∀ x w, e.toLinearEquiv (ConjSpace.rep ρ x w) = ρ' x (e.toLinearEquiv w) :=
    fun x w => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x w
  let ℓ' : Module.Dual ℂ V :=
    { toFun := fun u => conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V u)))
      map_add' := fun u₁ u₂ => by simp only [map_add]
      map_smul' := fun c u => by
        change conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V (c • u)))) =
          c * conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V u)))
        rw [map_smulₛₗ, map_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_conj] }
  have hℓ' : ℓ' ∈ smoothVectors ρ.dual := by
    obtain ⟨K, hK⟩ := ℓ.2
    refine ⟨K, fun k => LinearMap.ext fun u => ?_⟩
    change conj (ℓ.val (e.toLinearEquiv (ConjSpace.rep ρ (k : G)⁻¹ (ConjSpace.equiv V u)))) =
      conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V u)))
    rw [hi]
    exact congrArg conj (LinearMap.congr_fun ((Representation.mem_invariants _ _).mp hK k) _)
  have h₁ : ℓ.val (e.toLinearEquiv ((FiniteRankEnd.conjSpace
      (finiteRankSchwartzAction hw hρ hT f')).val v)) =
      conj ((⟨ℓ', hℓ'⟩ : SmoothDual ρ).val
        (schwartzAction hw hρ hT f' ((ConjSpace.equiv V).symm v))) := by
    change _ = conj (conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V
      (schwartzAction hw hρ hT f' ((ConjSpace.equiv V).symm v))))))
    rw [Complex.conj_conj]
    rfl
  change ℓ.val (e.toLinearEquiv ((FiniteRankEnd.conjSpace
      (finiteRankSchwartzAction hw hρ hT f')).val v)) =
    ℓ.val (schwartzAction hw hρ' hT' f (e.toLinearEquiv v))
  rw [h₁, schwartzAction_eval hw hρ hT, schwartzAction_eval hw hρ' hT', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change conj (f' x * conj (ℓ.val (e.toLinearEquiv (ConjSpace.equiv V
      (ρ x ((ConjSpace.equiv V).symm v)))))) = f x * ℓ.val (ρ' x (e.toLinearEquiv v))
  rw [hf, map_mul, Complex.conj_conj, Complex.conj_conj]
  exact congrArg (fun z => f x * ℓ.val z) (hi x v)

end Transport

section Contragredient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  [Nonempty (CompactOpenSubgroup G)] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  {Ξ σ : G → ℝ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

/-- `θ_{π'}(f) = θ_π(ˇf)`, `ˇf(x) = f(x⁻¹)`, for `π'` equivalent to the smooth contragredient
of `π` and an inversion invariant measure. -/
theorem schwartzCharacter_smoothContragredient (hw : L2Weights μ Ξ σ)
    (e : (smoothContragredient ρ).Equiv ρ') (hρ : IsAdmissible ρ)
    (hT : HasTemperedCoefficients Ξ σ ρ) (hρ' : IsAdmissible ρ')
    (hT' : HasTemperedCoefficients Ξ σ ρ') {f f' : Space Ξ σ} (hf : ∀ x, f' x = f x⁻¹) :
    schwartzCharacter hw hρ' hT' f = schwartzCharacter hw hρ hT f' := by
  have hρ₁ : IsAdmissible (smoothContragredient ρ) :=
    isAdmissible_smoothContragredient_of_compact_cofinal CompactOpenSubgroup.cofinal ρ hρ
  have hT₁ : HasTemperedCoefficients Ξ σ (smoothContragredient ρ) :=
    hasTemperedCoefficients_of_equiv e.symm hT'
  rw [schwartzCharacter_eq_of_equiv hw e hρ₁ hT₁ hρ' hT' f]
  obtain ⟨K, hK⟩ := (mem_schwartzSubmodule_iff Ξ σ).mp (Space.coe_mem f)
  have hfl : ∀ k ∈ K.toSubgroup, ∀ x, f (k * x) = f x := fun k hk x => by
    simpa using hK.1 k hk 1 (one_mem _) x
  have hf'l : ∀ k ∈ K.toSubgroup, ∀ x, f' (k * x) = f' x := fun k hk x => by
    rw [hf, hf, mul_inv_rev]
    simpa using hK.1 1 (one_mem _) k⁻¹ (K.toSubgroup.inv_mem hk) x⁻¹
  have : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K.1
  have : FiniteDimensional ℂ
      (fixedVectors (V := SmoothDual ρ) (smoothContragredient ρ) K.toSubgroup) := hρ₁.2 K.1
  let b := Module.finBasis ℂ (fixedVectors ρ K.toSubgroup)
  let R := LinearEquiv.ofBijective (smoothDualFixedRestriction ρ K.toSubgroup)
    (smoothDualFixedRestriction_bijective ρ hρ.1 K.1 K.2)
  let B := b.dualBasis.map R.symm
  have hBb : ∀ i j, (B i).val.val (b j) = if j = i then 1 else 0 := fun i j => by
    change R (B i) (b j) = _
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]
  have hr₁ : (finiteRankSchwartzAction hw hρ₁ hT₁ f).val.range ≤
      fixedVectors (V := SmoothDual ρ) (smoothContragredient ρ) K.toSubgroup := by
    rintro _ ⟨w, rfl⟩
    exact schwartzAction_mem_fixedVectors hw hρ₁ hT₁ hfl w
  have hr₂ : (finiteRankSchwartzAction hw hρ hT f').val.range ≤
      fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨w, rfl⟩
    exact schwartzAction_mem_fixedVectors hw hρ hT hf'l w
  have h₁ : FiniteRankEnd.trace (finiteRankSchwartzAction hw hρ₁ hT₁ f) =
      ∑ i, (smoothBidual hρ.1 (b i : V)).val (schwartzAction hw hρ₁ hT₁ f (B i)) :=
    FiniteRankEnd.trace_eq_sum_of_basis _ _ hr₁ B _
      fun i j => (hBb j i).trans (if_congr eq_comm rfl rfl)
  have h₂ : FiniteRankEnd.trace (finiteRankSchwartzAction hw hρ hT f') =
      ∑ i, (B i).val.val (schwartzAction hw hρ hT f' (b i)) :=
    FiniteRankEnd.trace_eq_sum_of_basis _ _ hr₂ b _ hBb
  rw [schwartzCharacter_apply, schwartzCharacter_apply, h₁, h₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [schwartzAction_eval hw hρ₁ hT₁, schwartzAction_eval hw hρ hT,
    ← integral_inv_eq_self (fun x => f' x * (B i).val.val (ρ x (b i : V))) μ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f x * (B i).val.val (ρ x⁻¹ (b i : V)) = f' x⁻¹ * (B i).val.val (ρ x⁻¹ (b i : V))
  rw [hf, inv_inv]

end Contragredient

section Measure

/-- For continuous weights, a measure satisfying `L2Weights` is finite on compact sets: on a
nonempty compact set the positive continuous function `Ξ² (1 + σ)^{-d}` is bounded below by a
positive constant. -/
theorem L2Weights.isFiniteMeasureOnCompacts {G : Type u} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} {Ξ σ : G → ℝ}
    (hw : L2Weights μ Ξ σ) (hΞ : Continuous Ξ) (hσ : Continuous σ) :
    IsFiniteMeasureOnCompacts μ := by
  obtain ⟨d, hd⟩ := hw.square
  refine ⟨fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : ∀ g, 0 < 1 + σ g := fun g => by linarith [hw.nonneg g]
  have hcont : Continuous fun g => Ξ g ^ 2 * (1 + σ g) ^ (-d) :=
    (hΞ.pow 2).mul ((continuous_const.add hσ).rpow_const fun g => Or.inl (h1 g).ne')
  obtain ⟨x, -, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < Ξ x ^ 2 * (1 + σ x) ^ (-d) :=
    mul_pos (pow_pos (hw.pos x) 2) (Real.rpow_pos_of_pos (h1 x) _)
  have hle : ENNReal.ofReal (Ξ x ^ 2 * (1 + σ x) ^ (-d)) * μ K ≤
      ∫⁻ g, ENNReal.ofReal (Ξ g ^ 2 * (1 + σ g) ^ (-d)) ∂μ :=
    calc ENNReal.ofReal (Ξ x ^ 2 * (1 + σ x) ^ (-d)) * μ K
        = ∫⁻ _ in K, ENNReal.ofReal (Ξ x ^ 2 * (1 + σ x) ^ (-d)) ∂μ :=
          (setLIntegral_const K _).symm
      _ ≤ ∫⁻ g in K, ENNReal.ofReal (Ξ g ^ 2 * (1 + σ g) ^ (-d)) ∂μ :=
        setLIntegral_mono (ENNReal.measurable_ofReal.comp hcont.measurable)
          fun g hg => ENNReal.ofReal_le_ofReal (hmin hg)
      _ ≤ _ := setLIntegral_le_lintegral K _
  exact ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top hd.ne hle)
    (ENNReal.ofReal_pos.mpr hpos).ne'

/-- On a second countable locally compact group, a left and right invariant measure that is
finite on compact sets is invariant under inversion. -/
theorem isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  have hμ : μ = Measure.haarScalarFactor μ Measure.haar • Measure.haar :=
    Measure.isMulLeftInvariant_eq_smul μ Measure.haar
  by_cases h0 : Measure.haarScalarFactor μ Measure.haar = 0
  · rw [h0, zero_smul] at hμ
    exact ⟨by rw [hμ]; exact Measure.map_zero _⟩
  have : μ.IsHaarMeasure := by
    rw [hμ]
    exact Measure.IsHaarMeasure.nnreal_smul _ h0
  constructor
  let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have h2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
      smul_smul, pow_two]
  have μeq : μ = c ^ 2 • μ := by
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at h2
    simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using h2
  have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hK : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [μeq]
    simp
  have hc2 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
          K.isCompact.measure_lt_top.ne).1 hK
  have hc1 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hc2
  rw [hc, hc1, one_smul]

/-- On a second countable locally compact group with trivial modular character, a left
invariant measure that is finite on compact sets is right invariant: it is a multiple of a Haar
measure, and right translation by `g` multiplies a Haar measure by the modular character at
`g`. -/
theorem isMulRightInvariant_of_modularCharacter_eq_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (h : ∀ g : G, Measure.modularCharacter g = 1) : μ.IsMulRightInvariant := by
  have hμ : μ = Measure.haarScalarFactor μ Measure.haar • Measure.haar :=
    Measure.isMulLeftInvariant_eq_smul μ Measure.haar
  refine ⟨fun g => ?_⟩
  have hg : Measure.map (· * g) (Measure.haar : Measure G) = Measure.haar := by
    rw [Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) (Measure.haar : Measure G))
      Measure.haar, ← Measure.modularCharacterFun_eq_haarScalarFactor]
    change Measure.modularCharacter g • _ = _
    rw [h g, one_smul]
  rw [hμ, Measure.map_smul _ (continuous_mul_const g).aemeasurable, hg]

/-- On a second countable locally compact group with trivial modular character, a left
invariant measure that is finite on compact sets is invariant under inversion. -/
theorem isInvInvariant_of_modularCharacter_eq_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (h : ∀ g : G, Measure.modularCharacter g = 1) : μ.IsInvInvariant :=
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one μ h
  isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ

end Measure

end HarishChandraSchwartz

end Langlands
