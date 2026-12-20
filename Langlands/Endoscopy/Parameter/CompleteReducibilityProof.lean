import Langlands.Endoscopy.Parameter.CompleteReducibilityStatement
import Langlands.LocalFactor.CommonClosureIntermediateWeil
import Langlands.Weil.Local.ContinuityProof
import Langlands.Weil.Representation.FiniteIndexRestrictionSemisimplicityProof
import Langlands.Weil.CommutingSemisimplicityProof
import Langlands.Endoscopy.Parameter.DeligneExtension
import Langlands.Endoscopy.Parameter.TemperedSpecialization
import Langlands.Group.StarPolarIwasawa
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Complete reducibility on the full parameter groups -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure
open Langlands.Weil Local FiniteIndexRestrictionSemisimplicity

universe u

namespace CompleteReducibility

private theorem of_finite_inertia {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : G →* Degree) (t : G) (ht : d t = Multiplicative.ofAdd (1 : ℤ))
    (ρ : Representation ℂ G V) (hi : (Set.range (ρ.comp d.ker.subtype)).Finite)
    (hs : ∀ g, Module.End.IsSemisimple (ρ g)) : ρ.IsSemisimpleRepresentation := by
  classical
  let H := ρ.ker ⊔ Subgroup.zpowers t
  let S := Set.range (ρ.comp d.ker.subtype)
  let : Finite S := hi.to_subtype
  let r : S → d.ker := fun s => s.property.choose
  have hH : H.FiniteIndex := by
    have : Finite (G ⧸ H) := by
      refine Finite.of_surjective (fun s : S => (QuotientGroup.mk (r s : G) : G ⧸ H)) ?_
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let n := (d x).toAdd
      have ht' : d (t ^ n) = d x := by simp [n, map_zpow, ht, ← ofAdd_zsmul]
      let i : d.ker := ⟨x * (t ^ n)⁻¹, by simp [MonoidHom.mem_ker, ht']⟩
      let s : S := ⟨ρ i, i, rfl⟩
      have hr : ρ (r s) = ρ i := s.property.choose_spec
      refine ⟨s, QuotientGroup.eq.mpr ?_⟩
      have hk : (r s : G)⁻¹ * i ∈ ρ.ker := by
        rw [MonoidHom.mem_ker, map_mul, ← hr, ← map_mul, inv_mul_cancel, map_one]
      have hh : (r s : G)⁻¹ * i * t ^ n ∈ H := H.mul_mem
        ((show ρ.ker ≤ H from le_sup_left) hk) ((show Subgroup.zpowers t ≤ H from le_sup_right)
          (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩))
      simpa [i, mul_assoc] using hh
    exact Subgroup.finiteIndex_of_finite_quotient
  have mem (g : H) : ∃ a : ℤ, ρ g = ρ (t ^ a) := by
    obtain ⟨k,hk,b,hb,e⟩ := Subgroup.mem_sup_of_normal_left.mp g.property
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨a, by rw [← e, map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
  apply (representationFiniteIndexRestrictionSemisimplicity G H V ρ).mp
  refine (commutingSemisimplicity _ ?_).mpr (fun g => hs g)
  intro g h
  obtain ⟨a, ha⟩ := mem g
  obtain ⟨b, hb⟩ := mem h
  change Commute (ρ g) (ρ h)
  rw [ha, hb]
  exact (((Commute.refl t).zpow_left a).zpow_right b).map ρ

private theorem weil {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {n : ℕ} (φ : weilSubgroup F E →* ComplexGL n) (hc : Continuous φ)
    (hs : SemisimpleOnWeil φ) : (matrixObject φ).representation.IsSemisimpleRepresentation := by
  let K := E.asPadicField (p := p)
  let e := standaloneWeilEquiv F E
  let f := φ.comp e.toMulEquiv.toMonoidHom
  have hf : (matrixObject f).IsContinuous := by
    let V := Fin n → ℂ
    let := moduleTopology ℂ (Module.End ℂ V)
    let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
    let : IsModuleTopology ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      inferInstanceAs (IsModuleTopology ℂ (Fin n → Fin n → ℂ))
    exact (IsModuleTopology.continuous_of_linearMap
      (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toLinearMap).comp
        (Units.continuous_val.comp (hc.comp e.continuous))
  have h := localWeilContinuity K (matrixObject f)
  have hi := (h.2.2.2.2.mp (h.2.2.1.mp hf)).1
  have he : Set.range (matrixObject f).representation = Set.range (matrixObject φ).representation := by
    exact e.surjective.range_comp (matrixObject φ).representation
  apply (isSemisimpleRepresentation_iff_of_range_eq _ _ he).mp
  exact of_finite_inertia (localDegree K).toMonoidHom (localGeometricFrobenius K)
    (localGeometricFrobenius_degree K) _ hi (fun g => hs (e g))

open Polynomial DeligneExtension
section CompactForm
open scoped ComplexConjugate

private abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def inc : SU →* SL₂ where
  toFun k := ⟨k.val, k.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem su_topology : IsTopologicalGroup SU where
  continuous_mul := by
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.star _

private theorem su_compact : CompactSpace SU := by
  apply isCompact_iff_compactSpace.mp
  exact Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup.inter_right
    (show IsClosed {U : Matrix (Fin 2) (Fin 2) ℂ | U.det = 1} from
      isClosed_eq continuous_id.matrix_det continuous_const)

/-- Clearing a common denominator after substituting a rational curve. -/
private theorem clear_denom {ι : Type*} (N : ι → ℂ[X]) (D : ℂ[X]) (P : MvPolynomial ι ℂ) :
    ∃ (k : ℕ) (p : ℂ[X]), ∀ t : ℂ, D.eval t ≠ 0 →
      p.eval t = D.eval t ^ k * MvPolynomial.eval (fun i => (N i).eval t / D.eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add P Q ih jh =>
    obtain ⟨k,p,hp⟩ := ih
    obtain ⟨l,q,hq⟩ := jh
    refine ⟨k+l, D^l*p + D^k*q, fun t ht => ?_⟩
    rw [eval_add, eval_mul, eval_mul, eval_pow, eval_pow, hp t ht, hq t ht, map_add, pow_add]
    ring
  | mul_X P i ih =>
    obtain ⟨k,p,hp⟩ := ih
    refine ⟨k+1, p*N i, fun t ht => ?_⟩
    rw [eval_mul, hp t ht, map_mul, MvPolynomial.eval_X, pow_succ]
    field_simp

private def cayley (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1-x*y)/(1+x*y), 2*x/(1+x*y); -(2*y)/(1+x*y), (1-x*y)/(1+x*y)]

private theorem den_ne (x : ℂ) : 1 + x * conj x ≠ 0 := by
  rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg x)).ne'

private theorem cayley_mem (x : ℂ) : cayley x (conj x) ∈ SU := by
  have h := den_ne x
  have h' : 1 + conj x * x ≠ 0 := by rw [mul_comm]; exact h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, cayley, mul_comm (conj x) x, map_ofNat] <;>
      field_simp [h, h'] <;> ring
  · simp [cayley, Matrix.det_fin_two]
    field_simp
    ring

/-- The compact form detects polynomial identities on the upper root group. -/
private theorem zero_upper {f : SL₂ → ℂ} (hf : Regular f) (h : ∀ k : SU, f (inc k) = 0)
    (z : ℂ) : f (deligneRoot z) = 0 := by
  obtain ⟨P,hP⟩ := hf
  let x : ℂ[X] := C (z/4) * (1 + C Complex.I * X)
  let y : ℂ[X] := C (conj z/4) * (1 - C Complex.I * X)
  let D := 1 + x*y
  let N : Matrix (Fin 2) (Fin 2) ℂ[X] := !![1-x*y, 2*x; -(2*y), 1-x*y]
  obtain ⟨m,p,hp⟩ := clear_denom (fun i => N i.1 i.2) D P
  have he (t : ℂ) : (fun i : Fin 2 × Fin 2 => (N i.1 i.2).eval t / D.eval t) =
      fun i => cayley (x.eval t) (y.eval t) i.1 i.2 := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [N, D, cayley]
  have hp0 : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨r,rfl⟩
    have hy : y.eval (r : ℂ) = conj (x.eval (r : ℂ)) := by simp [y, x, sub_eq_add_neg, map_ofNat]
    have hd : D.eval (r : ℂ) ≠ 0 := by
      simpa only [D, eval_add, eval_one, eval_mul, hy] using den_ne (x.eval (r : ℂ))
    let k : SU := ⟨_, cayley_mem (x.eval (r : ℂ))⟩
    change p.eval (r : ℂ) = 0
    rw [hp _ hd, he, hy]
    change _ * MvPolynomial.eval (entries (inc k)) P = 0
    rw [← hP, h, mul_zero]
  have hx : x.eval (-Complex.I) = z/2 := by simp [x]; ring
  have hy : y.eval (-Complex.I) = 0 := by simp [y]
  have hd : D.eval (-Complex.I) = 1 := by simp [D, hy]
  have ht := hp (-Complex.I) (by rw [hd]; exact one_ne_zero)
  rw [hp0, eval_zero, he, hd, one_pow, one_mul, hx, hy] at ht
  have hz : cayley (z/2) 0 = (deligneRoot z).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cayley, deligneRoot]
    ring
  rw [hz] at ht
  rw [hP]
  exact ht.symm

private theorem generate (P : SL₂ → Prop) (hK : ∀ k : SU, P (inc k))
    (hU : ∀ z, P (deligneRoot z)) (hm : ∀ g h, P g → P h → P (g * h)) (g : SL₂) : P g := by
  let w : SU := ⟨!![0,-1;1,0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩
  let L : ℂ → SL₂ := fun t => ⟨!![1,0;t,1], by simp [Matrix.det_fin_two]⟩
  have hl (t : ℂ) : P (L t) := by
    have he : L t = inc w * deligneRoot (-t) * inc w⁻¹ := by
      apply Subtype.ext
      change _ = (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1,-t;0,1] *
        star !![0,-1;1,0]
      rw [Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    rw [he]
    exact hm _ _ (hm _ _ (hK w) (hU _)) (hK w⁻¹)
  have big (s : SL₂) (hc : s.val 1 0 ≠ 0) : P s := by
    let a := s.val 0 0
    let c := s.val 1 0
    let d := s.val 1 1
    have hdet := s.property
    rw [Matrix.det_fin_two] at hdet
    have he : s = deligneRoot ((a-1)/c) * L c * deligneRoot ((d-1)/c) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [deligneRoot, L, Matrix.mul_apply, Fin.sum_univ_two, a, c, d] <;>
        field_simp <;> first | ring1 | linear_combination -hdet
    rw [he]
    exact hm _ _ (hm _ _ (hU _) (hl _)) (hU _)
  by_cases hc : g.val 1 0 = 0
  · have ha : g.val 0 0 ≠ 0 := by
      intro ha
      have hd := g.property
      rw [Matrix.det_fin_two, hc, ha] at hd
      simp at hd
    have h : (inc w * g).val 1 0 ≠ 0 := by
      change ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) * g.val) 1 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using ha
    simpa using hm _ _ (hK w⁻¹) (big _ h)
  · exact big g hc

private theorem extend {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ SL₂ V) (A : Module.End ℂ V)
    (hr : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Regular (fun s => ℓ (σ s v)))
    (hk : ∀ k : SU, ∀ v, A (σ (inc k) v) = σ (inc k) (A v))
    (s : SL₂) : ∀ v, A (σ s v) = σ s (A v) := by
  refine generate (fun g => ∀ v, A (σ g v) = σ g (A v)) hk ?_ ?_ s
  · intro z v
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    have reg : Regular (fun t => ℓ (A (σ t v)) + (-1) * ℓ (σ t (A v))) :=
      (hr v (ℓ.comp A)).add ((regular_const _).mul (hr _ _))
    simpa [map_sub, sub_eq_add_neg] using zero_upper reg (by intro k; simp [hk k]) z
  · intro g h hg hh v
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, hh]

end CompactForm

open MeasureTheory
open Langlands.FiniteIndexSemisimplicity

/-- Average an equivariant projection without disturbing a commuting action. -/
private theorem average {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ SU V)
    (hc : ∀ v, Continuous fun k => σ k v)
    (S : Submodule ℂ V) (hS : ∀ k, ∀ v ∈ S, σ k v ∈ S)
    (P : Module.End ℂ V) (hp : ∀ v, P v ∈ S) (hfix : ∀ v ∈ S, P v = v) :
    ∃ A : Module.End ℂ V, (∀ v, A v ∈ S) ∧ (∀ v ∈ S, A v = v) ∧
      (∀ k v, A (σ k v) = σ k (A v)) ∧
      ∀ T : Module.End ℂ V, (∀ k, Commute T (σ k)) → (∀ v, P (T v) = T (P v)) →
        ∀ v, A (T v) = T (A v) := by
  let := su_topology
  let := su_compact
  let := borel SU
  let : BorelSpace SU := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts SU := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have hμ : μ Set.univ = 1 := Measure.haarMeasure_self (K₀ := K)
  have hσ : Continuous (fun k => (σ k).toContinuousLinearMap) := continuous_clm_apply.mpr hc
  have hint (v : V) : Integrable (fun k => conj σ P k v) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hσ.clm_apply (P.continuous_of_finiteDimensional.comp ((hc v).comp continuous_inv))
  let A : Module.End ℂ V := {
    toFun := fun v => ∫ k, conj σ P k v ∂μ
    map_add' := fun v w => by simp only [map_add, integral_add (hint v) (hint w)]
    map_smul' := fun c v => by simp only [map_smul, integral_smul, RingHom.id_apply] }
  have move (T : Module.End ℂ V) (v : V) :
      T (A v) = ∫ k, T (conj σ P k v) ∂μ :=
    ((LinearMap.toContinuousLinearMap T).integral_comp_comm (hint v)).symm
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro v
    have e : P (A v) = A v := by
      rw [move]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
        hfix _ (hS k _ (hp _)))
    rw [← e]
    exact hp _
  · intro v hv
    have e (k : SU) : conj σ P k v = v := by
      rw [conj_apply, hfix _ (hS k⁻¹ _ hv), Representation.self_inv_apply]
    change (∫ k, conj σ P k v ∂μ) = v
    simp [e, integral_const, Measure.real, hμ]
  · intro k v
    rw [move]
    change (∫ l, conj σ P l (σ k v) ∂μ) = _
    rw [← integral_mul_left_eq_self (fun l => conj σ P l (σ k v)) k]
    exact integral_congr_ae (Filter.Eventually.of_forall fun l => by
      dsimp only
      rw [conj_mul_apply, Representation.inv_self_apply])
  · intro T ht he v
    have comm (k : SU) (x : V) : T (σ k x) = σ k (T x) := DFunLike.congr_fun (ht k).eq x
    rw [move]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      change conj σ P k (T v) = T (conj σ P k v)
      rw [conj_apply, conj_apply, comm, ← he, comm])

private theorem regular_coeff {n : ℕ} (M : SL₂ → Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ i j, Regular (fun s => M s i j)) (v : Fin n → ℂ) (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    Regular (fun s => ℓ ((M s).mulVec v)) := by
  let b := Pi.basisFun ℂ (Fin n)
  have expansion (x : Fin n → ℂ) : ℓ x = ∑ i, x i * ℓ (b i) := by
    simpa only [map_sum, map_smul, b, Pi.basisFun_repr, smul_eq_mul] using
      (congrArg ℓ (b.sum_repr x)).symm
  have e : (fun s => ℓ ((M s).mulVec v)) = fun s => ∑ i, (M s).mulVec v i * ℓ (b i) :=
    funext fun _ => expansion _
  rw [e]
  apply regular_sum
  intro i
  apply Regular.mul _ (regular_const _)
  simp only [Matrix.mulVec, dotProduct]
  apply regular_sum
  exact fun j => (hm i j).mul (regular_const _)

/-- Adjoin one commuting algebraic special linear factor. -/
private theorem product {G : Type*} [Group G] {n : ℕ} (φ : G × SL₂ →* ComplexGL n)
    (h : (matrixObject (φ.comp (MonoidHom.inl G SL₂))).representation.IsSemisimpleRepresentation)
    (hr : ∀ i j, Regular (fun s => (φ (1,s)).val i j)) :
    (matrixObject φ).representation.IsSemisimpleRepresentation := by
  let V := Fin n → ℂ
  let ρ : Representation ℂ (G × SL₂) V := (matrixObject φ).representation
  let σ : Representation ℂ SL₂ V := ρ.comp (MonoidHom.inr G SL₂)
  let τ : Representation ℂ G V := ρ.comp (MonoidHom.inl G SL₂)
  let M := fun s : SL₂ => (φ (1,s)).val
  have hc (v : V) : Continuous (fun k : SU => σ (inc k) v) := by
    have hm : Continuous (fun k : SU => M (inc k)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p,hp⟩ := hr i j
      simp only [M, hp]
      apply (MvPolynomial.continuous_eval p).comp
      exact continuous_pi fun x => (continuous_apply x.2).comp
        ((continuous_apply x.1).comp continuous_subtype_val)
    exact hm.matrix_mulVec continuous_const
  refine ⟨fun W => ?_⟩
  let S : Submodule ℂ V := W.toSubmodule
  let U : Subrepresentation τ := ⟨S, fun g _ hv => W.apply_mem_toSubmodule (g,1) hv⟩
  obtain ⟨C, hC⟩ := h.exists_isCompl U
  have hSC : IsCompl S C.toSubmodule := isCompl_toSubmodule hC
  let P := S.projection C.toSubmodule hSC
  have hp : ∀ v, P v ∈ S := Submodule.projection_apply_mem hSC
  have hfix : ∀ v ∈ S, P v = v := fun _ hv => Submodule.projection_apply_of_mem_left hSC hv
  have hP (g : G) (v : V) : P (τ g v) = τ g (P v) := by
    have hw : τ g (P v) ∈ S := U.apply_mem_toSubmodule g (hp v)
    have h' : τ g (v - P v) ∈ C.toSubmodule :=
      C.apply_mem_toSubmodule g (Submodule.sub_projection_mem hSC v)
    have he : τ g v = τ g (P v) + τ g (v - P v) := by rw [← map_add, add_sub_cancel]
    rw [he, map_add, hfix _ hw, Submodule.projection_apply_of_mem_right hSC h', add_zero]
  obtain ⟨A,hA,hAf,hAk,hAt⟩ := average (σ.comp inc) hc S
    (fun k _ hv => W.apply_mem_toSubmodule (1, inc k) hv) P hp hfix
  have hAs := extend σ A (regular_coeff M hr) hAk
  have hAg (g : G) : ∀ v, A (τ g v) = τ g (A v) := by
    apply hAt _ _ (hP g)
    intro k
    exact (show Commute (g,(1 : SL₂)) (1,inc k) from by
      rw [Commute, SemiconjBy]; simp).map ρ
  have hcomm (x : G × SL₂) (v : V) : A (ρ x v) = ρ x (A v) := by
    obtain ⟨g,s⟩ := x
    have he : ρ (g,s) = τ g * σ s := by
      change ρ (g,s) = ρ (g,1) * ρ (1,s)
      rw [← map_mul]; simp
    rw [he, Module.End.mul_apply, Module.End.mul_apply, hAg, hAs]
  let K : Subrepresentation ρ := ⟨LinearMap.ker A, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hcomm, hv, map_zero]⟩
  refine ⟨K, isCompl_of_isCompl_toSubmodule ?_⟩
  have hproj := LinearMap.isCompl_of_proj (f := A.codRestrict S hA)
    (fun w => Subtype.ext (hAf w w.property))
  rwa [LinearMap.ker_codRestrict] at hproj

end CompleteReducibility

open CompleteReducibility in
/-- Complete reducibility for both full local parameter groups. -/
theorem completeReducibility : CompleteReducibilityStatement.{u} := by
  intro p _ F E n
  have hL (φ : LRep nonarchimedean (weilSubgroup F E) n) :
      (matrixObject φ.val).representation.IsSemisimpleRepresentation := by
    apply product (G := weilSubgroup F E) φ.val
    · exact weil F E _ φ.property.2.1 φ.property.1
    · exact φ.property.2.2
  refine ⟨hL, fun ψ => ?_⟩
  apply product (G := LSource nonarchimedean (weilSubgroup F E)) ψ.val
  · exact hL ⟨restrictHom ψ.val, ψ.property.1.1, ψ.property.1.2.1,
      ψ.property.1.2.2.restrictHom⟩
  · exact (swapRep ψ).property.1.2.2.restrictHom

end Langlands.Endoscopy.Parameter
