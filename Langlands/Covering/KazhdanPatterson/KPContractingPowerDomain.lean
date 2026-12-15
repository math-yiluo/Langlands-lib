import Langlands.Covering.KazhdanPatterson.KPBlockSquareStarSign
import Langlands.Covering.KazhdanPatterson.KPCompactSemisimpleOrbit
import Langlands.Covering.KazhdanPatterson.KPContractingProjector

/-! # Polynomial roots and limiting signs on contracting translates -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open JacquetLanglands (IsRegularSemisimple)
open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation _root_.Algebra

private theorem conjugate_semisimple {F R : Type} [Field F] [Ring R] [Algebra F R]
    [FiniteDimensional F R] {x : R} (hs : (lmul F R x).IsSemisimple) (u : Rˣ) :
    (lmul F R (u.val * x * (u⁻¹ : Rˣ).val)).IsSemisimple := by
  let f := (BaseChange.unitConjugationAlgEquiv (F := F) u).toAlgHom
  change (lmul F R (f x)).IsSemisimple
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
  have he : Polynomial.aeval x (minpoly F (lmul F R x)) = 0 := by
    apply lmul_injective (R := F)
    rw [← Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,he,map_zero,map_zero]

/-- A uniform neighborhood for the compact factor of a contracting translate.
The translating element and the compact subgroup may both vary. -/
def KPContractingPowerDomainStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} {ζ : F}, 0 < r →
    IsPrimitiveRoot ζ n → (n : F) ≠ 0 →
    ∃ U ∈ 𝓝 (1 : GeneralLinear r F),
    ∀ (B : BlockShape r) (a : Fin B.length → Fˣ), Function.Injective a →
    (∀ i, ∃ b : Fˣ, a i = b ^ 2) → let z := B.blockScalar F a
    ∀ e : Matrix (Fin r) (Fin r) F, IsIdempotentElem e → z.val ∈ F[e] →
      (z⁻¹ : GeneralLinear r F).val ∈ F[e] →
      Tendsto (fun j : ℕ => (z.val ^ n) ^ j) atTop (𝓝 e) →
    ∀ K : Subgroup (GeneralLinear r F), IsCompact (K : Set (GeneralLinear r F)) →
      (K : Set (GeneralLinear r F)) ⊆ U → (∀ x ∈ K, Commute x z) →
    ∀ s : GeneralLinear r F, (lmul F _ s.val).IsSemisimple →
      s.val ^ n ∈ closure (conjugationSaturation ((fun x : GeneralLinear r F => x.val * z.val ^ n) '' K)) →
      (kpPolynomialRoots F n (s.val ^ n)).Nonempty ∧
      (Even n → ∃ c : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c)

set_option maxHeartbeats 1200000 in
theorem kpContractingPowerDomain : KPContractingPowerDomainStatement := by
  intro F _ _ _ _ _ r n ζ hr hζ hn
  let R := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  have : NeZero r := ⟨hr.ne'⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h,Nat.cast_zero]))
  obtain ⟨_,V,hV,hroot⟩ := kpSmallPolynomialRoots F R n hn
  obtain ⟨W,hW,hsign⟩ : ∃ W ∈ 𝓝 (1 : R), Even n → ∀ s : G,
      s.val ^ n ∈ closure (conjugationSaturation W) →
      ∃ c : ℤˣ, ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c := by
    by_cases he : Even n
    · obtain ⟨W,hW,hw⟩ := kpSmallPowerStarSign hr hζ hn' he
      exact ⟨W,hW,fun _ => hw⟩
    · exact ⟨univ,univ_mem,fun h => (he h).elim⟩
  refine ⟨Units.val ⁻¹' (V ∩ W), (Units.continuous_val.tendsto (1 : G)) (inter_mem hV hW), ?_⟩
  intro B a hd ha z e he hz hi ht K hK hU hc s hs hpow
  have hS : IsCompact ((fun x : G => x.val * z.val ^ n) '' (K : Set G)) :=
    hK.image (Units.continuous_val.mul continuous_const)
  have hsp : (lmul F R (s ^ n).val).IsSemisimple := by
    rw [Units.val_pow_eq_pow_val,map_pow]
    exact hs.pow n
  obtain ⟨_,⟨x,hx,rfl⟩,hb⟩ := kpCompactSemisimpleOrbit F r hr _ hS (s^n) hsp hpow
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  obtain ⟨u,hu,hub⟩ := kpContractingProjector F R K hK x z e (s^n).val n hx
    ((hc x hx).map (Units.coeHom _)) he hi ht hb
  let t := u * s * u⁻¹
  have hp : conjugationHomeomorph u (s^n).val = t.val ^ n := by
    rw [← Units.val_pow_eq_pow_val,show t ^ n = u * s ^ n * u⁻¹ from conj_pow]
    rfl
  rw [hp] at hu hub
  have hz' : z.val ∈ (adjoin F ({t.val ^ n} : Set R)) := adjoin_singleton_le hu hz
  have hi' : (z⁻¹ : G).val ∈ (adjoin F ({t.val ^ n} : Set R)) := adjoin_singleton_le hu hi
  have hcl : t.val ^ n * (z⁻¹ : G).val ^ n ∈ closure (conjugationSaturation (V ∩ W)) := by
    refine closure_mono ?_ hub
    rintro _ ⟨v,rfl⟩
    exact conjugationHomeomorph_mem_conjugationSaturation v (hU hx)
  constructor
  · have hrt := kpPolynomialRoots_translate hz' hi' (hroot _
      (closure_mono (conjugationSaturation_mono inter_subset_left) hcl))
    rw [← hp] at hrt
    have H := kpPolynomialRoots_conj hrt (BaseChange.unitConjugationAlgEquiv (F := F) u⁻¹)
    change (kpPolynomialRoots F n (conjugationHomeomorph u⁻¹ (conjugationHomeomorph u (s^n).val))).Nonempty at H
    rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one, Units.val_pow_eq_pow_val] at H
  · intro hev
    have hz'' : z.val ∈ F[t.val] := adjoin_singleton_le
      ((adjoin F {t.val}).pow_mem (subset_adjoin (mem_singleton t.val)) n) hz'
    have hi'' : (z⁻¹ : G).val ∈ F[t.val] := adjoin_singleton_le
      ((adjoin F {t.val}).pow_mem (subset_adjoin (mem_singleton t.val)) n) hi'
    have hte : ((z⁻¹ * t : G).val) ^ n = t.val ^ n * (z⁻¹ : G).val ^ n := by
      rw [Units.val_mul,← (commute_of_mem_adjoin_self hi'').eq,(commute_of_mem_adjoin_self hi'').mul_pow]
    obtain ⟨c,hc'⟩ := hsign hev (z⁻¹ * t) (by
      rw [hte]
      exact closure_mono (conjugationSaturation_mono inter_subset_right) hcl)
    exact ⟨c,kpStarSignGerm_conj u s (kpBlockSquareStarSign hr hn'.ne' hev B a hd ha t
      (conjugate_semisimple hs u) hz'' c hc')⟩

end Langlands.KazhdanPatterson
