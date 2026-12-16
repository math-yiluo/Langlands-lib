import Langlands.Covering.KazhdanPatterson.KPArtinianPowerRoot

/-! # Descent of matrix powers without regularity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands _root_.Polynomial Module
open NumberField IsDedekindDomain Filter Global.AdelicFunctoriality
open scoped Classical

variable {F : Type*} [Field F] {r n : ℕ} {c : ℤ}

/-- An eigenvalue of an `n`-th power is itself an `n`-th power if the
dimension of the eigenspace is coprime to `n`. -/
theorem pow_of_eigenvalue_pow {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (f : End F M) {a : F}
    (hc : (finrank F ((f ^ n).eigenspace a)).Coprime n) : ∃ b : F, b ^ n = a := by
  let S := (f ^ n).eigenspace a
  have hf : ∀ x ∈ S, f x ∈ S := fun _ hx =>
    End.mapsTo_genEigenspace_of_comm ((Commute.refl f).pow_left n) a 1 hx
  have he : f.restrict hf ^ n = a • (LinearMap.id : End F S) := by
    rw [End.pow_restrict]
    exact End.restrict_eigenspace (f ^ n) a
  refine (pow_mem_range_pow_of_coprime hc a).mp ⟨LinearMap.det (f.restrict hf), ?_⟩
  change LinearMap.det (f.restrict hf) ^ n = a ^ finrank F S
  rw [← map_pow, he, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- The coprimalities in Mezo's first assumption apply to every nonzero
eigenspace, including after scalar extension. -/
theorem pow_of_root_charpoly_pow (h1 : KPMezoAssumptionOne n r c)
    {L : Type*} [Field L] (j : F →+* L) (g : GeneralLinear r F)
    {x : GeneralLinear r F} (hx : x ^ n = g) {a : L} (ha : g.val.charpoly.eval₂ j a = 0) :
    ∃ b : L, b ^ n = a := by
  let f : End L (Fin r → L) := Matrix.toLin' (x.val.map j)
  have he : (f ^ n).HasEigenvalue a := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, IsRoot.def]
    unfold f
    rw [← Matrix.toLin'_pow, Matrix.charpoly_toLin', ← Matrix.map_pow,
      ← Units.val_pow_eq_pow_val, hx, Matrix.charpoly_map, eval_map]
    exact ha
  apply pow_of_eigenvalue_pow (n := n) f
  let S := (f ^ n).eigenspace a
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr he
  have hle : finrank L S ≤ r := by simpa using S.finrank_le
  rcases (show 1 ≤ finrank L S from finrank_pos).eq_or_lt with h | h
  · change (finrank L S).Coprime n
    rw [← h]
    exact Nat.coprime_one_left _
  exact (h1 _ h hle).1.symm

variable [NeZero n]

private theorem eval_residue_root (g : GeneralLinear r F)
    (m : MaximalSpectrum (AdjoinRoot g.val.charpoly)) :
    g.val.charpoly.eval₂ (algebraMap F (AdjoinRoot g.val.charpoly ⧸ m.asIdeal))
      (Ideal.Quotient.mk m.asIdeal (AdjoinRoot.root g.val.charpoly)) = 0 := by
  let j := Ideal.Quotient.mk m.asIdeal
  rw [show algebraMap F (AdjoinRoot g.val.charpoly ⧸ m.asIdeal) =
      j.comp (algebraMap F (AdjoinRoot g.val.charpoly)) from rfl, ← hom_eval₂]
  exact (congrArg j (AdjoinRoot.eval₂_root _)).trans (map_zero j)

/-- For arbitrary invertible matrices the power condition can be tested in
the characteristic polynomial algebra under the rank coprimalities. -/
theorem kpCharpolyPower_iff_gl_pow [CharZero F] (h1 : KPMezoAssumptionOne n r c)
    (g : GeneralLinear r F) : kpCharpolyPower n g ↔ ∃ x : GeneralLinear r F, x ^ n = g := by
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := h.exists_root
    exact ⟨x, hx⟩
  rintro ⟨x, hx⟩
  apply (kpCharpolyPower_iff g).mpr
  intro m
  let := Ideal.Quotient.field m.asIdeal
  exact pow_of_root_charpoly_pow h1 _ g hx (eval_residue_root g m)

variable {K : Type*} [Field K] [NumberField K]

/-- Local power support outside a finite set of finite places. -/
def kpAlmostEverywherePower (n : ℕ) (g : GeneralLinear r K) : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
    ∃ x : GeneralLinear r (v.adicCompletion K), x ^ n = baseChange K (v.adicCompletion K) r g

/-- Local powers at almost all places yield a root in the rational
characteristic polynomial algebra even in the presence of repeated factors. -/
theorem kpCharpolyPower_of_eventually_pow (hζ : (primitiveRoots n K).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (g : GeneralLinear r K)
    (h : kpAlmostEverywherePower n g) :
    kpCharpolyPower n g := by
  unfold kpAlmostEverywherePower at h
  apply (kpCharpolyPower_iff g).mpr
  intro m
  let R := AdjoinRoot g.val.charpoly
  let L := R ⧸ m.asIdeal
  let : Module.Finite K R := g.val.charpoly_monic.finite_adjoinRoot
  let : Field L := Ideal.Quotient.field m.asIdeal
  let : NumberField L := NumberField.of_module_finite K L
  have hζL : (primitiveRoots n L).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨_, (mem_primitiveRoots (NeZero.pos n)).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots hζ).map_of_injective (algebraMap K L).injective)⟩
  let u : Lˣ := ((isUnit_charpolyRoot g).map (Ideal.Quotient.mk m.asIdeal)).unit
  have hu : g.val.charpoly.eval₂ (algebraMap K L) u.val = 0 := eval_residue_root g m
  have hlocal : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite,
      ∃ b : w.adicCompletion L, b ^ n = algebraMap L (w.adicCompletion L) u.val := by
    filter_upwards [(tendsto_under_cofinite (K := K) (L := L)).eventually h] with w hw
    let v := w.under (𝓞 K)
    obtain ⟨x, hx⟩ := hw
    let y := baseChange K (v.adicCompletion K) r g
    let j := FiniteExtension.completionMap v w
    let i := algebraMap L (w.adicCompletion L)
    have hj : j.comp (algebraMap K (v.adicCompletion K)) = i.comp (algebraMap K L) := by
      apply RingHom.ext
      intro z
      exact FiniteExtension.completionMap_coe v w z
    have hy : y.val.charpoly = g.val.charpoly.map (algebraMap K (v.adicCompletion K)) :=
      Matrix.charpoly_map _ _
    apply pow_of_root_charpoly_pow h1 j y hx
    rw [hy, eval₂_map, hj, ← hom_eval₂, hu, map_zero]
  obtain ⟨b, hb⟩ := Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow
    (NeZero.ne n) hζL (a := u) hlocal
  exact ⟨b.val, (Units.val_pow_eq_pow_val b n).symm.trans (congrArg Units.val hb)⟩

end Langlands.KazhdanPatterson
