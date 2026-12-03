import Langlands.MathlibBase
import Langlands.Algebra.PeriodicPartialSums
import Langlands.AlgebraicGeometry.FiniteLevelFrobeniusCoordinate
import WeilConjectures.WeilSheaf.CondensedModelFiniteLevelColimit
import WeilConjectures.ZetaSeries

/-! # Normalized Frobenius primitives of locally constant torsion functions -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Function

namespace Langlands.ProEtale

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
  {A : Type*} [AddCommGroup A]

section FiniteLevel

variable {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K]

private abbrev gamma := FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k K

omit [Fintype k] [FiniteDimensional k K] in
private lemma finiteLevelGaloisMap_one : t.finiteLevelGaloisMap (1 : Gal(K/k)) = 𝟙 _ := by
  have h : CommRingCat.ofHom ((1 : Gal(K/k)) : K →+* K) = 𝟙 (CommRingCat.of K) := rfl
  apply t.finiteLevel_hom_ext K <;> simp [h]

lemma finiteLevelFrobenius_iterate_apply (n : ℕ) (y : t.finiteLevel K) :
    (t.finiteLevelFrobenius K)^[n] y = t.finiteLevelGaloisMap (gamma (k := k) (K := K) ^ n) y := by
  induction n with
  | zero => simp [finiteLevelGaloisMap_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, ← Scheme.Hom.finiteLevelGaloisMap_comp]
    rfl

lemma finiteLevelFrobenius_iterate_finrank (y : t.finiteLevel K) :
    (t.finiteLevelFrobenius K)^[Module.finrank k K] y = y := by
  have : Finite K := Module.finite_of_finite k
  have hd : orderOf (gamma (k := k) (K := K)) = Module.finrank k K := by
    rw [gamma, FiniteField.geometricFrobeniusAlgEquivOfAlgebraic_eq_inv, orderOf_inv,
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  have hpow : gamma (k := k) (K := K) ^ Module.finrank k K = 1 :=
    hd ▸ pow_orderOf_eq_one (gamma (k := k) (K := K))
  rw [finiteLevelFrobenius_iterate_apply, hpow, finiteLevelGaloisMap_one]
  rfl

/-- A torsion-valued locally constant function with period `P` on a split finite level of
 degree `E * P` has a locally constant Frobenius primitive normalized on the given section. -/
theorem exists_locallyConstant_primitive_finiteLevel
    (s : X ⟶ t.finiteLevel K) (hs : s ≫ t.finiteLevelProj K = 𝟙 X)
    {E P : ℕ} (hdegree : Module.finrank k K = E * P) (a : LocallyConstant (t.finiteLevel K) A)
    (ha : ∀ y, a ((t.finiteLevelFrobenius K)^[P] y) = a y) (hE : ∀ y, E • a y = 0) :
    ∃ b : LocallyConstant (t.finiteLevel K) A,
      (∀ x, b (s x) = 0) ∧ ∀ y, b (t.finiteLevelFrobenius K y) - b y = a y := by
  let p := t.finiteLevelProj K
  let T : t.finiteLevel K → t.finiteLevel K := t.finiteLevelFrobenius K
  let i := finiteLevelCoordinate t s hs
  let seq (y : t.finiteLevel K) (n : ℕ) := a (T^[n] (s (p y)))
  let b (y : t.finiteLevel K) := partialSums (seq y) (i y).val
  have hi := isLocallyConstant_finiteLevelCoordinate t s hs
  have hseq (n : ℕ) : IsLocallyConstant (fun y ↦ seq y n) :=
    a.isLocallyConstant.comp_continuous (((t.finiteLevelFrobenius K).base.hom.continuous.iterate n).comp
      (s.base.hom.continuous.comp p.base.hom.continuous))
  have hsum (n : ℕ) : IsLocallyConstant (fun y ↦ partialSums (seq y) n) := by
    induction n with
    | zero => exact IsLocallyConstant.of_constant _ fun _ _ ↦ by simp only [partialSums_zero]
    | succ n ih => simpa only [partialSums_succ] using ih.comp₂ (hseq n) (· + ·)
  have hb : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq b).mpr
    intro y
    filter_upwards [hi.eventually_eq y, (hsum (i y).val).eventually_eq y] with z h₁ h₂
    change partialSums (seq z) (i z).val = partialSums (seq y) (i y).val
    change i z = i y at h₁
    rw [h₁]
    exact h₂
  refine ⟨⟨b, hb⟩, ?_, ?_⟩
  · intro x
    change partialSums (seq (s x)) (i (s x)).val = 0
    simp [i, finiteLevelCoordinate_section]
  · intro y
    have hp : p (T y) = p y := congrArg (fun m ↦ m y) (t.finiteLevelFrobenius_comp_finiteLevelProj K)
    have hseqT : seq (T y) = seq y := funext fun n ↦ by simp only [seq, hp]
    have hperiod : Function.Periodic (seq y) P := by
      intro n
      change a (T^[n + P] (s (p y))) = a (T^[n] (s (p y)))
      rw [Nat.add_comm n P, Function.iterate_add_apply]
      exact ha _
    have hpartial : Function.Periodic (partialSums (seq y)) (Module.finrank k K) := by
      rw [hdegree]
      exact periodic_partialSums hperiod (fun n ↦ hE _)
    have hiT : i (T y) = i y + 1 := finiteLevelCoordinate_frobenius t s hs y
    have : NeZero (Module.finrank k K) := ⟨Module.finrank_pos.ne'⟩
    have hcast : (((i y).val + 1 : ℕ) : ZMod (Module.finrank k K)) = i y + 1 := by simp
    have hval : (i y + 1).val = ((i y).val + 1) % Module.finrank k K := by
      rw [← hcast, ZMod.val_natCast]
    change partialSums (seq (T y)) (i (T y)).val - partialSums (seq y) (i y).val = a y
    rw [hseqT, hiT, hval, hpartial.map_mod_nat, partialSums_succ, add_sub_cancel_left]
    change a ((t.finiteLevelFrobenius K)^[(i y).val] (s (p y))) = a y
    rw [finiteLevelFrobenius_iterate_apply]
    exact congrArg a (finiteLevelCoordinate_spec t s hs y)

end FiniteLevel

section ChangeLevel

variable {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L]

omit [Fintype k] in
private lemma surjective_geometricFiberToFiniteLevel (θ : L →ₐ[k] AlgebraicClosure k) :
    Function.Surjective (t.geometricFiberToFiniteLevel θ) := by
  let g := Spec.map (CommRingCat.ofHom θ.toRingHom)
  have hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      (Scheme.specAlgebraicClosure k).hom := by
    change (Spec.map _) ≫ (Spec.map _) = Spec.map (CommRingCat.ofHom (algebraMap k _))
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact θ.commutes c
  have h : IsPullback (t.geometricFiberToFiniteLevel θ) t.geometricFiberToAlgebraicClosure
      (t.finiteLevelToSpec L) g := by
    refine IsPullback.of_right ?_ (t.geometricFiberToFiniteLevel_comp_finiteLevelToSpec θ)
      (t.isPullback_finiteLevel L)
    rw [t.geometricFiberToFiniteLevel_comp_finiteLevelProj, hg]
    exact t.isPullback_geometricFiber
  have hg' : Surjective g :=
    ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : Surjective (t.geometricFiberToFiniteLevel θ) :=
    MorphismProperty.of_isPullback h.flip hg'
  exact (t.geometricFiberToFiniteLevel θ).surjective

private def finiteLevelRestriction (ι : K →ₐ[k] L) : t.finiteLevel L ⟶ t.finiteLevel K :=
  pullback.lift (t.finiteLevelProj L)
    (t.finiteLevelToSpec L ≫ Spec.map (CommRingCat.ofHom ι.toRingHom)) (by
    have h : Spec.map (CommRingCat.ofHom ι.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) =
          Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      rw [← Spec.map_comp]
      congr 1
      ext c
      exact ι.commutes c
    rw [Category.assoc, h]
    exact pullback.condition)

omit [Fintype k] in
private lemma geometricFiberToFiniteLevel_comp_restriction
    (ι : K →ₐ[k] L) (θ : L →ₐ[k] AlgebraicClosure k) :
    t.geometricFiberToFiniteLevel θ ≫ finiteLevelRestriction t ι =
      t.geometricFiberToFiniteLevel (θ.comp ι) := by
  have h₁ : finiteLevelRestriction t ι ≫ t.finiteLevelProj K = t.finiteLevelProj L :=
    pullback.lift_fst _ _ _
  have h₂ : finiteLevelRestriction t ι ≫ t.finiteLevelToSpec K =
      t.finiteLevelToSpec L ≫ Spec.map (CommRingCat.ofHom ι.toRingHom) :=
    pullback.lift_snd _ _ _
  apply t.finiteLevel_hom_ext K
  · rw [Category.assoc, h₁]
    simp
  · rw [Category.assoc, h₂, t.geometricFiberToFiniteLevel_comp_finiteLevelToSpec_assoc,
      t.geometricFiberToFiniteLevel_comp_finiteLevelToSpec, ← Spec.map_comp]
    rfl

private lemma semiconj_geometricFiberToFiniteLevel [FiniteDimensional k K]
    (θ : K →ₐ[k] AlgebraicClosure k) :
    Function.Semiconj (t.geometricFiberToFiniteLevel θ)
      t.geometricGaloisFrobenius.asIso.hom (t.finiteLevelFrobenius K) :=
  fun x ↦ congrArg (fun m ↦ m x) (t.geometricGaloisFrobenius_hom_comp_geometricFiberToFiniteLevel θ)

end ChangeLevel

/-- Locally constant torsion functions on `X̄` admit Frobenius primitives which vanish on `s`. -/
def GeometricFiberFrobeniusTorsionPrimitive (s : X ⟶ t.geometricFiber)
    (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (E : ℕ) (_ : E ≠ 0) (a : LocallyConstant t.geometricFiber A),
    (∀ x, E • a x = 0) → ∃ b : LocallyConstant t.geometricFiber A,
      (∀ x, b (s x) = 0) ∧ ∀ x, b (t.geometricGaloisFrobenius.asIso.hom x) - b x = a x

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-- Each locally constant torsion function on the split geometric fibre has a locally
constant primitive for Frobenius minus the identity, vanishing on the section. -/
theorem exists_locallyConstant_primitive_geometricFiber
    (s : X ⟶ t.geometricFiber) (hs : s ≫ t.geometricFiberProj = 𝟙 X) :
    GeometricFiberFrobeniusTorsionPrimitive t s A := by
  intro E hE a ha
  obtain ⟨K, aK, haK, hK⟩ := t.exists_isLocallyConstant_comp_geometricFiberToFiniteLevel a.isLocallyConstant
  have := K.2
  let d := Module.finrank k K.1
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  let L := FiniteField.galoisExtension k (E * d)
  have hL : Module.finrank k L = E * d := FiniteField.finrank_galoisExtension k _ (mul_ne_zero hE hd)
  have hdL : d ∣ Module.finrank k L := by
    rw [hL]
    exact dvd_mul_left _ _
  have : Finite L := Module.finite_of_finite k
  let ι : K.1 →ₐ[k] L := (FiniteField.nonempty_algHom_iff_finrank_dvd.mpr hdL).some
  let : Algebra K.1 L := ι.toRingHom.toAlgebra
  have : IsScalarTower k K.1 L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  let θ₀ : L →ₐ[K.1] AlgebraicClosure k := IsAlgClosed.lift
  let θ : L →ₐ[k] AlgebraicClosure k := θ₀.restrictScalars k
  have hθ : θ.comp ι = K.1.val := AlgHom.ext fun c ↦ θ₀.commutes c
  let q := t.geometricFiberToFiniteLevel θ
  let r := finiteLevelRestriction t ι
  have hq : Function.Surjective q := surjective_geometricFiberToFiniteLevel t θ
  have hr : q ≫ r = t.geometricFiberToFiniteLevel K.1.val := by
    dsimp only [q, r]
    rw [geometricFiberToFiniteLevel_comp_restriction, hθ]
  let aL := LocallyConstant.comap r.base.hom (⟨aK, haK⟩ : LocallyConstant _ _)
  have hLx (x : t.geometricFiber) : aL (q x) = a x := by
    have h := congrArg (fun m ↦ m x) hr
    exact (congrArg aK h).trans (congrFun hK x)
  have hperiod (x : t.geometricFiber) : a ((t.geometricGaloisFrobenius.asIso.hom)^[d] x) = a x := by
    let θK := K.1.val
    have hKx (x : t.geometricFiber) : aK (t.geometricFiberToFiniteLevel θK x) = a x :=
      congrFun hK x
    rw [← hKx ((t.geometricGaloisFrobenius.asIso.hom)^[d] x), ← hKx x,
      ((semiconj_geometricFiberToFiniteLevel t θK).iterate_right d) x,
      finiteLevelFrobenius_iterate_finrank]
  have hPL (y : t.finiteLevel L) : aL ((t.finiteLevelFrobenius L)^[d] y) = aL y := by
    obtain ⟨x, rfl⟩ := hq y
    rw [← ((semiconj_geometricFiberToFiniteLevel t θ).iterate_right d) x,
      hLx, hLx, hperiod]
  have hEL (y : t.finiteLevel L) : E • aL y = 0 := by
    obtain ⟨x, rfl⟩ := hq y
    exact (congrArg (E • ·) (hLx x)).trans (ha x)
  let sL := s ≫ q
  have hsL : sL ≫ t.finiteLevelProj L = 𝟙 X := by
    dsimp only [sL, q]
    rw [Category.assoc, t.geometricFiberToFiniteLevel_comp_finiteLevelProj, hs]
  obtain ⟨b, hb₀, hb⟩ := exists_locallyConstant_primitive_finiteLevel t sL hsL hL aL hPL hEL
  refine ⟨LocallyConstant.comap q.base.hom b, hb₀, fun x ↦ ?_⟩
  change b (q (t.geometricGaloisFrobenius.asIso.hom x)) - b (q x) = a x
  rw [semiconj_geometricFiberToFiniteLevel t θ x, hb, hLx]

/-- A locally constant Frobenius-invariant function that vanishes on the section is zero. -/
theorem locallyConstant_eq_zero_of_frobenius
    (s : X ⟶ t.geometricFiber) (hs : s ≫ t.geometricFiberProj = 𝟙 X)
    (a : LocallyConstant t.geometricFiber A)
    (ha₀ : ∀ x, a (s x) = 0)
    (ha : ∀ x, a (t.geometricGaloisFrobenius.asIso.hom x) = a x) :
    a = 0 := by
  obtain ⟨K, aK, -, hK⟩ :=
    t.exists_isLocallyConstant_comp_geometricFiberToFiniteLevel a.isLocallyConstant
  have := K.2
  let θ := K.1.val
  let q := t.geometricFiberToFiniteLevel θ
  let r := s ≫ q
  have hr : r ≫ t.finiteLevelProj K.1 = 𝟙 X := by
    dsimp only [r, q]
    rw [Category.assoc, t.geometricFiberToFiniteLevel_comp_finiteLevelProj, hs]
  have hKx (x : t.geometricFiber) : aK (q x) = a x := congrFun hK x
  have hK₀ (x : X) : aK (r x) = 0 := (hKx (s x)).trans (ha₀ x)
  have hKFr (y : t.finiteLevel K.1) : aK (t.finiteLevelFrobenius K.1 y) = aK y := by
    obtain ⟨x, rfl⟩ := surjective_geometricFiberToFiniteLevel t θ y
    rw [← semiconj_geometricFiberToFiniteLevel t θ x, hKx, hKx, ha]
  have hpow (m : ℕ) (y : t.finiteLevel K.1) :
      aK ((t.finiteLevelFrobenius K.1)^[m] y) = aK y := by
    induction m with
    | zero => rfl
    | succ m hm => rw [Function.iterate_succ_apply', hKFr, hm]
  ext x
  change a x = 0
  let y := q x
  let n := (finiteLevelCoordinate t r hr y).val
  have hy : (t.finiteLevelFrobenius K.1)^[n] (r (t.finiteLevelProj K.1 y)) = y := by
    rw [finiteLevelFrobenius_iterate_apply]
    exact finiteLevelCoordinate_spec t r hr y
  rw [← hKx x]
  change aK y = 0
  rw [← hy, hpow, hK₀]

/-- Two locally constant normalized primitives of the same function agree. -/
theorem locallyConstant_primitive_unique
    (s : X ⟶ t.geometricFiber) (hs : s ≫ t.geometricFiberProj = 𝟙 X)
    {a b c : LocallyConstant t.geometricFiber A}
    (hb₀ : ∀ x, b (s x) = 0) (hc₀ : ∀ x, c (s x) = 0)
    (hb : ∀ x, b (t.geometricGaloisFrobenius.asIso.hom x) - b x = a x)
    (hc : ∀ x, c (t.geometricGaloisFrobenius.asIso.hom x) - c x = a x) : b = c := by
  apply sub_eq_zero.mp
  refine locallyConstant_eq_zero_of_frobenius t s hs (b - c)
    (fun x ↦ by change b (s x) - c (s x) = 0; rw [hb₀, hc₀, sub_zero]) ?_
  intro x
  change b (t.geometricGaloisFrobenius.asIso.hom x) - c (t.geometricGaloisFrobenius.asIso.hom x) =
    b x - c x
  exact (sub_eq_sub_iff_sub_eq_sub).1 ((hb x).trans (hc x).symm)

end Langlands.ProEtale
