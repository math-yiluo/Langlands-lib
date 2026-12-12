import Langlands.BaseChange.Unitary.QuadraticEvaluationFamily
import Langlands.BaseChange.Unitary.SimilitudeTorusDiagonalUnits

/-! # Evaluation and reconstruction of diagonal similitudes -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.BaseChange.Unitary.QuadraticEvaluationFamily

variable {S K : Type*} [CommRing S] [TopologicalSpace S] [Field K]
  {I : Type*} {n : ℕ} {C : SimilitudeModel S n}
  (E : QuadraticEvaluationFamily (K := K) (I := I) C)

/-- The first evaluation of each diagonal entry and the scalar multiplier. -/
def evalTorus : C.T →* (I → (Fin n → Kˣ) × Kˣ) :=
  MonoidHom.pi fun i =>
    (MonoidHom.pi fun k => (Units.map (E.coordinate i).toMonoidHom).comp
      ((Pi.evalMonoidHom _ k).comp C.torusDiagonal)).prod
    ((Units.map ((Pi.evalRingHom _ i).comp E.scalar).toMonoidHom).comp
      (C.multiplier.comp C.T.subtype))

/-- Recover both evaluations of a diagonal entry from the first entries and multiplier. -/
def torusPairHom (k : Fin n) : ((Fin n → Kˣ) × Kˣ) →* Kˣ × Kˣ where
  toFun x := (x.1 k, x.2 * (x.1 k.rev)⁻¹)
  map_one' := by simp
  map_mul' x y := Prod.ext rfl (by
    change (x.2 * y.2) * (x.1 k.rev * y.1 k.rev)⁻¹ =
      (x.2 * (x.1 k.rev)⁻¹) * (y.2 * (y.1 k.rev)⁻¹)
    rw [mul_inv_rev]
    ac_rfl)

/-- The recovered families of pairs, assembled as units of the evaluation ring. -/
def torusPairs (k : Fin n) : (I → (Fin n → Kˣ) × Kˣ) →* (I → K × K)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.pi fun i =>
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (torusPairHom k)).comp (Pi.evalMonoidHom _ i))

theorem torusPairs_val (x : I → (Fin n → Kˣ) × Kˣ) (i : I) (k : Fin n) :
    (torusPairs k x : I → K × K) i =
      (((x i).1 k : K), ((x i).2 * ((x i).1 k.rev)⁻¹ : Kˣ).val) := rfl

theorem evalTorus_fst (x : C.T) (i : I) (k : Fin n) :
    (E.evalTorus x i).1 k = Units.map (E.coordinate i).toMonoidHom (C.torusDiagonal x k) := rfl

theorem evalTorus_snd (x : C.T) (i : I) :
    (E.evalTorus x i).2 = Units.map ((Pi.evalRingHom _ i).comp E.scalar).toMonoidHom
      (C.multiplier x.val) := rfl

/-- The second evaluation of a diagonal entry is recovered by the similitude equation. -/
theorem torusPairs_evalTorus (x : C.T) (k : Fin n) :
    torusPairs k (E.evalTorus x) = Units.map (RingHom.pi E.pair).toMonoidHom (C.torusDiagonal x k) := by
  apply Units.ext
  funext i
  rw [torusPairs_val]
  refine Prod.ext ?_ ?_
  · rfl
  let u := (E.evalTorus x i).1 k.rev
  let v := Units.map ((E.coordinate i).comp C.unitary.coefficientConjugation.toRingHom).toMonoidHom
    (C.torusDiagonal x k)
  have he : u * v = (E.evalTorus x i).2 := by
    apply Units.ext
    have h := congrArg (E.coordinate i) (C.torusDiagonal_mul_conj x k.rev)
    rw [map_mul, E.map_scalar, Fin.rev_rev] at h
    exact h
  change ((E.evalTorus x i).2 * u⁻¹ : Kˣ).val = (v : K)
  rw [← he, mul_comm u v, mul_inv_cancel_right]

private theorem exists_preimage_unit {R T : Type*} [Monoid R] [Monoid T] (f : R →* T)
    (hf : Function.Injective f) (x : Tˣ) (hx : (x : T) ∈ Set.range f)
    (hx' : ((x⁻¹ : Tˣ) : T) ∈ Set.range f) : ∃ u : Rˣ, Units.map f u = x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  have hab : a * b = 1 := hf (by rw [map_mul, ha, hb, map_one]; exact x.val_inv)
  have hba : b * a = 1 := hf (by rw [map_mul, ha, hb, map_one]; exact x.inv_val)
  exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

/-- The torus image is characterized by the scalar and paired coefficient ranges
for a tuple and its inverse. -/
theorem evalTorus_mem_range (hs : Function.Injective E.scalar)
    (he : Function.Injective (fun b : C.M => fun i => E.pair i b))
    (x : I → (Fin n → Kˣ) × Kˣ) :
    x ∈ Set.range E.evalTorus ↔
      (∀ y ∈ ({x, x⁻¹} : Set (I → (Fin n → Kˣ) × Kˣ)),
        (fun i => ((y i).2 : K)) ∈ Set.range E.scalar ∧
          ∀ k : Fin n, (torusPairs k y : I → K × K) ∈ Set.range (fun b => fun i => E.pair i b)) := by
  classical
  have himage (t : C.T) : (fun i => ((E.evalTorus t i).2 : K)) ∈ Set.range E.scalar ∧
      ∀ k : Fin n, (torusPairs k (E.evalTorus t) : I → K × K) ∈
        Set.range (fun b => fun i => E.pair i b) :=
    ⟨⟨C.multiplier t.val, rfl⟩, fun k => ⟨C.torusDiagonal t k, by rw [E.torusPairs_evalTorus]; rfl⟩⟩
  constructor
  · rintro ⟨t, rfl⟩ y hy
    rcases hy with heq | heq
    · exact (Set.mem_singleton_iff.mp heq) ▸ himage t
    · have h := Set.mem_singleton_iff.mp heq
      rw [h, ← map_inv]
      exact himage t⁻¹
  · intro hx
    obtain ⟨hs₁, hd₁⟩ := hx x (Set.mem_insert x _)
    obtain ⟨hs₂, hd₂⟩ := hx x⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let μ : (I → K)ˣ := MulEquiv.piUnits.symm (fun i => (x i).2)
    obtain ⟨s, hμ⟩ := exists_preimage_unit E.scalar.toMonoidHom hs μ hs₁ hs₂
    have hd (k : Fin n) : ∃ d : C.Mˣ,
        Units.map (RingHom.pi E.pair).toMonoidHom d = torusPairs k x := by
      apply exists_preimage_unit _ he _ (hd₁ k)
      rw [← map_inv]
      exact hd₂ k
    choose d hd using hd
    have hpair (i : I) (k : Fin n) : E.pair i (d k : C.M) =
        (((x i).1 k : K), ((x i).2 * ((x i).1 k.rev)⁻¹ : Kˣ).val) :=
      (congrArg (fun u : (I → K × K)ˣ => (u : I → K × K) i) (hd k)).trans
        (torusPairs_val x i k)
    have hscalar (i : I) : E.scalar (s : S) i = ((x i).2 : K) :=
      congrArg (fun u : (I → K)ˣ => (u : I → K) i) hμ
    have hconj (i : I) (m : C.M) : E.pair i (C.unitary.coefficientConjugation m) =
        (E.pair i m).swap := by
      refine Prod.ext ?_ ?_
      · rfl
      change E.coordinate i (C.unitary.coefficientConjugation (C.unitary.coefficientConjugation m)) =
        E.coordinate i m
      rw [C.coefficientConjugation_involutive]
    have hsim (k : Fin n) : (d k : C.M) * C.unitary.coefficientConjugation (d k.rev : C.M) =
        C.scalar (s : S) := by
      apply he
      funext i
      change E.pair i ((d k : C.M) * C.unitary.coefficientConjugation (d k.rev : C.M)) =
        E.pair i (C.scalar (s : S))
      have hsc : E.pair i (C.scalar (s : S)) = (E.scalar (s : S) i, E.scalar (s : S) i) := by
        apply Prod.ext (E.map_scalar i (s : S))
        change E.coordinate i (C.unitary.coefficientConjugation (C.scalar (s : S))) = _
        rw [C.coefficientConjugation_scalar, E.map_scalar]
      rw [map_mul, hconj, hpair, hpair, hsc, hscalar, Fin.rev_rev]
      apply Prod.ext
      · change (((x i).1 k * ((x i).2 * ((x i).1 k)⁻¹) : Kˣ) : K) = _
        rw [← mul_assoc, mul_comm ((x i).1 k), mul_inv_cancel_right]
      · change (((x i).2 * ((x i).1 k.rev)⁻¹ * (x i).1 k.rev : Kˣ) : K) = _
        rw [inv_mul_cancel_right]
    refine ⟨C.ofTorusDiagonal d s hsim, funext fun i => Prod.ext ?_ ?_⟩
    · exact funext fun k => Units.ext (by
        rw [E.evalTorus_fst, C.torusDiagonal_ofTorusDiagonal]
        exact congrArg Prod.fst (hpair i k))
    · apply Units.ext
      rw [E.evalTorus_snd, C.multiplier_ofTorusDiagonal]
      exact hscalar i

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- Reassembling the paired units from diagonal and multiplier values is continuous. -/
theorem continuous_torusPairs (k : Fin n) :
    Continuous (torusPairs (K := K) (I := I) k) := by
  apply Units.continuous_iff.mpr
  have h : Continuous (fun x : I → (Fin n → Kˣ) × Kˣ => (torusPairs k x : I → K × K)) := by
    apply continuous_pi
    intro i
    simp only [torusPairs_val]
    have h₁ (j : Fin n) : Continuous (fun x : I → (Fin n → Kˣ) × Kˣ => (x i).1 j) :=
      (continuous_apply j).comp (continuous_apply i).fst
    exact (Units.continuous_val.comp (h₁ k)).prodMk
      (Units.continuous_val.comp ((continuous_apply i).snd.mul (h₁ k.rev).inv))
  exact ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

/-- The topology of the torus is induced by its first evaluations and multiplier. -/
theorem isEmbedding_evalTorus [IsTopologicalRing S] [T2Space S] [NeZero n]
    (hs : Continuous E.scalar) (he : IsEmbedding (fun b : C.M => fun i => E.pair i b)) :
    IsEmbedding E.evalTorus := by
  have hf : Continuous E.evalTorus := by
    apply continuous_pi
    intro i
    apply Continuous.prodMk
    · apply continuous_pi
      intro k
      change Continuous (fun x : C.T => Units.map (E.coordinate i).toMonoidHom (C.torusDiagonal x k))
      have hc : Continuous (E.coordinate i) := ((continuous_apply i).comp he.continuous).fst
      exact (Units.continuous_map (f := (E.coordinate i).toMonoidHom) hc).comp
        ((continuous_apply k).comp C.isEmbedding_torusDiagonal.continuous)
    · change Continuous (fun x : C.T => Units.map ((Pi.evalRingHom _ i).comp E.scalar).toMonoidHom
        (C.multiplier x.val))
      refine (Units.continuous_map (f := ((Pi.evalRingHom _ i).comp E.scalar).toMonoidHom)
        ((continuous_apply i).comp hs)).comp ?_
      exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hg : Continuous (fun x : I → (Fin n → Kˣ) × Kˣ => fun k => torusPairs k x) :=
    continuous_pi continuous_torusPairs
  refine IsEmbedding.of_comp hf hg ?_
  have hcomp : (fun x : I → (Fin n → Kˣ) × Kˣ => fun k => torusPairs k x) ∘ E.evalTorus =
      Pi.map (fun _ : Fin n => Units.map (RingHom.pi E.pair).toMonoidHom) ∘ C.torusDiagonal :=
    funext fun x => funext (E.torusPairs_evalTorus x)
  rw [hcomp]
  exact (IsEmbedding.piMap fun _ : Fin n =>
    he.units_map (f := (RingHom.pi E.pair).toMonoidHom)).comp C.isEmbedding_torusDiagonal

end Langlands.BaseChange.Unitary.QuadraticEvaluationFamily
