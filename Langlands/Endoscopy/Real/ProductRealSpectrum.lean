import Langlands.Endoscopy.Real.ProductRealPlacement
import Langlands.Endoscopy.Real.ProductRealCompare

/-! # Signed integral weights determined by the plane spectrum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM
open scoped RealReductive

universe u v w r z₀
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}

/-- The absolute coordinates are distinct and their nonzero values are exactly
those of the orthogonal planes in the standard class. -/
def SignedSpectrum (x : RealSum) (e : Index s → ℤ) : Prop :=
  Function.Injective (Int.natAbs ∘ e) ∧ ∀ n : ℕ, n ≠ 0 →
    (n ∈ Set.range (Int.natAbs ∘ e) ↔ n ∈ planeSpectrum x)

namespace Chamber
variable (C : Chamber s k) (hx : Discrete D x k)

theorem natAbs_exponent (m : Move s) :
    Int.natAbs ∘ C.exponent m = C.weight ∘ m.1.symm := by
  funext i
  simp only [Function.comp_apply, exponent]
  split <;> simp

include hx in
theorem signedSpectrum (m : Move s) : SignedSpectrum x (C.exponent m) := by
  rw [SignedSpectrum, natAbs_exponent, m.1.symm.surjective.range_comp]
  exact ⟨C.weight.injective.comp m.1.symm.injective, fun _ hn => C.mem_range hx hn⟩

include hx in
theorem range_eq {e : Index s → ℤ} (he : SignedSpectrum x e) :
    Set.range C.weight = Set.range (Int.natAbs ∘ e) := by
  have h (n : ℕ) (hn : n ≠ 0) : n ∈ Set.range C.weight ↔ n ∈ Set.range (Int.natAbs ∘ e) :=
    (C.mem_range hx hn).trans (he.2 n hn).symm
  have hc : Fintype.card (Set.range C.weight) = Fintype.card (Set.range (Int.natAbs ∘ e)) := by
    rw [Set.card_range_of_injective C.weight.injective, Set.card_range_of_injective he.1]
  by_cases hz : 0 ∈ Set.range (Int.natAbs ∘ e)
  · refine Set.eq_of_subset_of_card_le ?_ hc.ge
    intro n hn
    by_cases hn' : n = 0
    · exact hn' ▸ hz
    exact (h n hn').mp hn
  · symm
    exact Set.eq_of_subset_of_card_le (fun n hn =>
      (h n (fun he' => hz (he' ▸ hn))).mpr hn) hc.le

include C hx in
/-- The nonzero spectrum fixes all the weights up to signed permutation. -/
theorem signedSpectrum_iff (e : Index s → ℤ) :
    SignedSpectrum x e ↔ ∃ m : Move s, C.exponent m = e := by
  constructor
  · intro he
    let a := (Equiv.ofInjective C.weight C.weight.injective).trans
      ((Set.equivOfEq (C.range_eq hx he)).trans (Equiv.ofInjective _ he.1).symm)
    have ha (i : Index s) : (e (a i)).natAbs = C.weight i :=
      Equiv.apply_ofInjective_symm he.1 (Set.equivOfEq (C.range_eq hx he) (Equiv.ofInjective C.weight C.weight.injective i))
    refine ⟨(a,fun i => decide (e (a i) < 0)),funext fun i => ?_⟩
    obtain ⟨j,rfl⟩ := a.surjective i
    simp only [exponent, Equiv.symm_apply_apply, decide_eq_true_eq, ← ha]
    split <;> omega
  · rintro ⟨m,rfl⟩
    exact C.signedSpectrum hx m

end Chamber

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s}

namespace Frame

variable (F) (e : Index s → ℤ)

def weightForm : 𝔥 →ₗ[ℝ] ℂ := ∑ j, (e j : ℝ) • F.form j

def weightLift : R.rhoCover 𝔥 P →* ℂˣ :=
  R.rhoCoverCharacter 𝔥 P ((∏ j, F.coord j ^ e j) / ∏ j, F.coord j ^ (j.val + s.NO % 2))

theorem weightLift_exponent (C : Chamber s k) (m : Move s) :
    F.weightLift (C.exponent m) = F.lift k (C.position m) (C.signs m) := by
  unfold weightLift lift base
  congr 2
  rw [← Equiv.prod_comp m.1]
  symm
  refine Fintype.prod_of_injective _ C.place.injective _ _ ?_ ?_
  · intro j hj
    refine MonoidHom.ext fun t => ?_
    simp [MonoidHom.zpow_apply, Chamber.exponent, C.extra j hj]
  · intro i
    simp only [Chamber.exponent, Equiv.symm_apply_apply, C.plane, Chamber.position,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Chamber.signs, Function.comp_apply]
    refine MonoidHom.ext fun t => ?_
    split <;> simp only [MonoidHom.zpow_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
      zpow_neg, zpow_natCast, inv_pow]

variable {e}

theorem exists_position (hx : Discrete D x k) (he : SignedSpectrum x e) :
    ∃ (p : Position s) (b : Orthogonal s → Bool),
      F.weightForm e = F.parameter k p b ∧ F.weightLift e = F.lift k p b := by
  obtain ⟨m,rfl⟩ := (hx.chamber.signedSpectrum_iff hx e).mp he
  exact ⟨_,_,(F.parameter_move hx.chamber m).symm, F.weightLift_exponent hx.chamber m⟩

/-- Allow all placements of the planes on the Cartan. -/
def SpectralFamily (μ : Measure R.zeroGroup) (x : RealSum) (π : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ e : Index s → ℤ, SignedSpectrum x e ∧ DiscreteOccurrence R 𝔥 P (F.weightLift e) μ 1 π

variable {F} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}

theorem spectralFamily_iff (hx : Discrete D x k) : F.SpectralFamily μ x π ↔
    ∃ (p : Position s) (b : Orthogonal s → Bool), DiscreteOccurrence R 𝔥 P (F.lift k p b) μ 1 π := by
  constructor
  · rintro ⟨e,he,ho⟩
    obtain ⟨p,b,_,hl⟩ := F.exists_position hx he
    exact ⟨p,b,hl ▸ ho⟩
  · rintro ⟨p,b,ho⟩
    obtain ⟨m,rfl,rfl⟩ := hx.chamber.exists_move p b
    exact ⟨_,hx.chamber.signedSpectrum hx m,by rw [weightLift_exponent]; exact ho⟩

theorem Family.spectral (h : F.Family μ x π) (hx : Discrete D x k) : F.SpectralFamily μ x π := by
  obtain ⟨l,hw,hl,C,b,ho⟩ := h
  have hy : Discrete D x l := {hx with weights := hl, realization := hw}
  exact (spectralFamily_iff hy).mpr ⟨C.place,b,ho⟩

theorem SpectralFamily.action (h : F.SpectralFamily μ x π) [μ.IsHaarMeasure]
    (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hx : Discrete D x k)
    {Z : Type z₀} [CommGroup Z] (a : Z →* ℂˣ) (ha : a ^ 2 = 1)
    (z : Z →* R.cartanCentralSubgroup 𝔥) (hz : ∀ t j, F.coord j (z t).val = a t)
    (t : Z) (v₀ : π.Space) :
    π.action (((z t).val : R.zeroGroup) : G) v₀ = (scalarCentre s a x t : ℂ) • v₀ := by
  obtain ⟨p,b,ho⟩ := (spectralFamily_iff hx).mp h
  rw [ho.action hc ht.isThetaStableCartan hP]
  have hy : Discrete (scalarData s a) x k := by
    refine ⟨hx.series, ?_, hx.generic, hx.degree_eq, hx.distinct, hx.weights, hx.realization⟩
    rw [(weightModel_iff _ _ _).mp hx.weightModel]
    exact standardImage_realSum Parameter.directSumL hx.weights
  exact congrArg (fun u : ℂˣ => (u : ℂ) • v₀) (F.central k p b hc hy a ha t _ (hz t))

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
