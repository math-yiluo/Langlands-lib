import Langlands.Endoscopy.Real.ProductRealFamily

/-! # Comparing signed families across Weil presentations -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Parameter NumberField CM
open scoped RealReductive

universe u v w uG uV uA
variable {A : Type uA} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}
  {s' : Shape} {D' : RealData.{v} s'} {y : RealSum} {l : s'.I → ℕ}

/-- Half-weights of the orthogonal planes, without any choice of row indices.
On discrete data each plane contributes a distinct positive number. -/
def planeSpectrum (x : RealSum) : Set ℕ :=
  {n | ∃ m : ℕ, some (Kind.orthogonal, m) ∈ x.map readRow ∧ m / 2 = n}

theorem Discrete.mem_planeSpectrum (hx : Discrete D x k) (n : ℕ) :
    n ∈ planeSpectrum x ↔ ∃ i : Orthogonal s, k i.val / 2 = n := by
  simp only [planeSpectrum, Set.mem_ofPred_eq, hx.read, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨m,⟨i,hi,rfl⟩,hm⟩
    exact ⟨⟨i,hi⟩,hm⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i.val,i.property,rfl⟩,hi⟩

namespace Cartan

/-- For a discrete presentation the only possible extra entry is zero. -/
theorem Chamber.mem_range (C : Chamber s k) (hx : Discrete D x k) {n : ℕ} (hn : n ≠ 0) :
    n ∈ Set.range C.weight ↔ n ∈ planeSpectrum x := by
  rw [hx.mem_planeSpectrum]
  constructor
  · rintro ⟨j,rfl⟩
    have hj : j ∈ Set.range C.place := by by_contra h; exact hn (C.extra j h)
    obtain ⟨i,rfl⟩ := hj
    exact ⟨i,(C.plane i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,C.plane i⟩

private theorem sorted_eq {d : ℕ} {f g : Fin d → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (h : Set.range f ⊆ Set.range g) : f = g := by
  have hc : (Finset.univ.image g).card = d := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  refine (Finset.orderEmbOfFin_unique hc (fun i => ?_) hf).trans
    (Finset.orderEmbOfFin_unique hc (fun j => Finset.mem_image_of_mem g (Finset.mem_univ j)) hg).symm
  obtain ⟨j,hj⟩ := h ⟨i,rfl⟩
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩

/-- The rank and the nonzero spectrum determine the whole chamber list. -/
theorem Chamber.weight_eq (C : Chamber s k) (C' : Chamber s' l)
    (hx : Discrete D x k) (hy : Discrete D' y l) (hs : planeSpectrum x = planeSpectrum y)
    (e : Index s ≃o Index s') : ∀ j, C.weight j = C'.weight (e j) := by
  let f := C'.weight ∘ e
  have hf : StrictMono f := C'.weight.strictMono.comp e.strictMono
  have h (n : ℕ) (hn : n ≠ 0) : n ∈ Set.range C.weight ↔ n ∈ Set.range f := by
    rw [C.mem_range hx hn, hs, ← C'.mem_range hy hn]
    exact (e.surjective.range_comp C'.weight).symm ▸ Iff.rfl
  suffices hh : ⇑C.weight = f from congrFun hh
  by_cases hz : 0 ∈ Set.range f
  · apply sorted_eq C.weight.strictMono hf
    intro n hn
    by_cases hn' : n = 0
    · exact hn' ▸ hz
    exact (h n hn').mp hn
  · symm
    apply sorted_eq hf C.weight.strictMono
    exact fun n hn => (h n (fun he => hz (he ▸ hn))).mpr hn

namespace Frame

variable (F : Frame R 𝔥 P s)

/-- Signed character of the rho cover in ordered Cartan coordinates. -/
def orderedLift (m : Index s → ℕ) (b : Index s → Bool) : R.rhoCover 𝔥 P →* ℂˣ :=
  R.rhoCoverCharacter 𝔥 P ((∏ j, (if b j then (F.coord j)⁻¹ else F.coord j) ^ m j) /
    ∏ j, F.coord j ^ (j.val + s.NO % 2))

theorem orderedLift_eq (C : Chamber s k) (b : Index s → Bool) :
    F.orderedLift C.weight b = F.lift k C.place (b ∘ C.place) := by
  unfold orderedLift lift base
  congr 2
  symm
  refine Fintype.prod_of_injective _ C.place.injective _ _ ?_ ?_
  · intro j hj
    rw [C.extra j hj]
    apply MonoidHom.ext
    intro a
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, pow_zero]
  · intro i
    rw [C.plane]
    rfl

variable {F} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{uG,uV} G}

/-- Membership can be read from any single discrete presentation. -/
theorem family_iff_ordered (hx : Discrete D x k) (C : Chamber s k) :
    F.Family μ x π ↔ ∃ b : Index s → Bool,
      DiscreteOccurrence R 𝔥 P (F.orderedLift C.weight b) μ 1 π := by
  constructor
  · rintro ⟨m,hw,hm,C',flip,ho⟩
    have hx' : Discrete D x m := {hx with weights := hm, realization := hw}
    have he : C.weight = C'.weight := RelEmbedding.ext
      (C.weight_eq C' hx hx' rfl (OrderIso.refl _))
    let b := Function.extend C'.place flip (fun _ => false)
    have hb : b ∘ C'.place = flip := funext fun i => C'.place.injective.extend_apply flip (fun _ => false) i
    exact ⟨b,by rw [he, orderedLift_eq, hb]; exact ho⟩
  · rintro ⟨b,hb⟩
    rw [orderedLift_eq] at hb
    exact ⟨k,hx.weightModel,hx.weights,C,_,hb⟩

variable {F' : Frame R 𝔥 P s'}

/-- Increasing identification of the two sets of Cartan indices. -/
def align (hn : s.NO = s'.NO) : Index s ≃o Index s' := Fin.castOrderIso (congrArg (· / 2) hn)

theorem orderedLift_congr (hn : s.NO = s'.NO) (hF : ∀ j, F.coord j = F'.coord (align hn j))
    {m : Index s → ℕ} {m' : Index s' → ℕ} (hm : ∀ j, m j = m' (align hn j))
    (b : Index s' → Bool) : F.orderedLift m (b ∘ align hn) = F'.orderedLift m' b := by
  unfold orderedLift
  congr 2
  · refine Fintype.prod_equiv (align hn).toEquiv _ _ fun j => ?_
    rw [hF, hm]
    rfl
  · refine Fintype.prod_equiv (align hn).toEquiv _ _ fun j => ?_
    rw [hF, congrArg (· % 2) hn]
    rfl

/-- Changing even the symplectic rows has no effect on this classical
factor when the orthogonal spectrum and ordered torus coordinates agree. -/
theorem family_congr (hx : Discrete D x k) (hy : Discrete D' y l)
    (hs : planeSpectrum x = planeSpectrum y) (hn : s.NO = s'.NO)
    (hF : ∀ j, F.coord j = F'.coord (align hn j)) : F.Family μ x π ↔ F'.Family μ y π := by
  rw [family_iff_ordered hx hx.chamber, family_iff_ordered hy hy.chamber]
  have he := orderedLift_congr hn hF (hx.chamber.weight_eq hy.chamber hx hy hs (align hn))
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b ∘ (align hn).symm,?_⟩
    rw [← he]
    simp only [Function.comp_def, OrderIso.symm_apply_apply]
    exact hb
  · rintro ⟨b,hb⟩
    exact ⟨b ∘ align hn,by rw [he]; exact hb⟩

end Frame
end Cartan
end Langlands.Endoscopy.Real.ProductGlobalization
