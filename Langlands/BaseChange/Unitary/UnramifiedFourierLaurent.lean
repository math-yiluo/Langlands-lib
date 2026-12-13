import Langlands.BaseChange.Unitary.UnramifiedJacquetSpecialization
import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining

/-! # The Weyl action and Laurent algebra on unitary parameters -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

open Langlands.Group.RelativeWeyl

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable {T : TorusCoordinates B}

theorem parameter_ext {χ ψ : B.UnitaryParameters}
    (h : χ.val.toMonoidHom = ψ.val.toMonoidHom) : χ = ψ := by
  rcases χ with ⟨⟨f, hf⟩, hχ⟩
  rcases ψ with ⟨⟨g, hg⟩, hψ⟩
  change f = g at h
  subst g
  rfl

/-- The Weyl action on the unitary characters, using representatives in the level. -/
@[instance_reducible] def weylAction (h : Function.Surjective (BorelData.WeylRepresentative.classOf (B := B))) :
    MulAction B.W B.UnitaryParameters where
  smul w χ := ⟨⟨χ.val.weylCharacter w, by
    obtain ⟨n, rfl⟩ := h w
    exact (n.translate χ.val).trivial_on_level⟩, fun t => χ.property _⟩
  one_smul χ := by
    apply parameter_ext
    change χ.val.weylCharacter 1 = χ.val.toMonoidHom
    ext t : 1
    simp [BorelData.UnramifiedCharacter.weylCharacter]
  mul_smul w v χ := by
    apply parameter_ext
    ext t : 1
    change χ.val.weylCharacter (w * v) t = χ.val.weylCharacter v (torusAction B.borel.M w⁻¹ t)
    simp only [BorelData.UnramifiedCharacter.weylCharacter, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, mul_inv_rev, map_mul, MulAut.mul_apply]

variable (B) in
/-- The algebra of Laurent rows from the specialization criterion. -/
def laurent : Subalgebra ℂ (B.UnitaryParameters → ℂ) := by
  refine B.laurentRows.toSubalgebra ?_ ?_
  · apply Submodule.subset_span
    exact ⟨1, by funext χ; simp⟩
  · intro x y hx hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact Submodule.subset_span ⟨s * t, by funext χ; simp⟩
    | zero_left => rw [zero_mul]; exact B.laurentRows.zero_mem
    | zero_right => rw [mul_zero]; exact B.laurentRows.zero_mem
    | add_left _ _ _ _ _ _ hi hj => rw [add_mul]; exact B.laurentRows.add_mem hi hj
    | add_right _ _ _ _ _ _ hi hj => rw [mul_add]; exact B.laurentRows.add_mem hi hj
    | smul_left _ _ _ _ _ hi => rw [smul_mul_assoc]; exact B.laurentRows.smul_mem _ hi
    | smul_right _ _ _ _ _ hi => rw [mul_smul_comm]; exact B.laurentRows.smul_mem _ hi

theorem monomial (t : B.borel.M) :
    (fun χ : B.UnitaryParameters => (χ.val.toMonoidHom t : ℂ)) ∈ laurent B :=
  Submodule.subset_span (Set.mem_range_self t)

theorem separates (χ ψ : B.UnitaryParameters) (hne : χ ≠ ψ) :
    ∃ f ∈ laurent B, f χ ≠ f ψ := by
  by_contra! h
  apply hne
  apply parameter_ext
  ext t
  exact h _ (monomial t)

theorem stable [MulAction B.W B.UnitaryParameters]
    (h : ∀ (w : B.W) (χ : B.UnitaryParameters),
      (w • χ).val.toMonoidHom = χ.val.weylCharacter w)
    (w : B.W) (f : B.UnitaryParameters → ℂ) (hf : f ∈ laurent B) :
    (fun χ => f (w • χ)) ∈ laurent B := by
  change f ∈ B.laurentRows at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    simp only [h]
    exact monomial (torusAction B.borel.M w⁻¹ t)
  | zero => exact (laurent B).zero_mem
  | add _ _ _ _ hi hj => exact (laurent B).add_mem hi hj
  | smul a _ _ hi => exact B.laurentRows.smul_mem a hi

theorem numerator (R : RootData T) (w : B.W) :
    (fun χ : B.UnitaryParameters => R.cNum χ.val w) ∈ laurent B := by
  let f (i : Fin R.count) (χ : B.UnitaryParameters) := R.factorNum i (R.z χ.val i)
  have he : (fun χ : B.UnitaryParameters => R.cNum χ.val w) = ∏ i ∈ R.inversions w, f i := by
    funext χ
    rw [Finset.prod_apply]
    rfl
  rw [he]
  apply (laurent B).prod_mem
  intro i _
  have hz : (fun χ : B.UnitaryParameters => R.z χ.val i) ∈ laurent B :=
    monomial (T.atUniformizer (R.coroot i))
  have hc (z : ℂ) : (fun _ : B.UnitaryParameters => z) ∈ laurent B :=
    (laurent B).algebraMap_mem z
  unfold f RootData.factorNum
  cases R.kind i with
  | reduced => exact (laurent B).sub_mem (laurent B).one_mem ((laurent B).mul_mem (hc _) hz)
  | multipliable =>
    apply (laurent B).mul_mem
      ((laurent B).sub_mem (laurent B).one_mem ((laurent B).mul_mem (hc _) hz))
      ((laurent B).add_mem (laurent B).one_mem ((laurent B).mul_mem (hc _) hz))

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
