import Langlands.Representation.Character.Basic
import Langlands.Representation.Hecke.CornerAction

/-!
# The distribution character on a compact-open Hecke corner

For an admissible representation `ρ` of a locally compact totally disconnected group `G`, a
compact open subgroup `K` and an element `h` of the Hecke algebra of `K`-bi-invariant functions,
the value of the distribution character of `ρ` at `h` is the trace of the action of `h` on the
finite-dimensional space of `K`-fixed vectors. In particular it is `χ h` when the fixed vectors
form a line on which the Hecke algebra acts by the character `χ`, and it is `0` when there are
no nonzero fixed vectors.
-/

noncomputable section

namespace Langlands.Character

open HarmonicAnalysis MeasureTheory MeasureTheory.Measure

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
variable (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The test function underlying an element of the Hecke algebra of `K`. -/
def cornerTestFunction (h : Hecke.HeckeAlgebra.Corner μ K hK) : SchwartzBruhat G :=
  Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem cornerTestFunction_apply (h : Hecke.HeckeAlgebra.Corner μ K hK) (x : G) :
    cornerTestFunction μ K hK h x = h x := rfl

/-- The distribution character of an admissible representation at an element of the Hecke
algebra of `K` is the trace of its action on the `K`-fixed vectors. -/
theorem distribution_cornerTestFunction (h : Hecke.HeckeAlgebra.Corner μ K hK) :
    letI := hρ.2 K
    distribution μ ρ hρ (cornerTestFunction μ K hK h) =
      LinearMap.trace ℂ (fixedVectors ρ K.toSubgroup) (Hecke.cornerAction μ ρ hρ.1 K hK h) := by
  let := hρ.2 K
  have hf : cornerTestFunction μ K hK h ∈
      Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := h.property
  rw [distribution_eq_fixedVectors μ ρ hρ K hf]
  rfl

/-- If the Hecke algebra of `K` acts on the `K`-fixed vectors by a character `χ` and these
vectors form a line, the distribution character takes the value `χ h` at `h`. -/
theorem distribution_cornerTestFunction_of_finrank_eq_one
    (hfin : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    (χ : Hecke.HeckeAlgebra.Corner μ K hK → ℂ)
    (hχ : ∀ (h : Hecke.HeckeAlgebra.Corner μ K hK) (x : fixedVectors ρ K.toSubgroup),
      Hecke.cornerAction μ ρ hρ.1 K hK h x = χ h • x)
    (h : Hecke.HeckeAlgebra.Corner μ K hK) :
    distribution μ ρ hρ (cornerTestFunction μ K hK h) = χ h := by
  let := hρ.2 K
  rw [distribution_cornerTestFunction μ ρ hρ K hK h]
  have hEnd : Hecke.cornerAction μ ρ hρ.1 K hK h =
      χ h • (LinearMap.id : fixedVectors ρ K.toSubgroup →ₗ[ℂ] fixedVectors ρ K.toSubgroup) := by
    ext x
    rw [hχ h x]
    rfl
  rw [hEnd, map_smul, LinearMap.trace_id, hfin]
  simp

/-- If `ρ` has no nonzero `K`-fixed vector, its distribution character vanishes on the Hecke
algebra of `K`. -/
theorem distribution_cornerTestFunction_of_finrank_eq_zero
    (hfin : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 0)
    (h : Hecke.HeckeAlgebra.Corner μ K hK) :
    distribution μ ρ hρ (cornerTestFunction μ K hK h) = 0 := by
  let := hρ.2 K
  rw [distribution_cornerTestFunction μ ρ hρ K hK h]
  have : Subsingleton (fixedVectors ρ K.toSubgroup) :=
    Module.finrank_zero_iff.mp hfin
  have hEnd : Hecke.cornerAction μ ρ hρ.1 K hK h = 0 := by
    ext x
    exact congrArg Subtype.val (Subsingleton.elim _ _)
  rw [hEnd, map_zero]

/-- The distribution character at the indicator function of a compact open subgroup `K` is the
measure of `K` times the dimension of the space of `K`-fixed vectors. -/
theorem distribution_subgroupIndicator :
    distribution μ ρ hρ (Hecke.TestFunction.subgroupIndicator K hK) =
      (μ.real (K : Set G) : ℂ) * (Module.finrank ℂ (fixedVectors ρ K.toSubgroup) : ℂ) := by
  let := hρ.2 K
  have hpos : (μ.real (K : Set G) : ℂ) ≠ 0 := by
    have h0 : μ (K : Set G) ≠ 0 := K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩
    have h1 : μ (K : Set G) ≠ ⊤ := hK.measure_lt_top.ne
    exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩
  have hind : Hecke.TestFunction.subgroupIndicator K hK =
      (μ.real (K : Set G) : ℂ) • cornerTestFunction μ K hK 1 := by
    apply Hecke.TestFunction.ext
    intro x
    change (K : Set G).indicator (fun _ => (1 : ℂ)) x =
      (μ.real (K : Set G) : ℂ) *
        ((μ.real (K : Set G) : ℂ)⁻¹ * (K : Set G).indicator (fun _ => (1 : ℂ)) x)
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [hind, map_smul, distribution_cornerTestFunction μ ρ hρ K hK 1, map_one, smul_eq_mul]
  congr 1
  exact LinearMap.trace_one ℂ (fixedVectors ρ K.toSubgroup)

end Langlands.Character
