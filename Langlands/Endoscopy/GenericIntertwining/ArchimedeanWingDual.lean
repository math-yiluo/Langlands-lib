import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDual
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalAdjoint
import Langlands.Endoscopy.Classical.TitsEvenBasedProof
import Langlands.Endoscopy.Classical.TitsEvenGeometryProof

/-! # Dual Levi and bounded parameters of the first maximal isotropic completion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight MatrixWeight ClassicalForm
open Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.Endoscopy.Parameter (LRep)
open ComplexClassical (TorusCharacter glParameter)
open scoped _root_.Matrix Classical

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- The split level in the coordinates where the last isotropic step
is the first half of the standard basis. -/
def wingLevel : Levi .even (m+1) where
  level := Even.Geometry.raw c.finish
  galois := Signed.identity (m+1)
  extended := false

theorem wingLevel_fits : Twist.Fits .split (wingLevel c) := by
  intro x
  ext i
  simp [wingLevel, Signed.act, Signed.identity]

private theorem wing_weight_dot (x : ClassicalTits.Lattice (m+1)) (i : Fin (size .even (m+1))) :
    dotProduct (weight .even (m+1) i) x = exponent .even x i := by
  by_cases hi : i.val < m+1
  · simp [weight, exponent, hi, axis, single_dotProduct]
  · have hj : i.rev.val < m+1 := by
      rw [Fin.val_rev]
      change 2 * (m+1) - (i.val+1) < m+1
      omega
    simp only [weight, exponent, dite_eq_right hi, dite_eq_left hj, axis, neg_dotProduct,
      single_dotProduct, one_mul]
    erw [dite_eq_left hj]
    rfl

private theorem wing_restrict_lt {i j : Fin (size .even (m+1))} (hij : i < j)
    (he : SplitBC.cutLabel .sp c.finish i = SplitBC.cutLabel .sp c.finish j) :
    restrict (wingLevel c) (weight .even (m+1) i) =
      restrict (wingLevel c) (weight .even (m+1) j) := by
  have hn : i.rev ≠ j := by
    rintro rfl
    erw [SplitBC.cutLabel_isSelfDual c.finish] at he
    exact EvenOrthogonal.MatrixModel.cutLabel_finish_ne_zero c i (by omega)
  obtain ⟨r, hr, hdot⟩ := Even.BasedTransport.coroot_of_pair hij hn
  have hp : r ∈ (wingLevel c).pos := by
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    change dotProduct r (Even.Geometry.raw c.finish) = 0
    erw [hdot, Even.Geometry.raw_exp c.finish i, Even.Geometry.raw_exp c.finish j, he, sub_self]
  ext x
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, wing_weight_dot]
  split
  · rename_i hx
    have h := hx.2 r hp
    rw [hdot] at h
    exact sub_eq_zero.mp h
  · rfl

theorem wingMatrix_blocks (a : c.finish.Blocks ℂ) :
    Blocks (fun i => restrict (wingLevel c) (weight .even (m+1) i)) false (wingMatrix c a).val := by
  intro i j hij
  have he : SplitBC.cutLabel .sp c.finish i = SplitBC.cutLabel .sp c.finish j := by
    by_contra h
    exact hij (wingMatrix_blockDiagonal c a i j h)
  rcases lt_trichotomy i j with h|rfl|h
  · exact wing_restrict_lt c h he
  · rfl
  · exact (wing_restrict_lt c h he.symm).symm

theorem continuous_wingMatrix : Continuous (wingMatrix (K := ℂ) c) :=
  (SplitBC.LeviBlocks.continuous_leviHom c.finish).comp (continuous_id.prodMk continuous_const)

theorem wingMatrix_injective : Function.Injective (wingMatrix (K := ℂ) c) := by
  intro a b h
  change SplitBC.LeviBlocks.leviHom .sp c.finish ℂ (a, 1) =
    SplitBC.LeviBlocks.leviHom .sp c.finish ℂ (b, 1) at h
  exact congrArg Prod.fst (SplitBC.LeviBlocks.leviHom_injective c.finish h)

section Assembly

variable {G : Type} [Group G] [TopologicalSpace G]
    (φ : ∀ i : c.finish.ends, G →* GL (Fin (c.finish.width i)) ℂ)
    (hc : ∀ i, Continuous (φ i))

/-- The split Weil homomorphism in the standard representation of the dual group. -/
def wingAssembly : Parameter (wingLevel c) .split (1 : G →ₜ* ℂˣ) where
  toFun w := wingMatrix c (fun i => φ i w)
  continuous := (continuous_wingMatrix c).comp (continuous_pi hc)
  dual _ := (mem_even_group _).mpr (wingMatrix_mem c _)
  levi _ := wingMatrix_blocks c _
  cocycle w v := by
    have h : (fun i => φ i (w * v)) = (fun i => φ i w) * (fun i => φ i v) :=
      funext fun i => map_mul (φ i) w v
    rw [h, map_mul, Units.val_mul]
    simp
    rfl

theorem wingAssembly_bounded (hb : ∀ i, IsCompact (closure (Set.range (φ i)))) :
    (wingAssembly c φ hc).Bounded := by
  have h := (isCompact_univ_pi hb).image (continuous_wingMatrix c)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨fun i => φ i w, fun i _ => subset_closure ⟨w, rfl⟩, rfl⟩

theorem wingAssembly_eq_iff (w : G) (a : c.finish.Blocks ℂ) :
    (wingAssembly c φ hc).toFun w = wingMatrix c a ↔ ∀ i, φ i w = a i :=
  (wingMatrix_injective c).eq_iff.trans funext_iff

theorem wingAssembly_conjugate
    (ψ : ∀ i : c.finish.ends, G →* GL (Fin (c.finish.width i)) ℂ)
    (hd : ∀ i, Continuous (ψ i)) (a : c.finish.Blocks ℂ)
    (ha : ∀ i w, ψ i w = a i * φ i w * (a i)⁻¹) (w : G) :
    (wingAssembly c ψ hd).toFun w =
      let A : GL (Fin (size .even (m+1))) ℂ := wingMatrix c a
      A * (wingAssembly c φ hc).toFun w * A⁻¹ := by
  change wingMatrix c (fun i => ψ i w) =
    wingMatrix c a * wingMatrix c (fun i => φ i w) * (wingMatrix c a)⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (funext fun i => ha i w)

end Assembly

variable {M : Type} [Group M] [TopologicalSpace M]
    {π : HilbertRepresentation.{0,w} M}

theorem realWingParameter {e : c.finish.Blocks ℝ ≃ₜ* M}
    {φ : ∀ i : c.finish.ends, LRep .archimedean RealWeil (c.finish.width i)}
    (h : IsRealProductParameter e π φ) :
    ∃ Φ : Parameter (wingLevel c) .split (1 : RealWeil →ₜ* ℂˣ),
      Φ.Bounded ∧ ∀ w, Φ.toFun w = wingMatrix c (fun i => (φ i).val w) := by
  obtain ⟨_, _, hφ⟩ := h
  refine ⟨wingAssembly c (fun i => (φ i).val) (fun i => (φ i).property.2.1), ?_, fun _ => rfl⟩
  exact wingAssembly_bounded c _ _ fun i => (hφ i).2.tempered

theorem complexWingParameter {e : c.finish.Blocks ℂ ≃ₜ* M}
    {χ : ∀ i : c.finish.ends, TorusCharacter (c.finish.width i)}
    (h : IsComplexProductParameter e π χ) :
    ∃ Φ : Parameter (wingLevel c) .split (1 : ComplexWeil →ₜ* ℂˣ),
      Φ.Bounded ∧ ∀ w, Φ.toFun w = wingMatrix c (fun i => glParameter (χ i) w) := by
  obtain ⟨_, _, hχ⟩ := h
  refine ⟨wingAssembly c (fun i => glParameter (χ i))
    (fun i => ComplexClassical.continuous_glParameter (χ i)), ?_, fun _ => rfl⟩
  exact wingAssembly_bounded c _ _ fun i =>
    ComplexClassical.isCompact_closure_glParameter (hχ i).2.unitary

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
