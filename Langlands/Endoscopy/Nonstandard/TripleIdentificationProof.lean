import Langlands.Endoscopy.Nonstandard.TripleIdentification
import Langlands.Endoscopy.Nonstandard.TripleAssemblyProof
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof

/-! # Uniqueness of the centralizer identifications of a nonstandard triple: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted Ngo
open DiagramLieCoverTorus
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local instance baseChangeAffine (A : DiagramPinned F K) :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj A.group).X.hom := by
  change IsAffineHom (Limits.pullback.snd A.group.X.hom (algebraBaseMap F K))
  infer_instance

/-- The geometric Lie vector of a toral point determines the point. -/
theorem vec_injective (A : DiagramPinned F K) : Function.Injective (vec A.pin) := by
  intro X X' h
  have h1 : toralVector A.pin.toSplitPinning (tangent A.pin X) =
      toralVector A.pin.toSplitPinning (tangent A.pin X') :=
    (Lie.kernelBaseChangeLinearEquiv F K A.group K).injective h
  have hmono : Mono A.pin.toSplitPinning.inclusion.hom.hom :=
    A.pin.toSplitPinning.isMaximalTorus.2.1.mono_overHom
  have h2 : tangent A.pin X = tangent A.pin X' := by
    apply Subtype.ext
    apply (cancel_mono A.pin.toSplitPinning.inclusion.hom.hom).mp
    exact congrArg Subtype.val (Additive.ofMul.injective h1)
  exact LinearMap.ext fun χ => by
    rw [← coord_tangent A.pin X χ, ← coord_tangent A.pin X' χ, h2]

/-- The adjoint action of a point is injective. -/
theorem adjoint_injective (A : DiagramPinned F K) (g : Lie.AffinePoints A.group K) :
    Function.Injective (adjoint A.group K g) := by
  intro v w h
  have h' := congrArg (adjoint A.group K g⁻¹) h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h'

/-- Two conjugators of a rational vector to the same regular toral point differ
by a point of the pinned torus, so their quotient fixes every toral Lie vector. -/
theorem adjoint_vec_of_atTorus [CharZero K] (A : DiagramPinned F K)
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {Y : A.lie}
    {g g' : Lie.AffinePoints A.group K} (hg : AtTorus A g Y X) (hg' : AtTorus A g' Y X)
    (W : ToralPoint A.datum K) :
    adjoint A.group K (g' * g⁻¹) (vec A.pin W) = vec A.pin W := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  let p := A.pin.toSplitPinning
  let b := Lie.kernelBaseChangeLinearEquiv F K A.group K
  let c₀ := (Lie.affineBaseChangeEquiv F K A.group K).symm (g' * g⁻¹)
  have hc : adjoint A.group K (g' * g⁻¹) (vec A.pin X) = vec A.pin X := by
    have h := congrArg (adjoint A.group K (g' * g⁻¹)) hg
    unfold AtTorus at hg'
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, hg'] at h
    exact h.symm
  have hfix : adjoint _ K c₀ (toralVector p (tangent A.pin X)) =
      toralVector p (tangent A.pin X) := by
    apply b.injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply]
    exact hc
  obtain ⟨x, hx, hu⟩ :=
    RegularToralStabilizerProof.exists_tangent_unit A.pin hX (coord_tangent A.pin X)
  have hm := GeometricLie.mem_range_of_toralVector_fixed p
    (RegularToralStabilizerProof.weyl_unit A.pin) hx hu hfix
  rw [SubgroupFunctor.mem_range] at hm
  obtain ⟨t, ht⟩ := hm
  have hW : adjoint _ K c₀ (toralVector p (tangent A.pin W)) = toralVector p (tangent A.pin W) := by
    rw [← ht]
    exact toralVector_fixed p _ t
  have h := congrArg b hW
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply] at h
  exact h

/-- Two toral conjugators of the same regular point send each rational direction
to the same toral point. -/
theorem atTorus_unique [CharZero K] (A : DiagramPinned F K)
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {Y : A.lie}
    {g g' : Lie.AffinePoints A.group K} (hg : AtTorus A g Y X) (hg' : AtTorus A g' Y X)
    {V : A.lie} {U U' : ToralPoint A.datum K} (hU : AtTorus A g V U)
    (hU' : AtTorus A g' V U') : U = U' := by
  apply vec_injective A
  have h := adjoint_vec_of_atTorus A hX hg hg' U
  unfold AtTorus at hU hU'
  have h2 : adjoint A.group K (g' * g⁻¹)
      (adjoint A.group K g (lieKernelMapLinear A.group (Algebra.ofId F K) V)) =
      adjoint A.group K g' (lieKernelMapLinear A.group (Algebra.ofId F K) V) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  rw [hU, h, hU'] at h2
  exact h2

/-- Two toral conjugators of the same regular point pull each toral point back
to the same rational direction. -/
theorem atTorus_unique_source [CharZero K] (A : DiagramPinned F K)
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {Y : A.lie}
    {g g' : Lie.AffinePoints A.group K} (hg : AtTorus A g Y X) (hg' : AtTorus A g' Y X)
    {V V' : A.lie} {U : ToralPoint A.datum K} (hV : AtTorus A g V U)
    (hV' : AtTorus A g' V' U) : V = V' := by
  apply Lie.lieKernelMapLinear_base_injective F K A.group
  apply adjoint_injective A g'
  have h := adjoint_vec_of_atTorus A hX hg hg' U
  unfold AtTorus at hV hV'
  have h2 : adjoint A.group K (g' * g⁻¹)
      (adjoint A.group K g (lieKernelMapLinear A.group (Algebra.ofId F K) V)) =
      adjoint A.group K g' (lieKernelMapLinear A.group (Algebra.ofId F K) V) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  rw [hV, h] at h2
  exact h2.symm.trans hV'.symm

/-- At a regular toral point the centralizer identification through toral
conjugators is unique. -/
theorem identifiesCentralizersUnique : IdentifiesCentralizersUniqueStatement := by
  intro F K _ _ _ _ A B T X hX Y Z e e' he he'
  obtain ⟨g, h, hgY, hhZ, hV⟩ := he
  obtain ⟨g', h', hgY', hhZ', hV'⟩ := he'
  have hX' : ToralRegular (T.lieMap X) := (T.toralRegular_lieMap_iff X).mp hX
  apply LinearEquiv.ext
  intro V
  apply Subtype.ext
  obtain ⟨U, hU, hUe⟩ := hV V
  obtain ⟨U', hU', hUe'⟩ := hV' V
  obtain rfl := atTorus_unique A hX hgY hgY' hU hU'
  exact atTorus_unique_source B hX' hhZ hhZ' hUe hUe'

end Langlands.Endoscopy.Nonstandard
