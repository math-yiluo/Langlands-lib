import Langlands.Endoscopy.LieGlobal.ConjugateDescent
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Torus.CocharacterCoefficientDescent

/-! # Rationality of conjugation on the full torus centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] {X Y : Additive (lieKernel G k)}
  {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C]

theorem HasToralCentralizer.commute_points (hX : HasToralCentralizer X)
    (a b : Lie.AffinePoints G A)
    (ha : adjoint G A a (lieKernelMapLinear G (Algebra.ofId k A) X) =
      lieKernelMapLinear G (Algebra.ofId k A) X)
    (hb : adjoint G A b (lieKernelMapLinear G (Algebra.ofId k A) X) =
      lieKernelMapLinear G (Algebra.ofId k A) X) : a * b = b * a := by
  obtain ⟨T, i, hi, hT⟩ := hX
  let : IsCommMonObj T.X := hT.isCommMonObj
  have h (x : Lie.AffinePoints G A) (hx : adjoint G A x
      (lieKernelMapLinear G (Algebra.ofId k A) X) = lieKernelMapLinear G (Algebra.ofId k A) X) :
      x ∈ (SubgroupFunctor.range i).carrier
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := by
    rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff]
    exact hx
  obtain ⟨a', ha'⟩ := SubgroupFunctor.mem_range.mp (h a ha)
  obtain ⟨b', hb'⟩ := SubgroupFunctor.mem_range.mp (h b hb)
  rw [← ha', ← hb', ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm a' b']

omit [IsAffine G.X.left] in
private theorem affineMap_base (f : A →ₐ[k] C) (z : Lie.AffinePoints G k) :
    Lie.affineMap G f (Lie.affineMap G (Algebra.ofId k A) z) =
      Lie.affineMap G (Algebra.ofId k C) z := by
  have hf : f.comp (Algebra.ofId k A) = Algebra.ofId k C := by ext
  rw [← Lie.affineMap_comp, hf]

private theorem conjugates_base (f : A →ₐ[k] C) (g : Lie.AffinePoints G A)
    (hg : adjoint G A g (lieKernelMapLinear G (Algebra.ofId k A) X) =
      lieKernelMapLinear G (Algebra.ofId k A) Y) :
    adjoint G C (Lie.affineMap G f g) (lieKernelMapLinear G (Algebra.ofId k C) X) =
      lieKernelMapLinear G (Algebra.ofId k C) Y := by
  have e := congrArg (lieKernelMapLinear G f) hg
  rw [adjoint_naturality, Lie.lieKernelMapLinear_base, Lie.lieKernelMapLinear_base] at e
  exact e

private theorem same_conjugate (hX : HasToralCentralizer X)
    (g : Lie.AffinePoints G A) (hg : adjoint G A g (lieKernelMapLinear G (Algebra.ofId k A) X) =
      lieKernelMapLinear G (Algebra.ofId k A) Y)
    (h : Lie.AffinePoints G B) (hh : adjoint G B h (lieKernelMapLinear G (Algebra.ofId k B) X) =
      lieKernelMapLinear G (Algebra.ofId k B) Y)
    (z : Lie.AffinePoints G k) (hz : adjoint G k z X = X) (f : A →ₐ[k] C) (j : B →ₐ[k] C) :
    Lie.affineMap G f (g * Lie.affineMap G (Algebra.ofId k A) z * g⁻¹) =
      Lie.affineMap G j (h * Lie.affineMap G (Algebra.ofId k B) z * h⁻¹) := by
  have hc := hX.commute_points ((Lie.affineMap G j h)⁻¹ * Lie.affineMap G f g)
    (Lie.affineMap G (Algebra.ofId k C) z) (by
      rw [map_mul, Module.End.mul_apply, conjugates_base f g hg, ← conjugates_base j h hh,
        ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]) (by
      rw [← adjoint_naturality, hz])
  simp only [map_mul, map_inv, affineMap_base]
  have e := congrArg (fun t => Lie.affineMap G j h * t * (Lie.affineMap G f g)⁻¹) hc
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using e

/-- An arbitrary algebra-valued conjugator induces the same rational point on
centralizers, by descent along the two maps into the tensor square. -/
theorem conjugateDescent : ConjugateDescentStatement.{u} := by
  intro k _ G _ X Y hX A _ _ _ g hg z hz
  let v := g * Lie.affineMap G (Algebra.ofId k A) z * g⁻¹
  have inj : Function.Injective (Algebra.ofId k A) := (algebraMap k A).injective
  obtain ⟨w, hw⟩ := CocharacterDatum.exists_affineMap_eq (Algebra.ofId k A) inj v (by
    intro c
    have e := same_conjugate hX g hg g hg z hz
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) Algebra.TensorProduct.includeRight
    have ec := congrArg CocharacterDatum.coord e
    rw [CocharacterDatum.coord_affineMap, CocharacterDatum.coord_affineMap] at ec
    apply CocharacterDescent.mem_range_algebraMap_of_tmul_one_eq_one_tmul
    exact congrArg (fun φ => φ.hom c) ec)
  unfold v at hw
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · apply Lie.lieKernelMapLinear_injective_of_injective G (Algebra.ofId k A) inj
    rw [adjoint_naturality, hw]
    rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul, Module.End.mul_apply, ← adjoint_naturality, hz]
  · intro B _ _ h hh
    let j : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
    let f : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
    apply CocharacterDatum.affineMap_injective j
      (Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective)
    rw [affineMap_base, ← same_conjugate hX g hg h hh z hz f j, ← hw, affineMap_base]
  · intro w' hw'
    apply CocharacterDatum.affineMap_injective (Algebra.ofId k A) inj
    exact (hw'.2 A g hg).trans hw.symm

end Langlands.Endoscopy.LieGlobal
