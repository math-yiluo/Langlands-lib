import Langlands.Endoscopy.LieGlobal.AdelicBoundary
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential

/-! # Descent of an adelic Lie transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global GroupScheme Stabilization.TwistedElliptic Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace AdelicBoundary

variable {k : Type u} [Field k] [NumberField k]
  {G T : GroupScheme (Spec (CommRingCat.of k))}

private theorem trivialize (z : GaloisZ1 T)
    (h : IsLocallyTrivial (Quotient.mk _ z : GaloisH1 T)) :
    ∃ t : WidePoints T, ∀ σ : Gal k,
      diagonal T (z.val.val σ) = t * (action T σ t)⁻¹ := by
  obtain ⟨w, y, hw, hy⟩ := h
  obtain ⟨a, ha⟩ := Quotient.exact hw
  refine ⟨(diagonal T a)⁻¹ * y, fun σ => ?_⟩
  have hσ : action T σ (diagonal T a) = diagonal T (σ • a) := action_diagonal T σ a
  rw [ha σ, map_mul, map_mul, map_inv, hy, map_mul, map_inv, hσ]
  group

variable [IsAffine G.X.left] {X Y : Additive (lieKernel G k)} {i : T ⟶ G}

local notation "B" => GeomAdeles k
local notation "ι" => lieKernelMapLinear G (Algebra.ofId k B)
local notation "m" => T.affinePointsTarget i (CommAlgCat.of k B)

private theorem transport {A : Type u} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] B) (a : Lie.AffinePoints G A)
    (ha : adjoint G A a (lieKernelMapLinear G (Algebra.ofId k A) X) =
      lieKernelMapLinear G (Algebra.ofId k A) Y) :
    adjoint G B (Lie.affineMap G f a) (ι X) = ι Y := by
  have h := congrArg (lieKernelMapLinear G f) ha
  rw [adjoint_naturality, Lie.lieKernelMapLinear_base, Lie.lieKernelMapLinear_base] at h
  exact h

private theorem descend (a : WidePoints G)
    (hf : ∀ σ : Gal k, action G σ a = a) (ha : adjoint G B a (ι X) = ι Y) :
    (adelicLieOrbits G).r X Y := by
  obtain ⟨h, hh⟩ := exists_extend_of_fixed a hf
  refine ⟨h, ?_⟩
  apply Lie.lieKernelMapLinear_injective_of_injective G
    (Algebra.TensorProduct.includeRight : Adeles k →ₐ[k] B)
    (Algebra.TensorProduct.includeRight_injective (algebraMap k (AlgebraicClosure k)).injective)
  rw [adjoint_naturality, Lie.lieKernelMapLinear_base, Lie.lieKernelMapLinear_base]
  change adjoint G B (extend G h) (ι X) = ι Y
  rw [hh, ha]

private theorem fixed_iff (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (a : WidePoints G) :
    adjoint G B a (ι X) = ι X ↔ ∃ t : WidePoints T, m t = a := by
  change _ ↔ a ∈ (SubgroupFunctor.range i).carrier
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))
  rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff]
  rfl

omit [IsAffine G.X.left] in
private theorem action_map (σ : Gal k) (t : WidePoints T) :
    m (action T σ t) = action G σ (m t) :=
  Category.assoc _ t i.hom.hom

private theorem criterion (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)
    (d : WidePoints G) (z : GaloisZ1 T) (hd : adjoint G B d (ι X) = ι Y)
    (hz : ∀ σ : Gal k, m (diagonal T (z.val.val σ)) = d⁻¹ * action G σ d) :
    (adelicLieOrbits G).r X Y ↔ IsLocallyTrivial (Quotient.mk _ z : GaloisH1 T) := by
  constructor
  · rintro ⟨h, hh⟩
    have ha : adjoint G B (extend G h) (ι X) = ι Y :=
      transport Algebra.TensorProduct.includeRight h hh
    have hs : adjoint G B (d⁻¹ * extend G h) (ι X) = ι X := by
      rw [map_mul, Module.End.mul_apply, ha, ← hd, ← Module.End.mul_apply,
        ← map_mul, inv_mul_cancel, map_one]
      rfl
    obtain ⟨t, ht⟩ := (fixed_iff hi _).mp hs
    refine ⟨z, t, rfl, fun σ => ?_⟩
    let := hi.1
    have hinj : Function.Injective (m) := fun _ _ e => (cancel_mono i.hom.hom).mp e
    apply hinj
    rw [hz, map_mul, map_inv, action_map, ht, map_mul, map_inv, action_extend]
    group
  · intro h
    obtain ⟨t, ht⟩ := trivialize z h
    refine descend (d * m t) ?_ ?_
    · intro σ
      have e := hz σ
      rw [ht, map_mul, map_inv, action_map] at e
      rw [map_mul, inv_mul_eq_iff_eq_mul.mp e.symm]
      group
    · rw [map_mul, Module.End.mul_apply, (fixed_iff hi _).mpr ⟨t, rfl⟩, hd]

end AdelicBoundary

theorem adelicBoundary : AdelicBoundaryStatement.{u} := by
  intro k _ _ G T _ X Y i hi g z hg hz
  refine AdelicBoundary.criterion hi (diagonal G g) z
    (AdelicBoundary.transport Algebra.TensorProduct.includeLeft g hg) ?_
  intro σ
  have he : T.affinePointsTarget i (CommAlgCat.of k (GeomAdeles k))
      (diagonal T (z.val.val σ)) = diagonal G (GaloisH1.onPoints i (z.val.val σ)) :=
    Category.assoc _ (z.val.val σ) i.hom.hom
  rw [he, hz, map_mul, map_inv, action_diagonal]
  rfl

end Langlands.Endoscopy.LieGlobal
