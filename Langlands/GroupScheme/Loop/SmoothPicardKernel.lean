import Langlands.GroupScheme.Loop.PicardKernelProof
import Langlands.GroupScheme.Loop.PicardSequence
import Langlands.GroupScheme.Loop.ResidueKernel
import Langlands.GroupScheme.Loop.ColengthBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Smooth local Picard kernels over residue fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K]

local notation "κ" => CommRingCat.of K

/-- The dimension of a smooth affine group over an arbitrary field
is the dimension of its Lie algebra. -/
theorem smooth_dim_eq_lieRank (Q : GroupScheme (Spec κ))
    [IsAffineHom Q.X.hom] [Smooth Q.X.hom] :
    topologicalKrullDim Q.X.left =
      (Module.finrank K (Additive (lieKernel Q K)) : WithBot ℕ∞) := by
  let L := AlgebraicClosure K
  let b := Spec.algebraMap K L
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have : IsAffineHom ((baseChange b).obj Q).X.hom := by
    change IsAffineHom (Limits.pullback.snd Q.X.hom b)
    exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom Q.X.hom›
  have : Smooth ((baseChange b).obj Q).X.hom := by
    change Smooth (Limits.pullback.snd Q.X.hom b)
    exact MorphismProperty.pullback_snd _ _ ‹Smooth Q.X.hom›
  rw [← AffineWeil.dim_baseChange L Q, Lie.topologicalKrullDim_eq_finrank_kernel]
  have hr := (Lie.schemeScalarExtension (K := L) Q).finrank_eq
  rw [Module.finrank_baseChange] at hr
  exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hr.symm

variable {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  (f : J ⟶ H)

local notation "η" => Spec.algebraMap (PowerSeries K) (LaurentSeries K)

/-- An affine model of the local Picard kernel with its smoothness and
the dimension formula for the given integral homomorphism. -/
structure SmoothPicardKernel extends PicardKernelModel f where
  positiveQuotient : PositiveQuotient f group
  smooth : Smooth group.X.hom
  dimension : topologicalKrullDim group.X.left = (↑(lieColength f) : WithBot ℕ∞)

namespace SmoothPicardKernel

theorem nonempty (hf : IsIso ((baseChange η).map f)) :
    Nonempty (SmoothPicardKernel f) := by
  obtain ⟨Q, hc, ha, hs, ⟨P⟩, hr⟩ := Jets.exists_positiveQuotient_rank f hf
  obtain ⟨E⟩ := P.kernelPresentation hf (picardLaw (k := κ) J) _
    (isLoopMap_mapGroupOfTwists f)
    (grassmannianInjective (k := κ) J)
    (grassmannianInjective (k := κ) H)
    (localRepresentative (k := κ) J)
    (loopClassDescent (K := K) J)
  refine ⟨⟨⟨Q, hc, ha, inferInstance, E⟩, P, hs, ?_⟩⟩
  rw [hr]
  simpa using smooth_dim_eq_lieRank Q

/-- Choose a smooth affine group realizing the kernel over the coefficient field. -/
def ofGenericIso (hf : IsIso ((baseChange η).map f)) : SmoothPicardKernel f :=
  (nonempty f hf).some

variable {f} (D : SmoothPicardKernel f)

include D in
theorem sequence (hf : IsIso ((baseChange η).map f)) {r : ℕ}
    (hr : lieColength f = r) : HasPicardSequence f r := by
  refine ⟨hf, D.toPicardKernelModel, D.dimension.trans (by rw [hr]), fun A =>
    ⟨D.incl_injective A, D.exact A, picardMap_locally_surjective f hf A localRepresentative,
      picardBoundary_locally_exact f hf A localRepresentative⟩, ?_⟩
  exact fun L _ _ _ => ⟨picardMap_surjective f hf L, D.geometricEquiv_mk hf L⟩

omit [IsCommMonObj H.X] in
theorem residue_dim (k : Type u) [Field k] [Algebra k K] [FiniteDimensional k K]
    [Algebra.IsSeparable k K] {r : ℕ} (hr : lieColength f = r) :
    topologicalKrullDim (D.residueKernel k).X.left =
      ((Module.finrank k K * r : ℕ) : WithBot ℕ∞) := by
  apply D.residueKernel_dim k (AlgHom.id k K) r
  have : IsAffine D.group.X.left := by
    have := D.affine
    exact isAffine_of_isAffineHom D.group.X.hom
  have := D.finite
  refine (AffineWeil.dim_baseChange K D.group).trans (D.dimension.trans ?_)
  simp [hr]

omit [IsCommMonObj H.X] in
/-- Compute the dimension on the ground field from a comparison
with a map over a larger coefficient field. -/
theorem residue_dim_of_extension (k : Type u) [Field k] [Algebra k K] [FiniteDimensional k K]
    [Algebra.IsSeparable k K] {L : Type u} [Field L] [Algebra K L]
    {J' H' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    [IsAffineHom J'.X.hom] [IsAffineHom H'.X.hom] {g : J' ⟶ H'}
    (e : DiscMapExtension f g) {r : ℕ} (hr : lieColength g = r) :
    topologicalKrullDim (D.residueKernel k).X.left =
      ((Module.finrank k K * r : ℕ) : WithBot ℕ∞) :=
  D.residue_dim k (e.lieColength_eq.trans hr)

end SmoothPicardKernel

end Langlands.GroupScheme.Loop
