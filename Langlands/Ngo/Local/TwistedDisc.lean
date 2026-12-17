import Langlands.Ngo.Local.ResidueTransfer
import Langlands.Ngo.CameralEndoscopy

/-! # The twisted transfer on a disc -/

noncomputable section
universe u v w z t

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Cameral.HasTransfer

open Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η' : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ η' ν}
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N} (r : HasTransfer l e e')
  {K : Type u} [Field K] (x : Spec (CommRingCat.of (PowerSeries K)) ⟶ B.base.bundle.left)

local notation "puncture" => Spec.algebraMap (PowerSeries K) (LaurentSeries K)

theorem atParameter_eq {T : Scheme.{u}} (y : T ⟶ B.base.bundle.left) :
    r.atParameter y = parameterMap ν.left r.hom y := by
  simp [atParameter, parameterMap, Descent.pullbackComparison]

/-- Transfer on the disc becomes invertible if the ambient parameter
is regular semisimple on the punctured disc. -/
theorem generic_isIso (hx : ((puncture ≫ x) ≫ ν.left) ⁻¹ᵁ A.regular = ⊤) :
    IsIso ((baseChange puncture).map (r.atParameter x)) := by
  rw [r.atParameter_eq, parameterMap_isIso_iff _ _ _ _ _ rfl, ← r.atParameter_eq]
  exact r.atParameter_isIso (puncture ≫ x) hx

/-- Extension of a twisted disc transfer is transfer at the new parameter. -/
def discExtension (L : Type u) [Field L] [Algebra K L] :
    DiscMapExtension (r.atParameter x)
      (r.atParameter (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L))) ≫ x)) := by
  rw [r.atParameter_eq, r.atParameter_eq]
  exact DiscMapExtension.ofParameter (L := L) ν.left r.hom x _ rfl

local instance affinePull {T U : Scheme.{u}} (u : T ⟶ U) (P : GroupScheme U)
    [IsAffineHom P.X.hom] : IsAffineHom ((baseChange u).obj P).X.hom := by
  change IsAffineHom (Limits.pullback.snd P.X.hom u)
  exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom P.X.hom›

local instance smoothPull {T U : Scheme.{u}} (u : T ⟶ U) (P : GroupScheme U)
    [Smooth P.X.hom] : Smooth ((baseChange u).obj P).X.hom := by
  change Smooth (Limits.pullback.snd P.X.hom u)
  exact MorphismProperty.pullback_snd _ _ ‹Smooth P.X.hom›

variable [IsCommMonObj M.X] [IsCommMonObj N.X]
    [IsAffineHom M.X.hom] [IsAffineHom N.X.hom] [Smooth M.X.hom] [Smooth N.X.hom]
    (hx : ((Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ x) ≫ ν.left) ⁻¹ᵁ A.regular = ⊤)

/-- Smooth kernel model of the twisted transfer over the residue field. -/
def discKernel : SmoothPicardKernel (r.atParameter x) :=
  SmoothPicardKernel.ofGenericIso _ (r.generic_isIso x hx)

include hx in
/-- The twisted transfer gives the exact sequence and geometric product
with the integral Lie colength as dimension on each geometric factor. -/
theorem residueKernel [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K] :
    HasResidueKernel k (r.atParameter x) (lieColength (r.atParameter x)).toNat := by
  have hm := r.generic_isIso x hx
  let P := r.discKernel x hx
  have hr : lieColength (r.atParameter x) = ↑(lieColength (r.atParameter x)).toNat := by
    obtain ⟨_, _, _, _, _, hr⟩ := Jets.exists_positiveQuotient_rank (r.atParameter x) hm
    rw [hr, ENat.toNat_natCast]
  exact ⟨P.sequence hm hr, hr, hm, P, P.residue_dim k hr,
    fun R => ⟨P.residueIncl_injective k R, P.residueIncl_exact k R⟩,
    fun Ω _ _ _ => ⟨P.geometricProduct hm k Ω⟩⟩

/-- Use the same transfer and the extended parameter on a geometric disc. -/
def extendedDiscKernel (L : Type u) [Field L] [Algebra K L] :
    SmoothPicardKernel
      (r.atParameter (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L))) ≫ x)) :=
  (r.discExtension x L).extendKernel (r.discKernel x hx)
    ((r.discExtension x L).generic_iff.mp (r.generic_isIso x hx))

/-- The factors of the Weil restriction are the kernel groups for the
specializations of the original twisted transfer at the geometric parameters. -/
def discKernelProduct [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] :
    (baseChange (Spec.algebraMap k Ω)).obj ((r.discKernel x hx).residueKernel k) ≅
      GroupScheme.pi (fun τ : K →ₐ[k] Ω =>
        letI := τ.toAlgebra
        (r.extendedDiscKernel x hx Ω).group) :=
  (r.discKernel x hx).residueKernelIso k Ω

end Langlands.Ngo.Cameral.HasTransfer
