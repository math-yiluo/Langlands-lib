import Langlands.Ngo.Hitchin.ReductionAtlas
import Langlands.Ngo.Hitchin.NeutralReductionProof
import Langlands.GroupScheme.OrbitFrameTorsorProof
import Langlands.GroupScheme.Rational.TorusUnipotentCocycle
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Torsors of the kernel and right exactness for Picard components -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Along

variable {S : Scheme.{u}} {H J K : GroupScheme S} {f : H ⟶ J} {q : J ⟶ K}
  [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range f) q)

omit [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom] in
include hq in
private theorem killed {V : Over S} (h : V ⟶ H.X) :
    (h ≫ f.hom.hom) ≫ q.hom.hom = 1 := by
  rw [← mem_range_kernelι_iff, hq.2.2.2]
  exact ⟨h, rfl⟩

/-- A torsor extended from the kernel has a canonical trivialization after
further extension to the quotient. -/
def toQuotientUnit (R : FppfTorsor H)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range f) q) :
    Along (f ≫ q) R (trivial K) where
  hom := 1
  equivariant h x := by
    change (h • x) ≫ (1 : R.X ⟶ K.X) = (h ≫ (f.hom.hom ≫ q.hom.hom)) * (x ≫ 1)
    rw [← Category.assoc, killed hq, one_mul, MonObj.comp_one, MonObj.comp_one]

variable {P : FppfTorsor J} (a : Along q P (trivial K))

private theorem eval {V : Over S} (g : V ⟶ J.X) (x : V ⟶ P.X) :
    (g • x) ≫ a.hom = (g ≫ q.hom.hom) * (x ≫ a.hom) := a.equivariant g x

include hq in
private theorem local_solution :
    ∃ U : Over S, Flat U.hom ∧ LocallyOfFinitePresentation U.hom ∧ Surjective U.hom ∧
      ∃ x : U ⟶ P.X, x ≫ a.hom = x ≫ (1 : P.X ⟶ K.X) := by
  obtain ⟨V, v, hf, hs, hl, g, hg⟩ := hq.local_lifts P.X a.hom
  refine ⟨V, ?_, ?_, ?_, g⁻¹ • v, ?_⟩
  · rw [← Over.w v]; infer_instance
  · rw [← Over.w v]; infer_instance
  · rw [← Over.w v]; infer_instance
  · rw [eval, GrpObj.inv_comp, hg, inv_mul_cancel, MonObj.comp_one]

/-- The fibre over the unit of a map to the trivial quotient torsor is a
smooth torsor under the represented kernel. -/
def kernelFrame [Smooth H.X.hom] [Mono f.hom.hom]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range f) q) :
    FrameBundle f P a.hom (1 : P.X ⟶ K.X) := by
  apply Classical.choose (orbitFrameTorsor f P a.hom (1 : P.X ⟶ K.X)
    (local_solution hq a) ?_ ?_)
  · intro V x hx h
    rw [eval, killed hq, one_mul, hx, MonObj.comp_one, MonObj.comp_one]
  · intro V x y hx hy
    obtain ⟨g, hg, hu⟩ := P.simplyTransitive x y
    have hn : g ≫ q.hom.hom = 1 := by
      have he := congrArg (fun z => z ≫ a.hom) hg
      change (g • x) ≫ a.hom = y ≫ a.hom at he
      rw [eval, hx, hy, MonObj.comp_one, MonObj.comp_one, mul_one] at he
      exact he
    rw [← mem_range_kernelι_iff, hq.2.2.2] at hn
    obtain ⟨h, rfl⟩ := hn
    exact ⟨h, hg, fun h' hh' => (cancel_mono f.hom.hom).mp (hu _ hh')⟩

end Langlands.GroupScheme.FppfTorsor.Along

namespace Langlands.Ngo.Hitchin.ReductionAtlas

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H J K : CommGroupScheme X.left} {f : H ⟶ J} {q : J ⟶ K}
  [IsAffineHom H.X.hom] [Smooth H.X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom]
  [IsAffineHom K.X.hom] [Smooth K.X.hom] [Mono (CommGroupScheme.groupHom f).hom.hom]
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (CommGroupScheme.groupHom f))
    (CommGroupScheme.groupHom q))

include hq in
theorem trivialReductions_eq_range :
    trivialReductions X q = (picardComponentsMap X f).range := by
  ext x
  constructor
  · rintro ⟨P, ⟨a⟩, rfl⟩
    let B := a.kernelFrame hq
    exact ⟨picardClass X H B.Q, picardComponentsMap_class X f
      (show Along (CommGroupScheme.groupHom f) B.Q P from ⟨B.j, B.equivariant⟩)⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨R, rfl⟩ := picardClass_surjective X H z
    obtain ⟨P, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement
      (CommGroupScheme.groupHom f) R
    obtain ⟨Q, ⟨c⟩⟩ := Along.exists_extension twistedTorsorStatement
      (CommGroupScheme.groupHom q) P
    obtain ⟨e, _⟩ := (b.comp c).compare (Along.toQuotientUnit R hq) (𝟙 R)
    refine ⟨P, ⟨⟨c.hom ≫ e.iso.hom, ?_⟩⟩, (picardComponentsMap_class X f b).symm⟩
    intro V g x
    rw [← Category.assoc, c.equivariant, e.equivariant, Category.assoc]

variable [IsAlgClosed k] (A : ReductionAtlas X q)

include hq A in
theorem ker_eq_range : (picardComponentsMap X q).ker = (picardComponentsMap X f).range :=
  A.ker_eq.trans (trivialReductions_eq_range hq)

include hq A in
/-- The neutral subgroup can replace the actual kernel when computing the
image on components. -/
theorem ker_eq_neutral_range [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
    [NoetherianSpace X.left] {L : CommGroupScheme X.left} {j : L ⟶ H} (h : NeutralInclusion j) :
    letI := h.affine
    letI := h.smooth
    (picardComponentsMap X q).ker = (picardComponentsMap X (j ≫ f)).range := by
  let _ := h.affine
  let _ := h.smooth
  rw [A.ker_eq_range hq]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := (h.surjective_finite_kernel neutralReductionStatement).1 z
    exact ⟨w, (picardComponentsMap_comp X j f w).trans (congrArg (picardComponentsMap X f) hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, (picardComponentsMap_comp X j f w).symm⟩

end Langlands.Ngo.Hitchin.ReductionAtlas
