import Langlands.Stabilization.Geometric.Descent.GlobalFrameCenter
import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.GroupScheme.NormalQuotientEtaleGluing
import Langlands.GroupScheme.Reductive.CentralQuotientReductiveProof
import Langlands.GroupScheme.FppfQuotientComparison

/-! # The central quotient of a descendant component -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent Global

variable {F : Type u} [Field F]

/-- The common projection equation characterizes the identification of two
    central quotients with the same embedded kernel. -/
theorem CentralQuotient.existsUnique_iso {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {M A B : GroupScheme (Spec (CommRingCat.of F))} {z : Z.toGrp ⟶ M}
    {a : M ⟶ A} {b : M ⟶ B} (ha : CentralQuotient z a) (hb : CentralQuotient z b) :
    ∃! e : A ≅ B, a ≫ e.hom = b := by
  let := ha.source.isAffineHom
  let := ha.target.isAffineHom
  let := hb.target.isAffineHom
  let : QuasiCompact a.hom.hom.left := by
    have : QuasiCompact (a.hom.hom.left ≫ A.X.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp _ A.X.hom
  let : QuasiCompact b.hom.hom.left := by
    have : QuasiCompact (b.hom.hom.left ≫ B.X.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp _ B.X.hom
  exact ⟨FppfQuotientComparison.iso ha.quotient hb.quotient,
    FppfQuotientComparison.iso_fac ha.quotient hb.quotient,
    FppfQuotientComparison.iso_unique ha.quotient hb.quotient⟩

namespace GlobalDescendant

variable [NumberField F] {G Q H : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} (E : GlobalDescendant q s H l)

local notation "hQ" => (Component.reductive (Q.component (q.index i)))
local notation "x₀" => (rationalPoints.map (q.map i) s)

/-- Projection from the descendant component to the neutral centralizer downstairs. -/
def projection : (H.component l).G ⟶ identityComponent (fullCentralizer hQ x₀).group :=
  E.iso.hom ≫ SubgroupPreimage.projection (q.map i) (neutralι hQ x₀)

@[reassoc]
theorem projection_comp : E.projection ≫ neutralι hQ x₀ = E.inclusion ≫ q.map i := by
  unfold projection inclusion
  rw [Category.assoc, Category.assoc]
  exact congrArg (E.iso.hom ≫ ·)
    (Limits.pullback.condition (f := q.map i) (g := neutralι hQ x₀)).symm

theorem quotient_projection :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (E.center.embed l)) E.projection := by
  let := (q.globalKernel.closed i).mono_overHom
  have h := q.quotient i
  rw [← q.kernel_eq] at h
  refine RelativeRoot.IsFppfQuotient.of_iso_square _ (E.center.embed l) _ E.iso (Iso.refl _)
    ?_ (SubgroupPreimage.isFppfQuotient_projection_of_kernel (q.map i) (neutralι hQ x₀)
      (q.globalKernel.embed i) h)
  rw [E.center_embed]
  unfold centerEmbedding
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom, Category.id_comp]

/-- Quotienting the descendant by the original induced torus recovers a
    connected reductive group, even if the full centralizer is disconnected. -/
theorem centralQuotient : CentralQuotient (E.center.embed l) E.projection := by
  refine ⟨E.center.induced, E.center.closed l, E.center.central l, E.quotient_projection,
    (H.component l).reductive, ?_⟩
  let := (hQ).isAffineHom
  let := (hQ).smooth
  refine centralQuotientReductive F _ _ _ _ (H.component l).reductive
    (neutralι_closed hQ x₀).isAffineHom ?_
    ((isCentral_iff_range_le_center _).mp (E.center.central l)) E.quotient_projection
  let : IsClosedImmersion (neutralι hQ x₀).hom.hom.left := neutralι_closed hQ x₀
  rw [← Over.w (neutralι hQ x₀).hom.hom]
  infer_instance

/-- Every global extension by the inherited torus has the required quotient
    at the distinguished component, uniquely over that component. -/
theorem existsUnique_projectionIso {R : GlobalKGroup F} (r : GlobalCentralExtension H R)
    (hr : r.globalKernel = E.center) :
    ∃! e : (R.component (r.index l)).G ≅ identityComponent (fullCentralizer hQ x₀).group,
      r.map l ≫ e.hom = E.projection := by
  refine CentralQuotient.existsUnique_iso ?_ E.centralQuotient
  have h := r.quotient l
  rw [← r.kernel_eq, hr] at h
  exact ⟨E.center.induced, E.center.closed l, E.center.central l, h,
    (H.component l).reductive, (R.component (r.index l)).reductive⟩

end GlobalDescendant

end Langlands.Stabilization.Geometric.Descent
