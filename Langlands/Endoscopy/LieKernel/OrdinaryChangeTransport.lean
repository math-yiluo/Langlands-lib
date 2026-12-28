import Langlands.Endoscopy.LieKernel.OrdinaryChangeCharts
import Langlands.Endoscopy.LieKernel.OrbitalVariation

/-! # Moving an ordinary diagram to new coordinates on the same tori -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

variable {F : Type u} [Field F]

section Charts
variable {G S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]

/-- The Lie algebra of the torus of a chart embeds into the Lie algebra of the group. -/
theorem RegularChart.targetMap_injective {x : Space G} (X : RegularChart x) :
    Function.Injective (Lie.targetMap X.i F) := by
  have := X.represents.1
  intro s t h
  apply Subtype.ext
  exact (cancel_mono X.i.hom.hom).mp (congrArg Subtype.val h)

/-- The Cartan identification induced by a torus isomorphism is unique. -/
theorem RegularChart.induces_unique {x : Space G} {z : Space S} {X : RegularChart x}
    {Z : RegularChart z} {a : X.T ≅ Z.T} {e e' : Cartan G x ≃ₗ[F] Cartan S z}
    (h : X.Induces Z a e) (h' : X.Induces Z a e') : e = e' := by
  refine LinearEquiv.ext fun v => Subtype.ext ?_
  obtain ⟨t, ht, hte⟩ := h v
  obtain ⟨t', ht', hte'⟩ := h' v
  have htt : t = t' := X.targetMap_injective (ht.trans ht'.symm)
  subst htt
  exact Additive.toMul.injective (hte.symm.trans hte')

/-- The induced identification sends the point of one chart to the point of the other. -/
theorem RegularChart.induces_self {x : Space G} {z : Space S} {X : RegularChart x}
    {Z : RegularChart z} {a : X.T ≅ Z.T} {e : Cartan G x ≃ₗ[F] Cartan S z}
    (h : X.Induces Z a e) (hp : Lie.targetMap (CommGroupScheme.groupHom a.hom) F X.t = Z.t) :
    (e ⟨x, self_mem_cartan x⟩).val = z := by
  obtain ⟨t, ht, hte⟩ := h ⟨x, self_mem_cartan x⟩
  have htt : t = X.t := X.targetMap_injective (ht.trans X.point.symm)
  subst htt
  apply Additive.toMul.injective
  rw [← hte, hp, Z.point]

/-- A point of the Cartan with a prescribed image has coordinates on both tori. -/
theorem RegularChart.induces_move {x : Space G} {z : Space S} {X : RegularChart x}
    {Z : RegularChart z} {a : X.T ≅ Z.T} {e : Cartan G x ≃ₗ[F] Cartan S z}
    (h : X.Induces Z a e) {x' : Space G} (hx' : x' ∈ Cartan G x) {z' : Space S}
    (hz' : (e ⟨x', hx'⟩).val = z') :
    ∃ t, Lie.targetMap X.i F t = x'.toMul ∧
      Lie.targetMap Z.i F (Lie.targetMap (CommGroupScheme.groupHom a.hom) F t) = z'.toMul := by
  obtain ⟨t, ht, hte⟩ := h ⟨x', hx'⟩
  exact ⟨t, ht, hte.trans (by rw [hz'])⟩

end Charts

namespace OrdinaryContext

variable {K : Type u} [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}

/-- The diagram on the same tori, torus isomorphisms and lift, at new coordinates
`tG` on the torus of `G` and `tH` on the torus of `H` with a common image in `S`. -/
def Diagram.transport (d : C.Diagram y x) {x' : Space G} {y' : Space H} {z' : Space S}
    (hx' : Regular G x') (hy' : Regular H y') (hz' : Regular S z')
    (tG : lieKernel d.X.T.toGrp F) (htG : Lie.targetMap d.X.i F tG = x'.toMul)
    (tH : lieKernel d.target.Y.T.toGrp F) (htH : Lie.targetMap d.target.Y.i F tH = y'.toMul)
    (hzG : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F tG) = z'.toMul)
    (hzH : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F tH) = z'.toMul) :
    C.Diagram y' x' where
  X := d.X.move hx' tG htG
  z := z'
  target :=
    { Y := d.target.Y.move hy' tH htH
      Z := d.target.Z.move hz' _ hzG
      a := d.target.a
      admissible := d.target.admissible
      point := d.target.Z.targetMap_injective (hzH.trans hzG.symm) }
  b := d.b
  lift := d.lift
  inner := d.inner
  point := rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

omit [LocallyOfFiniteType G.X.hom] in
/-- If every factor choice for a diagram has a companion for the moved diagram with the
same torus character and with `Δ_I` multiplied by `q`, then all relative values of the
moved diagram are multiplied by `q`. -/
theorem Diagram.relativeValue_transport (d : C.Diagram y x) {x' : Space G} {y' : Space H}
    {z' : Space S} (hx' : Regular G x') (hy' : Regular H y') (hz' : Regular S z')
    (tG : lieKernel d.X.T.toGrp F) (htG : Lie.targetMap d.X.i F tG = x'.toMul)
    (tH : lieKernel d.target.Y.T.toGrp F) (htH : Lie.targetMap d.target.Y.i F tH = y'.toMul)
    (hzG : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F tG) = z'.toMul)
    (hzH : Lie.targetMap d.target.Z.i F
      (Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F tH) = z'.toMul) (q : ℂˣ)
    (hc : ∀ c : FactorChoice d, ∃ c' : FactorChoice
      (d.transport hx' hy' hz' tG htG tH htH hzG hzH), c'.sT = c.sT ∧ c'.I = c.I * q)
    {y₂ : Space H} {x₂ : Space G} (d₂ : C.Diagram y₂ x₂) (v : ℂ) (hv : RelativeValue d d₂ v) :
    RelativeValue (d.transport hx' hy' hz' tG htG tH htH hzG hzH) d₂ ((q : ℂ) * v) := by
  obtain ⟨c, c₂, U, left, right, z, hz, κ, III, h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨c', hsT, hI⟩ := hc c
  refine ⟨c', c₂, U, left, right, z, hz, κ, III, h1, h2, ?_, h4, ?_⟩
  · rw [hsT]
    exact h3
  · rw [h5, hI]
    push_cast
    ring

end OrdinaryContext

end Langlands.Endoscopy.LieTrace
