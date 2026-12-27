import Langlands.Stabilization.Geometric.Descent.LocalLiftAutomorphism
import Langlands.Stabilization.Geometric.Descent.LocalizeDescendant
import Langlands.Stabilization.Geometric.Descent.IndexedTransport
import Langlands.Stabilization.Geometric.Descent.StableAutomorphismProof
import Langlands.GroupScheme.RelativeLevi.SplitFaceCoordinateConjugacy
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Algebraic automorphisms from rational lifts -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

section Field

variable {F K : Type u} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    {C D : Component F} {C' D' : Component K}

private theorem mapHom_comp (b : ComponentLocalization C C') (a : ComponentLocalization D D')
    (f : C.G ⟶ C.G) (i : C.G ⟶ D.G) :
    b.mapHom b f ≫ b.mapHom a i = b.mapHom a (f ≫ i) := by
  simp only [ComponentLocalization.mapHom, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem mapHom_conj (b : ComponentLocalization C C') (a : ComponentLocalization D D')
    (i : C.G ⟶ D.G) (g : D.points) :
    b.mapHom a (i ≫ (D.G.innerIso g).hom) =
      b.mapHom a i ≫ (D'.G.innerIso (a.onPoints g)).hom := by
  have he : rationalExtend F K D.G g = baseChangeBasePoint (algebraBaseMap F K) D.G g := by
    rw [rationalExtend_eq_baseChangeSectionHom, baseChangeSectionHom_eq_baseChangeBasePoint]
  simp only [ComponentLocalization.mapHom, Functor.map_comp, Category.assoc,
    baseChange_innerIso_hom, innerIso_hom_comp, ComponentLocalization.onPoints,
    MonoidHom.comp_apply, rationalPoints.map_apply, he]

end Field

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {i : G.Index} {k : H.Index}
    {s : (G.component i).points}

/-- The action of a rational component endomorphism on all points at `S`. -/
def localizedEnd (S : Finset (Place F)) (f : (H.component k).G ⟶ (H.component k).G) :
    H.ComponentPoints S (H.indices S k) →* H.ComponentPoints S (H.indices S k) where
  toFun y v := rationalPoints.map (((H.localization v.val).component k).mapHom
    ((H.localization v.val).component k) f) (y v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

namespace GlobalDescendant

open StableAutomorphismProof

variable (E : GlobalDescendant q s H k) {d : LocalDescendant q (q.quotientAt S i s) (H.indices S k)}
    {g : (G.component i).points} {l : localLifts q (q.quotientAt S i s)}

/-- A rational element acting as a local lift restricts to an algebraic automorphism
of the descendant, without a quasi-split hypothesis. -/
theorem exists_conjugation (hS : S.Nonempty) (hl : l.val = G.rationalAt S i g) :
    ∃ e : (H.component k).G ≅ (H.component k).G,
      e.hom ≫ E.inclusion = E.inclusion ≫ ((G.component i).G.innerIso g).hom := by
  obtain ⟨z, hz⟩ := q.conjugate_of_localLift hS l hl
  obtain ⟨_, c, hc, _⟩ := (q.toCentralExtension.componentQuotient i).projectsTo_of_conjugate s z g hz
  let hQ := (Q.component (q.index i)).reductive
  let t := rationalPoints.map (q.map i) s
  have hg : g ∈ (centralizerPreimage hQ t (q.map i)).carrier (Over.mk (𝟙 _)) := by
    rw [centralizerPreimage, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    exact ⟨c, hc.symm⟩
  have hr := SubgroupFunctor.range_comp_innerIso_eq_of_isNormalizedBy
    (isNormalizedBy_centralizerPreimage hQ t (q.map i)) hg E.inclusion E.inclusion_represents.2
  have hf : (SubgroupFunctor.range (descendantι hQ t (q.map i))).IsRepresentedBy
      (E.inclusion ≫ ((G.component i).G.innerIso g).hom) := by
    let := E.inclusion_represents.1
    exact ⟨by rw [Grp.comp_hom_hom]; infer_instance, hr.trans E.inclusion_represents.2⟩
  exact ⟨hf.isoOfIsRepresentedBy E.inclusion_represents,
    hf.isoOfIsRepresentedBy_hom_comp E.inclusion_represents⟩

theorem localizedEnd_eq (hd : E.IsLocalization d) (hl : l.val = G.rationalAt S i g)
    {f : (H.component k).G ⟶ (H.component k).G}
    (hf : f ≫ E.inclusion = E.inclusion ≫ ((G.component i).G.innerIso g).hom)
    (y : H.ComponentPoints S (H.indices S k)) :
    localizedEnd S f y = d.liftAut l y := by
  apply d.inclusion_injective
  rw [d.inclusion_liftAut, hl]
  funext v
  let b := (H.localization v.val).component k
  let a := (G.localization v.val).component i
  have hi : d.map v = b.mapHom a E.inclusion := by
    apply (cancel_epi b.iso.hom).mp
    rw [ComponentLocalization.mapHom, Iso.hom_inv_id_assoc]
    exact hd v
  have he : b.mapHom b f ≫ d.map v = d.map v ≫ (_root_.Langlands.GroupScheme.innerIso _
      (a.onPoints g)).hom := by
    rw [hi, mapHom_comp, hf, mapHom_conj]
  change ((y v ≫ (b.mapHom b f).hom.hom) ≫ (d.map v).hom.hom) = _
  rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc]
  exact comp_innerIso_hom ((G.localGroup v.val).component ((G.localization v.val).index i)).G
    (a.onPoints g) (Over.mk (𝟙 _)) (rationalPoints.map (d.map v) (y v))

end GlobalDescendant

namespace InvariantTerm

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e)

theorem rational_liftAut (g : (G.component X.i).points)
    (l : localLifts q (q.quotientAt S X.i X.s)) (hl : l.val = G.rationalAt S X.i g) :
    ∃ σ : (X.H.component X.l).G ≅ (X.H.component X.l).G,
      X.Z.embed X.l ≫ σ.hom = X.Z.embed X.l ∧ ∀ y, localizedEnd S σ.hom y = X.d.liftAut l y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  obtain ⟨σ, hσ⟩ := X.E.exists_conjugation ⟨_, T.arch w⟩ hl
  refine ⟨σ, ?_, X.E.localizedEnd_eq X.localizes.localizes hl hσ⟩
  apply X.E.inclusion_represents.hom_ext
  rw [Category.assoc, hσ, ← Category.assoc, X.localizes.center, Category.assoc,
    (q.globalKernel.central X.i).comp_innerIso_hom]

end InvariantTerm
end Langlands.Stabilization.Geometric.Descent
