import Langlands.Endoscopy.Global.AuxiliaryFamily
import Langlands.Endoscopy.Global.GlobalKGroupExistenceProof
import Langlands.Stabilization.Geometric.Descent.CentralQuotientProduct
import Langlands.Stabilization.Geometric.Descent.GlobalFrameCenter
import Langlands.GroupScheme.Torus.FiniteEtaleInduced

/-! # Constructing the auxiliary extension of K-families by a central quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

universe u

set_option maxHeartbeats 1200000 in
private theorem induced_baseChange_of_weil {F : Type u} [Field F]
    (K : Type u) [Field K] [Algebra F K] (B : Type u) [CommRing B] [Algebra F B]
    [Module.Finite F B] [Algebra.FormallyEtale F B]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : T ≅ WeilGm.commGroupScheme (CommRingCat.of F) B) :
    IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) := by
  refine IsInducedTorus.of_iso (U := WeilGm.commGroupScheme (CommRingCat.of K) (K ⊗[F] B))
    ?_ (WeilGm.isInducedTorus_of_formallyEtale K (K ⊗[F] B))
  exact ((GroupScheme.baseChange (algebraBaseMap F K)).mapIso (CommGroupScheme.toGrpIso e)) ≪≫
    WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of K) B

set_option maxHeartbeats 800000 in
/-- A field extension preserves inducedness. The finite étale coefficient
algebra of a Weil presentation stays finite étale after scalar extension. -/
theorem IsInducedTorus.baseChange {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (h : IsInducedTorus T) :
    IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) := by
  classical
  obtain ⟨M, _, _, _, _, n, E, ⟨e⟩⟩ := h.exists_weilGm_iso
  let B := (∀ i, E i)
  have : Algebra.FormallyEtale F B :=
    (Algebra.FormallyEtale.pi_iff (R := F) (fun i => ↥(E i))).mpr
      (fun i => Algebra.FormallyEtale.of_isSeparable F (E i))
  exact induced_baseChange_of_weil K B e

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Global.Realization.AuxiliaryFamily

open Descent

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  (R : Realization D)

private def globalTorus (H : GlobalKGroup F) (i : H.Index)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (hZ : IsInducedTorus Z)
    (m : Z.toGrp ⟶ (H.component i).G) (hc : IsClosedSubgroup m) (hz : IsCentral m) :
    GlobalCentralTorus H :=
  let C := CentralTorus.ofComponent (A := H.toMultipleGroup) hZ i m hc hz
  { toCentralTorus := C
    localTorus := fun v => CentralTorus.atLocalization (H.localization v) C
      (hZ.baseChange (AtPlace F v)) (Iso.refl _) i
    identify := fun _ => Iso.refl _
    localizes := fun v => CentralTorus.localizes_atLocalization (H.localization v) C
      (hZ.baseChange (AtPlace F v)) (Iso.refl _) i }

omit [NumberField F] in
private theorem extension_eq {G U : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {m n : Z.toGrp ⟶ U} {p q : U ⟶ G}
    (h : IsZExtension (Z := Z) m p) (k : IsZExtension (Z := Z) n q)
    (hm : m = n) (hp : p = q) : (⟨Z, U, m, p, h⟩ : ZExtension G) = ⟨Z, U, n, q, k⟩ := by
  cases hm
  cases hp
  rfl

set_option maxHeartbeats 1200000 in
/-- Form the quotient of the given family by the induced kernel. On the
chosen component the quotient comparison identifies the prescribed maps. -/
theorem ofComponent (H : GlobalKGroup F) (i : H.Index)
    (hπ : ∀ j, IsIso (H.component j).π)
    (hb : ∀ v, (H.localization v).closure = (S.G.localization v).closure)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    (m : Z.toGrp ⟶ (H.component i).G) (p : (H.component i).G ⟶ R.group.G)
    (hz : IsZExtension (Z := Z) m p)
    (hg : ∀ v : FinitePlace F, UnramifiedAt v (H.component i).G →
      let j := (H.localization (.inr v)).index i
      let G := ((H.localGroup (.inr v)).component j).G
      IsUnramifiedGroup v G ∧
        (letI := FiniteCompletion.valuativeRel v
         ∃ M : IntegralModel 𝒪[FiniteCompletion F v] (FiniteCompletion F v) G,
           IsReductive M.group ∧ M.integralPoints = H.integral v j)) :
    ∃ A : R.AuxiliaryFamily, A.z = ⟨Z, (H.component i).G, m, p, hz⟩ ∧
      ∀ v : FinitePlace F, UnramifiedAt v (H.component i).G → UnramifiedAt v Z.toGrp →
        A.IsGoodAt v := by
  let W := globalTorus H i hz.induced m hz.closed hz.central
  have hm : W.embed i = m := CentralTorus.ofComponent_embed (A := H.toMultipleGroup)
    hz.induced i m hz.closed hz.central
  let B := QuotientFrame.global W
  let q := QuotientFrame.globalExtension W
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (W.embed i)) (q.map i) :=
    q.quotient i
  let := (H.component i).reductive.isAffineHom
  let := (B.component (q.index i)).reductive.isAffineHom
  let := R.group.reductive.isAffineHom
  obtain ⟨e, he, -⟩ := exists_quotientIso hq hz.quotient (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, hm])
  let A : R.AuxiliaryFamily := ⟨B, H, q, i, e, hπ, hb, hb⟩
  refine ⟨A, ?_, fun v hv ht => ⟨(hg v hv).1, ht, (hg v hv).2, rfl⟩⟩
  apply extension_eq A.z.isZExtension hz hm
  change q.map i ≫ (Iso.refl _ ≪≫ e).hom = p
  simpa only [Iso.trans_hom, Iso.refl_hom, Category.id_comp] using he

/-- The family construction only needs a global K-group upstairs, with the
chosen component and hyperspecial subgroups at the unramified places. -/
theorem existence_of_source (source : GlobalKGroupExistenceStatement) :
    ExistenceStatement (F := F) := by
  intro S D R z hq
  obtain ⟨Z, U, m, p, hz⟩ := z
  obtain ⟨H, i, he, hπ, hb, hg⟩ := source F U hz.source_reductive hq
    hz.derived_simplyConnected (fun v => (S.G.localization v).closure)
  subst U
  exact ofComponent R H i hπ hb m p hz hg

/-- Extend the given z-extension to a central extension of global K-families. -/
theorem existence : ExistenceStatement (F := F) :=
  existence_of_source globalKGroupExistence

end Langlands.Endoscopy.Global.Realization.AuxiliaryFamily
