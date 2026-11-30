import Langlands.GroupScheme.Rational.LocalTypeDIsotropy

/-! # The Cartan matrix of a Tits index from a split pinning after a field extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

/-- The absolute Cartan matrix of an actual Tits index agrees, up to a vertex equivalence,
with the Cartan matrix of any split pinning of the group after an arbitrary field
extension. -/
theorem TitsIndexData.exists_cartan_equiv_of_splitPinning
    {F L : Type u} [Field F] [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G)
    (q : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F L)).obj G)) :
    ∃ v : d.Vertex ≃ q.base.support,
      ∀ a b, q.rootDatum.pairing (v a).val (v b).val = d.cartan a b := by
  let Fₛ := SeparableClosure F
  let E := AlgebraicClosure L
  let φ : Fₛ →ₐ[F] E := IsAlgClosed.lift
  let : Algebra Fₛ E := φ.toRingHom.toAlgebra
  let : IsScalarTower F Fₛ E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let p := d.pinning.toSplitPinning
  let pE := p.baseChangeField (K := E)
  let qE := q.baseChangeField (K := E)
  let iso := (baseChangeFieldTowerIso F Fₛ E G).symm ≪≫ baseChangeFieldTowerIso F L E G
  obtain ⟨a⟩ := nonempty_rootDatumEquiv_of_iso pE.isConnectedReductive qE.isConnectedReductive
    pE.isSplitTorus qE.isSplitTorus pE.isMaximalTorus qE.isMaximalTorus iso
    pE.isRootDatum qE.isRootDatum
  obtain ⟨w, _, hw⟩ := StarActionIndependence.exists_weyl_comp_preserves_base pE qE a
  let r := RootPairing.Equiv.comp w a
  let v : d.Vertex ≃ q.base.support := (p.baseChangeSimpleEquiv (F := E)).trans
    ((r.indexEquiv.subtypeEquiv hw).trans (q.baseChangeSimpleEquiv (F := E)).symm)
  refine ⟨v, fun x y => ?_⟩
  exact ((q.baseChangeRootDatumEquiv (F := E)).symm.comp
    (r.comp (p.baseChangeRootDatumEquiv (F := E)))).toHom.pairing

end Langlands.GroupScheme
