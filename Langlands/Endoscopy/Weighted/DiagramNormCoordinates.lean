import Langlands.Endoscopy.Weighted.DiagramGeometricMatch

/-! # Reading the shifted toral class through the quotient isogeny -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalDuality CharZeroLocalField
open CentralProjection DiagramLieParameterProof DiagramLieCoverLattice
open private LocalExp.tangent_fst from Langlands.Endoscopy.Weighted.LocalExponential.TorusValues
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramShiftData
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} (D : DiagramShiftData I n)
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The square of character lattices for the map from the connected
fixed torus to the quotient torus, tested on all ambient cocharacters. -/
def NormCoordinates (q : T.toGrp ⟶ S.toGrp)
    (s : m.datum.X ≃+ characterLattice ((𝕋).obj S))
    (r : n.datum.X ≃+ characterLattice ((𝕋).obj T)) : Prop :=
  ∀ χ y, n.datum.datum.toLinearMap (r.symm ((𝕋).map (Additive.ofMul q) ≫ s χ)) (D.inner y) =
    m.datum.datum.toLinearMap χ (L.T.π (L.C.g y))

private theorem differential_comp [IsAffineHom T.toGrp.X.hom] [IsAffineHom S.toGrp.X.hom]
    (q : T.toGrp ⟶ S.toGrp)
    (χ : characterLattice ((𝕋).obj S)) (Z : Additive (lieKernel T.toGrp F)) :
    torusDifferential K T ((𝕋).map (Additive.ofMul q) ≫ χ) Z =
    torusDifferential K S χ (Lie.targetMapLinear q F Z) := by
  unfold torusDifferential
  rw [Lie.characterValue_comp]
  change _ = (Lie.characterValue χ
    (Lie.kernelFieldExtension (K := K) S.toGrp (Lie.targetMap q F Z.toMul)).val).val.snd
  rw [Lie.kernelFieldExtension_target]
  rfl

private def evaluate (r : n.datum.X ≃+ characterLattice ((𝕋).obj T))
    (Z : Additive (lieKernel T.toGrp F)) : ToralPoint n.datum K :=
  (AddMonoidHom.mk' (fun ξ => torusDifferential K T (r ξ) Z) (by
    intro ξ ψ
    unfold torusDifferential
    rw [map_add, IndependentWeightProduct.characterValue_add, Units.val_mul,
      TrivSqZeroExt.snd_mul, LocalExp.tangent_fst, LocalExp.tangent_fst,
      one_smul, MulOpposite.op_one, one_smul, add_comm])).toIntLinearMap

variable {q : T.toGrp ⟶ S.toGrp}
  {s : m.datum.X ≃+ characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)}
  {r : n.datum.X ≃+ characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}

/-- On realized tori the pairing condition is exactly commutativity
of the cocharacter square, before extending scalars. -/
theorem norm_iff (U : DiagramTorusRealization (S := T) n r)
    (V : DiagramTorusRealization (S := S) m s) :
    D.NormCoordinates q s r ↔ ∀ y,
      D.inner y ≫ U.c.inv ≫ (𝕋).map (Additive.ofMul q) ≫ V.c.hom = L.T.π (L.C.g y) := by
  have he (χ : m.datum.X) (y : g.datum.Y) :
      n.datum.datum.toLinearMap (r.symm ((𝕋).map (Additive.ofMul q) ≫ s χ)) (D.inner y) =
      m.datum.datum.toLinearMap χ
        (D.inner y ≫ U.c.inv ≫ (𝕋).map (Additive.ofMul q) ≫ V.c.hom) := by
    have hr (ψ) : r.symm ψ = U.c.inv ≫ ψ := by
      apply r.injective
      rw [r.apply_symm_apply, U.pullback, Iso.hom_inv_id_assoc]
    change n.pin.rootDatum.toLinearMap _ _ = m.pin.rootDatum.toLinearMap _ _
    rw [hr, V.pullback, n.pin.isRootDatum.1, m.pin.isRootDatum.1,
      latticePairing_apply, latticePairing_apply]
    simp only [Category.assoc]
  constructor
  · intro hq y
    apply m.datum.datum.flip.toPerfPair.injective
    apply LinearMap.ext
    intro χ
    exact (he χ y).symm.trans (hq χ y)
  · intro hp χ y
    rw [he, hp]

theorem norm_toral (hq : D.NormCoordinates q s r) (Y : K ⊗[ℤ] g.datum.Y) (χ : m.datum.X) :
    diagramToralPoint n.datum K (D.inner.toLinearMap.baseChange K Y)
      (r.symm ((𝕋).map (Additive.ofMul q) ≫ s χ)) =
    diagramToralPoint m.datum K (L.T.π.toIntLinearMap.baseChange K (L.C.g.baseChange K Y)) χ := by
  induction Y using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      toral_tmul, toral_tmul, LinearEquiv.coe_coe, hq χ y]
    rfl
  | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv,
      map_add, map_add, map_add, LinearMap.add_apply]

variable [IsAffineHom S.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]

theorem recover [CharZero K] (hq : D.NormCoordinates q s r)
    (Z : Additive (lieKernel T.toGrp F)) (Y : K ⊗[ℤ] g.datum.Y)
    (hy : ∀ χ, torusDifferential K S (s χ) (Lie.targetMapLinear q F Z) =
      diagramToralPoint m.datum K (L.T.π.toIntLinearMap.baseChange K (L.C.g.baseChange K Y)) χ)
    (ξ : n.datum.X) :
    torusDifferential K T (r ξ) Z =
      diagramToralPoint n.datum K (D.inner.toLinearMap.baseChange K Y) ξ := by
  obtain ⟨z, hz⟩ := (toral_bijective (K := K) (D := n.datum)).2 (evaluate (n := n) r Z)
  let u := D.inner.symm.toLinearMap.baseChange K z
  have hu : D.inner.toLinearMap.baseChange K u = z := by
    dsimp only [u]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.comp_symm,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have h : u = Y := by
    apply (DiagramCentersProof.pig_bijective K L.C).1
    apply toral_injective (D := m.datum)
    apply LinearMap.ext
    intro χ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← D.norm_toral hq, hu, hz, ← hy]
    change torusDifferential K T (r (r.symm _)) Z = _
    rw [r.apply_symm_apply, differential_comp]
  rw [← h, hu, hz]
  rfl

variable {N : Type} [NormedField N] [Algebra F N] [Algebra N K]
  [IsScalarTower F N K] [IsGalois F N] [IsGalois F K] [CharZero K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {R : DiagramRootChart I.lattice K S}
  {hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  (t : DiagramTorusMatch (R.descend hS))

theorem norm_mem (hπ : D.NormCoordinates q R.coord r)
    (U : DiagramTorusRealization (S := T) n r) (Z : Additive (lieKernel T.toGrp F))
    (hz : Lie.targetMapLinear q F Z = t.X) :
    Lie.targetMapLinear U.j F Z ∈ stableToralClass n.pin
      (D.point t.barDerived t.barCenter t.ambientCenter) := by
  apply U.mem
  apply D.recover hπ
  intro χ
  obtain ⟨⟨u, v⟩, huv, -⟩ := (diagramCenters L.T L.P L.C L.first L.second K).2.2.exists
  have he := secondToFirst_splitting L.C huv
    (DiagramTorusMatch.geometric K t.x) (DiagramTorusMatch.geometric K t.y)
  rw [t.geometric_splitting huv] at he
  rw [hz, t.geometric_coord]
  exact congrArg (fun y => diagramToralPoint m.datum K y χ) he.symm

end DiagramShiftData
end Langlands.Endoscopy.Weighted
